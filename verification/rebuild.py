"""Rebuild the exact source graph in a new directory. Cached packages only."""
import hashlib,json,os,re,sys,subprocess
from pathlib import Path
root=Path(__file__).resolve().parent
src=root/'S'
def need(ok,key):
    if not ok:raise ValueError(key)
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def read(p):return json.loads(p.read_text())
def graph():
    lines=(src/'SHA256SUMS').read_text().splitlines()
    need(digest(src/'SHA256SUMS')=='bfe05fd4b499c99687cc62771a97c4a4b3ee6bd21041d75958497c9b0572cd93','S')
    for l in lines:need(digest(src/l[66:])==l[:64],l[66:])
    need({l[66:] for l in lines}=={str(p.relative_to(src)) for p in src.rglob('*') if p.is_file()}-{'SHA256SUMS'},'S inventory')
    deps=read(src/'deps.json')
    need(len(deps)==390,'module count')
    order=[];visited=set()
    def visit(m):
        if m in order:return
        need(m not in visited,m)
        visited.add(m)
        for k in deps[m]:
            if not k.startswith('Mathlib.'): visit(k)
        p=src/(m.replace('.','/')+'.lean')
        need(re.findall(r'^\s*(?:(?:public|meta) )?import\s+([\w.]+)',p.read_text(),re.M)==deps[m],m)
        order.append(m)
    visit('Final')
    need(set(order)==set(deps),'closure')
    return order
def checklog(m,k,s):
    if k=='kernel':need(s.splitlines()==['replaying '+m],m)
    need(not re.search(r'sorryAx|ofReduceBool|ofReduceNat|error:|uses .sorry.',s),m)
    ax={}
    for l in s.splitlines():
        if 'depends on axioms:' in l:
            a=re.fullmatch(r"'([^']+)' depends on axioms: \[([\w., ]+)\]",l)
            need(a and set(a[2].split(', '))<={'propext','Classical.choice','Quot.sound'},l)
            if m=='Final':need(a[1] not in ax,('duplicate axiom report',a[1]))
            ax[a[1]]=a[2]
    if m=='Final' and k=='lean':
        need(ax=={'BorosMoll.'+t:'propext, Classical.choice, Quot.sound' for t in ('adjacent_strict','original_coefficients_and_roots')},ax)
def build(tool,pkgs,out):
    order=graph()
    envinfo=read(root/'environment.json')
    need(subprocess.check_output([tool/'bin/lean','--version'],text=True).strip()==envinfo['version'],'version')
    for m,h in envinfo['packages'].items():
        need(subprocess.check_output(['git','-C',pkgs/m,'rev-parse','HEAD'],text=True).strip()==h,m)
    paths=[pkgs/p for p in read(src/'paths.json')]
    need(all(p.is_dir() for p in paths),'prebuilt package paths')
    out.mkdir()
    obj=out/'objects';obj.mkdir()
    env=dict(os.environ,LEAN_SYSROOT=str(tool),LEAN_PATH=os.pathsep.join(map(str,[obj]+paths)),LEAN_NUM_THREADS='1',PATH=str(tool/'bin')+os.pathsep+os.environ['PATH'])
    for i,m in enumerate(order,1):
        base=m.replace('.','/')
        o=obj/(base+'.olean');o.parent.mkdir(exist_ok=True)
        for k,cmd in [('lean',['lean','-j1','-o',str(o),base+'.lean']),('kernel',['leanchecker','--verbose',m])]:
            with (out/(m+'.'+k+'.log')).open('xb') as f:
                subprocess.run([tool/'bin'/cmd[0],*cmd[1:]],cwd=src,env=env,stdout=f,stderr=subprocess.STDOUT,check=True)
            checklog(m,k,Path(f.name).read_text())
        print(i,m,digest(o),flush=True)
if __name__=='__main__':
    need(len(sys.argv)==4,'usage: python3 -IBu rebuild.py LEAN_ROOT PACKAGES_ROOT NEW_OUTPUT')
    build(*(Path(a).resolve() for a in sys.argv[1:]))
