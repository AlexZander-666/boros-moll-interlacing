"""Audit the source graph and certificate inventories without running a proof."""
from collections import Counter
from pathlib import Path
import json
import re
import subprocess
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
from rebuild import checklog, digest, graph, need, read, root, src

V = root / 'V'
cert = root / 'certificates'


def manifest(path):
    lines = path.read_text().splitlines()
    entries = {line[66:]: line[:64] for line in lines}
    need(len(entries) == len(lines) and
         all(re.fullmatch(r'[0-9a-f]{64}  .+', line) for line in lines), path)
    return entries


def inventory():
    sums = manifest(root / 'SHA256SUMS')
    paths = {str(p.relative_to(root)): p for p in root.rglob('*') if p.is_file()}
    paths.pop('SHA256SUMS')
    need(paths.keys() == sums.keys(), 'package inventory')
    for name, path in paths.items():
        need(not path.is_symlink() and digest(path) == sums[name], name)
    report = read(V / 'summary.json')
    for key, path in [('source_manifest', src / 'SHA256SUMS'),
                      ('module_index', V / 'closure.json'),
                      ('earlier_manifest', V / 'finite-source.sha256'),
                      ('environment', root / 'environment.json')]:
        need(digest(path) == report[key], key)
    need(report['certificate_files'] == {p.name: digest(p) for p in cert.iterdir()},
         'certificate files')
    checklog('Final', 'lean', '\n'.join(report['final_axiom_reports']))
    return report


def modules(report):
    order = graph()
    deps = read(src / 'deps.json')
    index = read(V / 'closure.json')
    prior = manifest(V / 'finite-source.sha256')
    need(len(order) == report['local_modules'] and set(order) == set(index), 'index')
    need(set(order) == set(read(src / 'origin.json')), 'source labels')
    closures = {}
    counts = Counter()
    for name in order:
        closures[name] = {name}
        for dep in deps[name]:
            if dep in deps:
                closures[name].update(closures[dep])
    finite = closures['Join512'] | closures['SimpleBM']
    analytic = closures['CombineMoments']
    need(finite & analytic == {'Boros', 'Brackets'} and
         finite | analytic | {'Final'} == set(order), 'dependency split')
    need(len(finite) == report['finite_and_shared'] == 324 and
         len(analytic - finite) == report['additional_analytic'] == 65, 'counts')
    for name in order:
        path = name.replace('.', '/') + '.lean'
        row = index[name]
        need(row['source'] == digest(src / path), path)
        if name in finite:
            need(row['source'] == prior[path], path)
            need(row['id'] == report['earlier_manifest'], name)
        else:
            need(row['id'] == report['source_manifest'], name)
        counts.update(re.findall(r'^theorem ((?:passed|pair)\d+) ',
                                 (src / path).read_text(), re.M))
    expected = Counter(k + str(n) for k, end in [('passed', 513), ('pair', 512)]
                       for n in range(1, end + 1))
    need(counts == expected, 'row and pair declarations')
    print('390 Lean modules linked to source hashes (324 + 65 + Final).')


def certificates(report):
    lines = (cert / 'rational_intervals.txt').read_text().splitlines()
    need(len(lines) == 513, 'row count')
    prev = []
    endpoints = 0
    q = 1 << 52
    for n, line in enumerate(lines, 1):
        i, *values = map(int, line.split())
        need(i == n and len(values) == 2 * n, n)
        need(-q < values[0] and values[-1] < q and
             all(a < b for a, b in zip(values, values[1:])), n)
        for j in range(0, len(prev), 2):
            need(values[j+1] < prev[j] < prev[j+1] < values[j+2], (n, j))
        prev = values
        endpoints += len(values)
    need(report['finite'] == dict(rows=len(lines), pairs=len(lines)-1, signs=endpoints),
         'finite counts')
    cells = (cert / 'witness.txt').read_text().splitlines()
    need(len(cells) == 15520 and all(len(list(map(int, c.split()))) == 9 for c in cells),
         'witness table')
    need(report['moments'] == dict(strips=388, angle_cells_per_strip=40, cells=len(cells)),
         'moment counts')
    print(f'{endpoints} ordered endpoints and {len(cells)} witness records.')
    print('Inventory only. Run the two certificate checkers and Lean rebuild separately.')


def environment(tool, packages):
    env = read(root / 'environment.json')
    version = subprocess.check_output([tool / 'bin/lean', '--version'], text=True).strip()
    need(version == env['version'] and (tool / 'bin/leanchecker').is_file(), 'Lean')
    lock = read(packages / 'mathlib/lake-manifest.json')
    need({p['name']: p['rev'] for p in lock['packages']} ==
         {k: v for k, v in env['packages'].items() if k != 'mathlib'}, 'Lake lock')
    for name, rev in env['packages'].items():
        head = subprocess.check_output(['git', '-C', packages / name, 'rev-parse', 'HEAD'],
                                       text=True).strip()
        need(head == rev, name)
    paths = read(src / 'paths.json')
    need(paths == env['paths'] and all((packages / p).is_dir() for p in paths), 'paths')
    imports = {m for deps in read(src / 'deps.json').values()
               for m in deps if m.startswith('Mathlib.')}
    for name in imports:
        need((packages / paths[0] / (name.replace('.', '/') + '.olean')).is_file(), name)
    print('Lean version, 9 Git commits, Lake lock and direct Mathlib object paths match.')


if __name__ == '__main__':
    need(len(sys.argv) in (1, 3), 'usage: python3 -IB check.py [LEAN_ROOT PACKAGES_ROOT]')
    summary = inventory()
    modules(summary)
    certificates(summary)
    if len(sys.argv) == 3:
        environment(*(Path(arg).resolve() for arg in sys.argv[1:]))
