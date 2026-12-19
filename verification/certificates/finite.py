"""Run the original finite certificate under checked Python settings at its full scope."""
import sys
if not __debug__ or sys.flags.optimize:
    raise RuntimeError("verification requires ordinary Python with assertions enabled")
from hashlib import sha256
from pathlib import Path
import runpy
here=Path(__file__).resolve().parent
src=here/'finite-source.txt'
data=here/'rational_intervals.txt'
for f,h in [(src,'367b97316338c42c1fd15b7ca19ae9b28f0be77d248890a6ee2f8c9c3f8394f1'),
            (data,'6669b6a597454df393cceb81bd7e074cab805762b6879910fc433c6002ee3922')]:
    if sha256(f.read_bytes()).hexdigest()!=h:
        raise RuntimeError("finite certificate input hash mismatch")
if __name__=='__main__':
    runpy.run_path(str(src))['verify'](data,512)
