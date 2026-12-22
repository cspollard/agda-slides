#!/usr/bin/env python3
"""`tools/resume.py` gets a chain of imports that does not fit the heap through, and gives up otherwise.

A stand-in for Agda: module 1 is imported by 2, 2 by 3, ...; it runs out of heap in a chain of more
than two unfinished modules, or in the module named `big`; `bad` has a type error; `keep` = 0 writes no
interfaces.
"""
import os, subprocess, sys, tempfile

RESUME = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'tools', 'resume.py')
FAKE = '''#!%s
import os, sys
assert sys.argv[1:4] == ['+RTS', '-M2G', '-RTS'], sys.argv
here = os.path.dirname(os.path.abspath(__file__)) + '/'
big, bad, keep = open(here + 'config').read().split()
open(here + 'runs', 'a').write('x')
def check(n, depth):
    if n == 0 or os.path.exists(here + 'done%%d' %% n): return
    print(' ' * depth + 'Checking M%%d (%%s%%d.agda).' %% (n, here, n), flush=True)
    check(n - 1, depth + 1) if depth < 2 else None
    if str(n) == bad: print('error: type mismatch'); sys.exit(42)
    if depth == 2 or str(n) == big: print('agda: Heap exhausted;', file=sys.stderr); sys.exit(251)
    if keep == '1': open(here + 'done%%d' %% n, 'w').close()
check(int(os.path.basename(sys.argv[-1])[:-5]), 0)
''' % sys.executable


def run(target, big='-', bad='-', keep=1):
    with tempfile.TemporaryDirectory() as d:
        agda = os.path.join(d, 'agda')
        open(agda, 'w').write(FAKE)
        os.chmod(agda, 0o755)
        open(os.path.join(d, 'config'), 'w').write(f'{big} {bad} {keep}')
        r = subprocess.run([sys.executable, RESUME, agda, '+RTS', '-M2G', '-RTS', '--flag', f'{d}/{target}.agda'],
                           capture_output=True, text=True, timeout=30)
        return r.returncode, len(open(d + '/runs').read())


failed = 0
for name, got, want in [
    ('a check that fits runs once', run(2), (0, 1)),
    ('a chain that does not fit gets through', run(4), (0, 3)),
    ('a longer one too, going down and up again', run(6), (0, 5)),
    ('a module that does not fit by itself stops it', run(6, big='1')[0], 251),
    ('a type error is passed on at once', run(2, bad='2'), (42, 1)),
    ('a type error found on the way is passed on', run(4, bad='2')[0], 42),
    ('it ends when no interfaces are kept', run(4, keep=0)[0], 251),
]:
    ok = got == want
    failed += not ok
    print(f"{'ok  ' if ok else 'FAIL'} resume: {name}" + ('' if ok else f'  (got {got}, want {want})'))
sys.exit(failed > 0)
