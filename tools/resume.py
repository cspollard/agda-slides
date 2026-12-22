#!/usr/bin/env python3
"""Run an Agda command; if it runs out of heap, check the module it was on by itself, and go on.

    python3 tools/resume.py agda +RTS -M2G -RTS [flags] src/Foo.agda

A check from scratch (a fresh clone, CI) also checks the library modules it needs.  Agda holds every
module of the import chain it is in, so a module that fits under the heap cap alone may not fit at the
end of a chain.  Checked alone it leaves an interface, and the command, run again, only loads it.
Any other failure is passed on at once, and so is a module that does not fit by itself.
"""
import os, re, subprocess, sys

HEAP = 'Heap exhausted'                              # what GHC's runtime prints at the -M limit
CHECKING = re.compile(r'\s*Checking (\S+) \((.*)\)\.$')


def attempt(cmd):
    """Exit code, the files it began to check, in order, and whether it ran out of heap."""
    files, heap = [], False
    with subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          encoding='utf-8', errors='replace') as p:
        for line in p.stdout:
            print(line, end='', flush=True)
            m = CHECKING.match(line)
            if m:
                files.append(m.group(2))
            heap = heap or HEAP in line
    return p.returncode, files, heap


def say(text):
    print('resume: ' + text, file=sys.stderr, flush=True)


def run(cmd):
    # the program and its runtime options: what a module is checked with by itself
    agda = cmd[:cmd.index('-RTS') + 1] if '-RTS' in cmd else cmd[:1]
    target, before = os.path.realpath(cmd[-1]), None
    while True:
        code, files, heap = attempt(cmd)
        if code == 0 or not heap:
            return code if code >= 0 else 1
        # `files == before`: interfaces are not being kept, so trying again would not end
        if not files or os.path.realpath(files[-1]) == target or files == before:
            say(f'out of heap, and {files[-1] if files else cmd[-1]} does not fit by itself')
            return code if code > 0 else 1
        before = files
        say(f'out of heap; checking {files[-1]} by itself')
        code = run(agda + [files[-1]])
        if code != 0:
            return code


if __name__ == '__main__':
    sys.exit(run(sys.argv[1:]))
