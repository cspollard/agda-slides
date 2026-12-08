#!/usr/bin/env python3
"""Typecheck the Agda example in README.md.

usage: check_readme.py <agda command words...>

Writes the first ```agda block of README.md to _build/ReadmeCheck.agda as a module and runs the given
command on it (the Makefile passes `agda -i src -i _build`).  The example went stale once (it used a
form that had been replaced), so `make test` runs this.
"""
import os, re, subprocess, sys

root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
readme = open(os.path.join(root, "README.md")).read()
m = re.search(r"```agda\n(.*?)```", readme, re.S)
if not m:
    sys.exit("no agda block in README.md")
os.makedirs(os.path.join(root, "_build"), exist_ok=True)
target = os.path.join(root, "_build", "ReadmeCheck.agda")
with open(target, "w") as f:
    f.write("{-# OPTIONS --safe --without-K #-}\nmodule ReadmeCheck where\n\n" + m.group(1))
r = subprocess.run(sys.argv[1:] + [target], cwd=root, capture_output=True, text=True)
if r.returncode:
    print(r.stdout + r.stderr)
    sys.exit("FAIL README.md example does not typecheck")
print("ok   README.md example typechecks")
