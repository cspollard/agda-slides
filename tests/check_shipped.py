#!/usr/bin/env python3
"""Every deck under src/Slides/Examples (a top-level definition whose type ends in `Talk`) is
checked in Backend/Render/Shipped, as `Alias.name` for an `import Module as Alias` there.  A deck
in an executable (`*Main.agda`) fails: Shipped cannot import it, so it belongs in its own module.
RUNTIME_ONLY lists decks too big to check while typechecking (the driver still checks them).
usage: tests/check_shipped.py"""
import glob, os, re, sys
root = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')
src = os.path.join(root, 'src')
shipped = open(os.path.join(src, 'Slides/Backend/Render/Shipped.agda'), encoding='utf-8').read()
alias = dict(re.findall(r'^import (\S+) as (\S+)$', shipped, re.M))
code = re.sub(r'--.*', '', shipped)

RUNTIME_ONLY = {'Slides.Examples.ColliderSlides.collider'}

decks, missing = 0, []
for path in sorted(glob.glob(os.path.join(src, 'Slides/Examples/**/*.*agda*'), recursive=True)):
    if path.endswith('.agdai'):
        continue
    text = open(path, encoding='utf-8').read()
    if path.endswith('.lagda.md'):
        text = '\n'.join(re.findall(r'^```agda\n(.*?)^```', text, re.M | re.S))
    module = os.path.relpath(path, src).split('.')[0].replace(os.sep, '.')
    # signatures at column 0: `a b : ... Talk`
    for names, _ in re.findall(r'^([^\s\-{(][^:\n]*?) : ([^\n]*\bTalk)[ \t]*(?:--.*)?$', text, re.M):
        for name in names.split():
            if f'{module}.{name}' in RUNTIME_ONLY:
                continue
            decks += 1
            a = alias.get(module)
            if a is None or not re.search(re.escape(f'{a}.{name}') + r'(?![\w\'])', code):
                missing.append(f'{module}.{name}')

ok = decks > 0 and not missing
print(('ok   ' if ok else 'FAIL ') + f'every example deck is in Render/Shipped ({decks} decks)')
for m in missing:
    print(f'  missing: {m}')
sys.exit(0 if ok else 1)
