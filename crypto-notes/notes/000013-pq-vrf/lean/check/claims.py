#!/usr/bin/env python3
"""claims.py [--check]: writes claims.txt from the files TOPS.txt, or compares it. Each folder with theorems, and each tie, is a part."""
import collections, glob, os, re, sys
os.chdir(os.path.dirname(os.path.abspath(__file__)) + '/..')
FIRST = '../../000001-threshold-ml-dsa/lean/ties/'
# Modules that take over 7 GB in a kernel.
HEAVY = 'Symmetric.Rows.Proof.Pairs Transparency.Witness.AesVector Vole.Gadget.Main'
# Keccak's rounds as polynomials take their tables from this file of lemmas.
READ = {'Standards.Fips202.Lemmas'}
# Modules under Witness/ whose theorems the pages cite as results.
CITED = '''Lattice.Exec.Witness.Total Lattice.Witness.Sponge Ring.Quantum.Witness.Goals Ring.Quantum.Witness.Twice
    Symmetric.Quantum.Witness.Keyed Symmetric.Quantum.Witness.RunsFresh'''
# A folder of shared definitions with no theorem listed, after the part that takes it.
JOINED = {'ties/VrfRefine/AsconVrf': 'ties/VrfRefine/Vole'}
NOTES = re.findall(r'(?m)^path = "(.*)"', open('lakefile.toml').read())
OWN = ' '.join(['.lake/build/lib/lean', '.'] + NOTES)
TIES = ':'.join(d + '.lake/build/lib/lean' for d in ('ties/', FIRST, '../../../tools/aeneas/library/')) + ' ' + ' '.join(['ties', '.', FIRST[:-1]] + NOTES)
folders = lambda at: sorted(d.rstrip('/') for d in glob.glob(at + '[A-Z]*/'))
used = {d for f in glob.glob('Vrf/**/*.lean', recursive=True) + glob.glob('ties/Vrf*/**/*.lean', recursive=True)
        for d in re.findall(r'(?m)^import (Standards\.\w+)', open(f, encoding='utf-8').read())}
text = '# Written by check/claims.py from the files TOPS.txt.\nlibrary Aeneas AeneasMeta\noptions -DautoImplicit=false\n'
barred = {d + x for d in used for x in ('.Fast', '.Kernel', '.Lemmas')} - READ
text += ' '.join(['proofs Forms'] + sorted(barred)) + '\nskip VrfRust Standards Forms\n'
text += 'heavy %s\n' % ' '.join('Vrf.' + x for x in HEAVY.split())
for folder in folders('Vrf/') + folders('ties/VrfRefine/') + ['ties/VrfRust']:
    if folder in JOINED.values(): continue
    tops = collections.defaultdict(set)
    for file in glob.glob(folder + '/**/TOPS.txt', recursive=True):
        for name, module, *_ in (l.split() for l in open(file, encoding='utf-8') if l.strip() and l[0] != '#'):
            tops[module].add(name)
    text += 'part %s %s\nmodules %s\n' % (folder, TIES if folder.startswith('ties/') else OWN, (folder + ' ' + JOINED.get(folder, '')).strip())
    for module, names in sorted(tops.items()):
        text += '%s %s %s\n' % ('witness' if 'Witness' in module.split('.') and module[4:] not in CITED.split() else 'claim', module, ' '.join(sorted(names)))
if sys.argv[1:] == ['--check']: sys.exit(text != open('claims.txt', encoding='utf-8').read() and 'claims.txt differs from the files TOPS.txt')
open('claims.txt', 'w', encoding='utf-8').write(text)
