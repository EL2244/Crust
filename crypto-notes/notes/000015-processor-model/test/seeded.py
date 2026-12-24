#!/usr/bin/env python3
"""seeded.py RECORDS [TEST..]: writes each mutant of seeds.txt, one at a time, into a copy of the model; a test has to show it.
TEST is x86, a64, sve, text, decoder or observer (default: all for which RECORDS, filled by "OUT=RECORDS run.sh ARCH record", has what they need).  JOBS builds run at once.
With KEEP=DIR the programs for x86, a64 or sve are only built and kept; with KEPT=DIR they are taken from there, on a machine without Lean."""
import concurrent.futures, os, re, shutil, subprocess, sys, tempfile
here = os.path.dirname(os.path.realpath(__file__)); R = sys.argv[1]; KEEP, KEPT = os.environ.get('KEEP'), os.environ.get('KEPT')
both = all(os.path.exists(f'{R}/{a}.bytes') for a in ('x86', 'a64'))
tests = sys.argv[2:] or [t for t in ('x86', 'a64', 'sve') if os.path.exists(f'{R}/{t}.zst')] + ['text', 'decoder'] * both + ['observer']
seeds = [l.rstrip('\n').replace('\\n', '\n').split('\t') for l in open(here + '/seeds.txt') if l[0] != '#']
target = dict(x86=['difftest'], a64=['difftest64'], sve=['difftest64'], observer=['Isa.ObserverTest', 'Isa.Sym.LeakTest'], text=['crosscheck', 'xcheck64', 'Isa.X86.TextTest'], decoder=['agree'])
mnemonic = lambda l: re.sub(r'^(\{\w+\} )*', '', l).split()[0]
sh = lambda c, d: subprocess.run(c, shell=True, cwd=d, capture_output=True, text=True).stdout


def build(d, t, k):
    if KEPT: os.makedirs(d + '/.lake/build/bin', exist_ok=True); shutil.copy(f'{KEPT}/{k}', f'{d}/.lake/build/bin/{target[t][0]}'); return subprocess.run(['true'])
    r = subprocess.run(['lake', 'build'] + target[t], cwd=d, capture_output=True, text=True)
    if KEEP: sh(f'strip -o {KEEP}/{k} .lake/build/bin/{target[t][0]}', d)
    return r


def differ(d, t, names=None):
    """The forms in which the copy differs from the records, the assembler or the parser."""
    B = '.lake/build/bin'
    if t == 'text': return set(re.findall(r'.+', sh(f'{B}/crosscheck --format=elf --cc=gcc -I{here}/include {R}/x86.S; '
        f'{B}/xcheck64 --each --cc=aarch64-linux-gnu-gcc -I{here}/include -march=armv8.4-a+sha3+sb {R}/a64.S', d)))
    if t == 'decoder': return set(re.findall(r'.+', sh(';'.join(f'cat {R}/{a}.bytes {here}/{a}/encodings.txt | {B}/agree {a}' for a in ('x86', 'a64')), d)))
    out = set()
    for l, *args in dict(x86=[['x86']], a64=[['a64']], sve=[['sve', 'VL'], ['any', 'VL', 'any']])[t]:
        forms = [f if not names or re.fullmatch(f'({"|".join(names)})[bwlq]?', mnemonic(f)) else '-' for f in open(f'{R}/{l}.forms').read().splitlines()]
        open(d + '/forms', 'w').write('\n'.join(forms) + '\n')
        args = [open(R + '/vl').read().strip() if a == 'VL' else a for a in args]
        r = sh(f'zstd -dc {R}/{l}.zst | {B}/{target[t][0]} forms {" ".join(args)}', d)
        assert re.search('^forms .* run [1-9]', r, re.M), r[-300:]
        out |= set(re.findall(r'^DIFF (.*?): \[', r, re.M))
    return out


def one(seed):
    t, file, what, old, new = seed
    with tempfile.TemporaryDirectory() as d:
        if not KEPT:
            subprocess.run(['cp', '-a', base + '/.', d], check=True)
            p = f'{d}/Isa/{file}.lean'; text = open(p).read(); assert text.count(old) == 1, seed
            open(p, 'w').write(text.replace(old, new))
        r = build(d, t, seeds.index(seed))
        if t == 'observer' or t == 'text' and r.returncode:
            m = re.search(r'error: Isa/(\S+)\.lean', r.stdout)
            return 'not seen' if not m else 'seen' if m[1].endswith('Test') else 'does not build'
        if r.returncode: return 'does not build'
        if KEEP: return 'seen'
        names = what.split() if t == 'x86' else None
        now = differ(d, t, names)
        if not names and aside[t] - now: return 'seen'      # an emulator that made the records has the wrong meaning
        seen = {mnemonic(f) for f in now - aside[t]}
        return 'seen' if seen and all(any(re.fullmatch(n + '[bwlq]?', s) for s in seen) for n in names or []) else 'not seen'


with tempfile.TemporaryDirectory() as base, concurrent.futures.ThreadPoolExecutor(int(os.environ.get('JOBS', 4))) as pool:
    if not KEPT:
        shutil.copytree(here + '/../lean', base, dirs_exist_ok=True, ignore=shutil.ignore_patterns('sail', '.lake'))
        open(base + '/lakefile.toml', 'w').write('name = "seeded"\nleanOptions = {linter.all = false, maxHeartbeats = 4000000}\n[[lean_lib]]\nname = "Isa"\n' +      # only what a test imports is built
            ''.join(f'[[lean_exe]]\nname = "{x}"\nsrcDir = "tools"\nroot = "{x.capitalize()}"\n' for x in ('difftest', 'difftest64', 'crosscheck', 'xcheck64', 'agree')))
    aside = {}
    for t in tests:
        r = build(base, t, t); assert not r.returncode, r.stdout[-500:]
        if t != 'observer' and not KEEP: aside[t] = differ(base, t)
        if t in ('x86', 'a64', 'sve') and not KEEP: print(f'{t}: the unchanged model differs in {len(aside[t])} forms', *sorted(aside[t]), sep='; ', flush=True)
    todo = [s for s in seeds if s[0] in tests]; bad = 0
    for s, r in zip(todo, pool.map(one, todo)):
        bad += r != 'seen'; print(f'{r}: {s[0]} {s[1]} {s[2]}: {s[4].splitlines()[0] if s[4].strip() else "without " + s[3].strip()}', flush=True)
    print(len(todo), 'mutants,', len(todo) - bad, 'seen')
sys.exit(bad > 0)
