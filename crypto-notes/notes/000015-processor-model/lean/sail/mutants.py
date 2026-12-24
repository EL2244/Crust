#!/usr/bin/env python3
"""mutants.py: injects one fault at a time into a copy of a model (mutants-arm.txt, mutants-x86.txt), rebuilds what depends on it up to one module, and prints where Lean refuses.
A line of these files names that module, a text and its replacement.  A refusal shows that a proof breaks, not that its statement has become false.
"limit" marks a proof that ran out of time or depth.  Needs a build; JOBS sets the number of processes, ONLY a regular expression on the lines to run."""
import os, re, subprocess, tempfile
from concurrent.futures import ThreadPoolExecutor
here = os.path.dirname(os.path.realpath(__file__))
path = os.environ.get('BUILT', '').split(':') if 'BUILT' in os.environ else subprocess.run(['lake', 'env', 'printenv', 'LEAN_PATH'], cwd=here, check=True, capture_output=True, text=True).stdout.strip().split(':')
source = lambda m: os.path.join(here, {'Isa': '..', 'X86': '.lake/models/x86'}.get(m.split('.')[0], ''), m.replace('.', '/') + '.lean')
imports = lambda m: re.findall(r'^import ((?:Isa|X86|Compose|SailArm|SailX86)\b\S*)', open(source(m)).read(), re.M)


def below(m, seen):      # m and what it imports, in the order of a build
    if m not in seen:
        for i in imports(m): below(i, seen)
        seen.append(m)
    return seen


def run(fault):
    what, module, target, change = fault
    order, changed = below(target, []), {module}
    with tempfile.TemporaryDirectory() as d:
        for m in order:      # links to the build, except for what is compiled again
            if any(i in changed for i in imports(m)): changed.add(m)
            os.makedirs(os.path.dirname(out := f'{d}/{m.replace(".", "/")}.olean'), exist_ok=True)
            if m not in changed:
                os.symlink(next(f for p in path if os.path.exists(f := p + out[len(d):])), out); continue
            text = open(source(m)).read(); new = change(text) if m == module else text
            if m == module and new == text: return f'not applied  {what}'
            open(file := out[:-6] + '.lean', 'w').write(new)
            try: r = subprocess.run(['lean', '--tstack=4000000', '-DmaxErrors=1', *['-DmaxHeartbeats=4000000'] * m.startswith('Isa'), '-R', d, '-o', out, file], env=dict(os.environ, LEAN_PATH=':'.join([d, *path])), capture_output=True, text=True, timeout=3600)
            except subprocess.TimeoutExpired: return f'limit {m}  {what}'
            if r.returncode:
                error = re.search('.*error.*', r.stdout)
                if not error or m == module: return f'broken {m}  {what}'
                return f'{"limit" if re.search("timeout|deep recursion|maximum recursion", error[0]) else "refused"} {m}  {what}'
    return f'{"passed" if module in order else "not applied"} {target}  {what}'


faults = []
for l in [l for f in ('arm', 'x86') if os.path.exists(g := f'{here}/mutants-{f}.txt') for l in open(g).read().splitlines()]:
    if m := re.fullmatch(r'\[(\w+) (\S+)\.lean\]', l): lib, module = m[1], m[2].replace('/', '.'); continue
    target, old, new = re.fullmatch(r'(\w+)  (.*) ⟹ ?(.*)', l).groups()
    faults.append((f'{lib} {old} ⟹ {new}'.strip(), module, f'{lib}.{target}', lambda t, a=old.replace('\\n', '\n'), b=new.replace('\\n', '\n'): t.replace(a, b, 1)))

with ThreadPoolExecutor(int(os.environ.get('JOBS', max(1, os.cpu_count() // 4)))) as pool:
    for line in pool.map(run, [f for f in faults if re.search(os.environ.get('ONLY', ''), f[0])]): print(line, flush=True)
