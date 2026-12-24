#!/usr/bin/env python3
"""Checks the compiled library for branches and addresses that depend on a secret (x86-64 Linux; needs rustc, cc, setarch).

    tools/trace.py DIR [Avx512] [Avx2] [Portable]

It uses ShannonKEM's tracer, which adds code to the assembly that digests every basic block entered, every address and
the operands of every division. Runs with different secrets, and different changes to the ciphertext, must give the same
digests. Then it plants leaks in a second copy, and must find them.

Of ShannonKEM only the generic interface is traced here; that library's own trace covers the rest. All keys get the same
matrix in the LWE component, since the expansion of this public matrix has branches.
"""
import os, runpy, shutil, subprocess, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SHANNONKEM = ROOT + '/../../../000021-shannonkem-from-random-codes/code/implementation'
tracer = runpy.run_path(SHANNONKEM + '/tools/trace.py')
instrument, notes, PLANT, BACKENDS = (tracer[x] for x in ('instrument', 'notes', 'PLANT', 'BACKENDS'))
RUSTC = 'rustc --edition 2021 -Copt-level=3 -Ccodegen-units=1 --cap-lints allow --out-dir .'.split()
CHANGES = 13  # to the ciphertext; see trace_main.rs

# Where leaks are planted: file in src, the text before which the leak goes, and the secret values.
SITES = [
    ('keys.rs', 'wipe(bytes);', 'bytes.iter().copied()'),
    ('keys.rs', 'let (k2, _) = ', 'k1.expose().iter().copied()'),
    ('scheme/combination.rs', 'let (_, hashed) = ', 'h2.iter().copied()'),
    ('scheme/combination.rs', 'Ok(key)', 'key.iter().copied()'),
    ('scheme/encryption.rs', 'sort(h.cpu, copies);', 'group[..64].iter().map(|x| x >> 1)'),
    ('scheme/encryption.rs', 'Ok(kept)', 'kept[..64].iter().copied()'),
    ('scheme/encryption.rs', 'b[c] = reduce(', '[message[c / 8] >> (c % 8)]'),
    ('scheme/encryption.rs', 'message[c / 8] |= ', '[dot(&z, v)]'),
    ('scheme/lwe.rs', 'Ok((derive(', '[rejected]'),
    ('scheme/lwe.rs', 'let digest: ', '*w'),
]

def build(d, planted):
    def insert(f, before, new):
        text = open(f'{d}/src/{f}').read(); assert text.count(before) == 1, f'{f} has no single {before}'
        with open(f'{d}/src/{f}', 'w') as o: o.write(text.replace(before, new + before))
    def sh(*command): subprocess.run(command, cwd=d, check=True, env={**os.environ, 'SUPPORT': d + '/support.rs'})
    notes.clear()
    shutil.copytree(ROOT + '/src', d + '/src', dirs_exist_ok=True); shutil.copy(ROOT + '/README.md', d)
    insert('scheme/lwe.rs', 'let vectors = encryption::key(', 'if h.p.n > 128 { core::hint::black_box(&mut pk)[..SEED].fill(7) } ')
    for n, (f, before, secrets) in enumerate(SITES * planted, 1): insert(f, before, f'for x in {secrets} {{ crate::leak(x as u64, {4 * n}) }} ')
    with open(d + '/src/lib.rs', 'a') as o: o.write(PLANT * planted)
    support = open(SHANNONKEM + '/tools/trace_main.rs').read()
    with open(d + '/support.rs', 'w') as o: o.write(support[support.index('const LOG'):support.index('struct Source')])
    with open(d + '/rest.rs', 'w') as o: o.write('extern crate shannonkem;')
    rustc = RUSTC + ['--extern=shannonkem=../libshannonkem.rlib', '-Ldependency=..']
    sh(*rustc, '--crate-type=rlib', '--emit=asm,metadata', '--crate-name=eitherkem', 'src/lib.rs')
    sh(*rustc, '--crate-type=rlib', '--emit=asm', '--extern=eitherkem=libeitherkem.rmeta', *['--cfg=planted'] * planted, ROOT + '/tools/trace_main.rs')
    sh('cc', '-Wa,-W', '-r', '-nostdlib', '-o', 'traced.o', instrument(d + '/eitherkem.s'), instrument(d + '/trace_main.s'))
    sh(*rustc, '--crate-type=staticlib', 'rest.rs')
    sh('cc', '-o', 'traced', 'traced.o', 'librest.a')
    return d + '/traced'

def compare(exe, level, backend, runs, leak=0):
    """Run i has its own secrets and change i. Returns the number of equal traces and the first difference, if any."""
    first, equal = None, 0
    for i in range(runs):
        arguments = level // 2, BACKENDS.index(backend), 100 + i, i, leak
        r = subprocess.run(['setarch', '-R', exe] + ['%06d' % x for x in arguments], capture_output=True, text=True)
        assert not r.returncode, r.stderr
        steps = [line.split() for line in r.stdout.splitlines()]
        assert steps[0][1] == '1', 'this processor lacks ' + backend
        assert (steps[7][1] == '1') == (i == 0), 'wrong outcome'
        for step, other in zip(steps[1:], (first or [])[1:]):
            if step[2:] != other[2:]: return equal, f'run {i}, step {step[0]}'
            equal += 1
        first = first or steps
    return equal, None

def main(out, backends):
    os.makedirs(out, exist_ok=True); shutil.copy(ROOT + '/rust-toolchain.toml', out)
    subprocess.run(RUSTC + ['--crate-type=rlib', '--crate-name=shannonkem', SHANNONKEM + '/src/lib.rs'], cwd=out, check=True)
    exe, failed = build(out + '/clean', False), False
    for note in sorted(notes):
        print(note, 'in', len(notes[note]), 'functions'); failed |= note.startswith('UNTRACED')
    for b in backends:
        for level, runs in [(1, 4)] if b == 'Portable' else [(1, CHANGES), (3, 3), (5, 3)]:
            equal, difference = compare(exe, level, b, runs)
            print(f'{b}, level {level}:', 'DIFFERS at ' + difference if difference else f'{equal} traces equal', flush=True)
            failed |= bool(difference)
    exe, b = build(out + '/planted', True), backends[0]
    missed = [(f, n) for n, (f, _, _) in enumerate(SITES, 1) if not compare(exe, 1, b, 2, leak=4 * n + n % 4)[1]]
    false_alarm = bool(compare(exe, 1, b, 2)[1])
    print(f'{b}: found {len(SITES) - len(missed)} of {len(SITES)} planted leaks', *missed, *['FALSE ALARM'] * false_alarm)
    failed |= bool(missed) or false_alarm
    print('FAILED' if failed else 'passed')
    return failed

if __name__ == '__main__':
    sys.exit(main(os.path.abspath(sys.argv[1]), sys.argv[2:] or BACKENDS) if sys.argv[1:] else __doc__)
