#!/usr/bin/env python3
"""Checks the compiled library for branches and addresses that depend on a secret (x86-64 Linux; needs rustc, cc, setarch).

    tools/trace.py DIR [Avx512] [Avx2] [Portable]

It compiles a copy of the crate in DIR, with the release flags and the toy sets, and adds code to the assembly that
digests every basic block entered, the stack pointer, the registers of every memory operand and indirect jump, the
operands of every division, the mask of every masked access, the indices of every gather and scatter, and the arguments
of memcpy and its kin. Runs with different secrets must give the same digests. Then it plants leaks in a second copy,
and must find them.

All keys get the same matrix, since the portable code takes addresses from this public matrix. No thread starts, so the
parts that threads would share run one after the other. Of hand-written assembly only the arguments are seen.
"""
import os, re, shutil, subprocess, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SETS = ['1', '3', '5', 'k', 'l', 'm', 'n', 'o', 'g', 'h']  # the three levels, then the toy sets
BACKENDS = ['Avx512', 'Avx2', 'Portable']

# The 64-bit register that holds each smaller one.
full = {}
for r in 'ax bx cx dx'.split(): full.update({x: 'r' + r for x in ('r' + r, 'e' + r, r, r[0] + 'l', r[0] + 'h')})
for r in 'si di bp sp'.split(): full.update({x: 'r' + r for x in ('r' + r, 'e' + r, r, r + 'l')})
for n in range(8, 16): full.update({'r%d%s' % (n, s): 'r%d' % n for s in ('', 'd', 'w', 'b')})
IMPLICIT = re.compile(r'(i?mul|i?div|cq|cl|cw|cb|cd|rep|call|cpuid|rd|xgetbv|pop|leave|lock|cmpxchg|xchg|xadd|v?pcmp.str|syscall|stos|movs[bwlq]$|lods|lahf)')
ODD = re.compile(r'compress|expand|pdep|pext[lq]?$|v?(div|sqrt)[sp][sd]|xlat|bt[crs]?[lqw]? mem')
names, notes = [], {}

def digest(*sources, block=0, entry=None, mask=None):
    """Instructions that add these values to the digest and leave all registers and flags as they were."""
    a, b = [r for r in ('r11', 'r10', 'r9', 'r8') if r not in ' '.join(sources)][:2]
    o = ['movq %%%s, trace_save(%%rip)' % a, 'movq trace_hash(%%rip), %%%s' % a]
    if block: o += ['leaq %d(%%%s), %%%s' % (block, a, a), 'crc32q %%rsp, %%%s' % a]
    for s in sources:
        size, x = s.split(' ', 1)
        o.append('crc32%s %s, %%%s%s' % (size, x, a, '' if size == 'q' else 'd'))
    if mask or entry is not None:
        o.append('movq %%%s, trace_save+8(%%rip)' % b)
        if mask: o += ['kmovq %%%s, %%%s' % (mask, b), 'crc32q %%%s, %%%s' % (b, a)]
        else: o += [x.replace('A', a).replace('B', b) for x in ('movq trace_at(%rip), %B', 'movl %Ad, (%B)', 'movl $' + str(entry) + ', 4(%B)', 'leaq 8(%B), %B', 'movq %B, trace_at(%rip)')]
        o.append('movq trace_save+8(%%rip), %%%s' % b)
    return ['\t' + x for x in o + ['movq %%%s, trace_hash(%%rip)' % a, 'movq trace_save(%%rip), %%%s' % a]]

def instrument(path):
    """Writes a traced copy of an assembly file, and returns its path."""
    o, funcs, bare, app, seen, fn = [], set(), True, False, set(), ''
    for n, line in enumerate(open(path).read().split('\n'), 1):
        line = line.replace('rdseedq', 'rdseed'); s = line.strip()
        if s.startswith('.prefalign'): continue
        if s in ('#APP', '#NO_APP'): app = s == '#APP'; seen = set()
        # the assembly in sys/keccak.rs: the registers that give its addresses and counts
        if s == '#APP' and '3sys6keccak' in fn: o += digest('q %rdi', 'q %rax') + (digest('q %rsi', 'q %rdx', 'q %r8', 'q %r9') if '6sponge' in fn else [])
        m = re.match(r'\.type\s+(\S+),@function', s)
        if m: funcs.add(m.group(1))
        if s[:-1] in funcs and s.endswith(':'):
            fn = s[:-1]; bare = fn.startswith('trace_') or fn == 'main'; names.append(fn); seen = set()
            o += [line] + ([] if bare else digest(block=n, entry=len(names) - 1)); continue
        if s.startswith('.Lfunc_end'): bare = True
        if bare or app or not s or s[0] == '#': o.append(line); continue
        if s[0] == '.' or s.endswith(':'):
            o.append(line)
            if re.match(r'\.LBB\w+:', s): o += digest(block=n); seen = set()
            continue
        line = re.sub(r'\b(memcpy|memmove|memset|memcmp)@', r'trace_\1@', line.replace('bcmp@', 'memcmp@'))
        s = line.split('#')[0].strip(); op, args = (s.split(None, 1) + [''])[:2]
        mem = [] if re.match('lea|nop', op) else re.findall(r'\(([^)]*)\)', s)
        regs = [r for x in mem for r in re.findall(r'%(\w+)', x) if r not in ('rip', 'rsp')]
        note = lambda k: notes.setdefault(k, set()).add(fn)
        if ODD.search(op + (' mem' if mem and args[0] == '%' else '')): note('UNTRACED ' + op)
        vec = [r for r in regs if r not in full]; regs = [r for r in regs if r in full]
        if 'maskmov' in op: vec.append(re.findall(r', %(.mm\d+)', s)[0])
        if 'gather' in op and args[0] == '%': vec.append(args[1:args.index(',')])
        for r in vec:
            note('vector of indices or mask (traced) ' + op)
            o += ['\tvmovups %%%s, trace_vec(%%rip)' % r] + digest(*['q trace_vec+%d(%%rip)' % i for i in range(0, 16 << 'xyz'.index(r[0]), 8)])
        if op.startswith('rep'): regs += re.findall(r'^bsf\w\s+%(\w+)', args) if args.startswith('bsf') else ['rcx', 'rdi']
        if re.match('call|jmp|notrack', op):
            regs += re.findall(r'\*%(\w+)', s)
            if mem and '%rip' not in s: o += digest('q ' + s.split('*')[1])
        new = sorted(set(full[r] for r in regs) - seen); seen |= set(new)
        k = re.search(r'\{%(k\d)\}', s) if mem else None
        if k: note('masked access (mask traced) ' + op)
        if new or k: o += digest(*['q %' + r for r in new], mask=k and k.group(1))
        if re.match(r'i?div[bwlq]$', op):
            note('division (operands traced)'); z = op[-1]
            o += digest(*{'q': ['q %rax', 'q %rdx'], 'l': ['l %eax', 'l %edx'], 'w': ['w %ax', 'w %dx'], 'b': ['w %ax']}[z], z + ' ' + args)
        o.append(line)
        if IMPLICIT.match(op): seen = set()
        seen -= {full.get(r) for r in re.findall(r'%(\w+)', re.sub(r'\([^)]*\)', '', s))}
        if op[0] == 'j' and op[:3] != 'jmp': o += digest(block=n)
    open(path + '.traced.s', 'w').write('\n'.join(o))
    return path + '.traced.s'

# A leak of one bit, of four kinds: a branch, an address, a division and a length.
PLANT = '''
pub static PLANTED: core::sync::atomic::AtomicU16 = core::sync::atomic::AtomicU16::new(0);
#[inline(always)]
pub(crate) fn leak(x: u64, site: u16) {
    use core::hint::black_box as b;
    match PLANTED.load(core::sync::atomic::Ordering::Relaxed).wrapping_sub(site) {
        0 => if x & 1 == 1 { b(0); },
        1 => { b(b(&[0u8; 2])[x as usize & 1]); }
        2 => { b(b(1u64 << 40) / (x & 1 | 1 << 33)); }
        3 => b(&mut [0u8; 80])[..64 + (x as usize & 1)].fill(b(1)),
        _ => (),
    }
}
'''
# Where leaks are planted: file in src/scheme, the text before which the leak goes, and the secret.
SITES = [
    ('sample.rs', '(*x, carry) = ', '(y >> 64) as u64'),
    ('sample.rs', 'off = r.sub', 'o[0] as u64 >> 1'),
    ('kem.rs', 'bad |= c.', 'both.iter().sum::<u32>() as u64'),
    ('kem.rs', 'sum.iter_mut().zip(&a[LINK', 'a[0]'),
    ('kem.rs', 'for i in 0..1 << b {', 's.to64(m)[0]'),
    ('kem.rs', 'cells.iter_mut().enumerate().for_each(|(j, o)|', 'more[0][0]'),
    ('kem.rs', 'd[i] = ((', 't[2 * i]'),
    ('kem.rs', 'for (a, z) in pre_key', 'refuse as u64'),
    ('products.rs', 'let count = count.wrapping_add(', 'short as u64'),
    ('products.rs', 'let [x, y] = a.as_chunks', 'sums[0][0]'),
    ('route.rs', 's.st32(&mut x[r * w], 0, v[r]);', 's.to32(v[r])[0].count_ones() as u64'),
    ('matrix.rs', 'a[BLOCK - 1] = ', 's.to64(id)[0]'),
    ('code.rs', 'let (cut, head) =', 'keys[n] as u64'),
    ('code/slots.rs', 'let (d, mask) =', 'by as u64'),
    ('code/search.rs', 'let (d, v) =', 'now as u64'),
    ('code/search.rs', 'let (mut bytes, ', 'self.near[0][0] as u64'),
    ('gather.rs', 'let next = s.add32', 'less as u64'),
    ('gather.rs', 'let past = ', 'x as u64'),
]
# Lets trace_main.rs change the ranks of the key (0) or of the sender (1), to make vectors that no seed within reach gives.
HOOK = '''
pub(crate) fn rare(x: &mut [u8], k: usize, t: usize, who: usize) {
    extern "C" { fn trace_rare(x: *mut u8, n: usize, k: usize, t: usize, who: usize); }
    unsafe { trace_rare(x.as_mut_ptr(), x.len(), k, t, who) }
}
'''
# Text of scheme/kem.rs, and what is put after it.
PATCHES = [
    ('ranks(h.p.a.k, h.p.a.t, &mut numbers);', 'crate::rare(&mut numbers, h.p.a.k, h.p.a.t, 0);'),
    ('ranks(h.p.b.k, h.p.b.t, x));', 'crate::rare(&mut raw[PRE_KEY + TAG..], h.p.b.k, h.p.b.t, 1);'),
    ('more(s, stream, seed);', 'seed.fill(7);'),
]
# Key generation without its consistency test, which a toy key can fail, and the sender's sampler alone.
EXTRA = '''
impl<R: KemSet> SecretKey<R> {
    pub const TWICE_K: u64 = 2 * R::PLAN.b.k as u64;
    pub fn tries(&self) -> u64 { self.tries }
    pub fn untried(x: &mut [u8], o: Options) -> Result<(Self, PublicKey<R>), Error> { Self::pair(x, o) }
    #[inline(never)] pub fn ranks_only(x: &mut [u8]) { crate::scheme::sample::ranks(R::PLAN.b.k, R::PLAN.b.t, x) }
}
'''

def build(d, planted):
    def append(f, text):
        with open(f'{d}/src/{f}', 'a') as o: o.write(text)
    def replace(f, old, new, count=1):
        text = open(f'{d}/src/scheme/{f}').read(); assert old in text, f'{f} has no {old}'
        with open(f'{d}/src/scheme/{f}', 'w') as o: o.write(text.replace(old, new, count))
    def sh(*command): subprocess.run(command, cwd=d, check=True)
    names.clear(); notes.clear()
    shutil.copytree(ROOT + '/src', d + '/src', dirs_exist_ok=True); shutil.copy(ROOT + '/README.md', d)
    shutil.copy(ROOT + '/rust-toolchain.toml', d)
    append('keys.rs', ''.join(re.findall(r'(?s)set!\(\s*T[ghk-o] .*?;\n', open(d + '/src/tests/kem.rs').read())) + EXTRA)
    append('lib.rs', HOOK + PLANT * planted)
    replace('gather.rs', '#[cfg(test)]\n        (', '(', -1)  # the grids of the toy sets
    for old, more in PATCHES: replace('kem.rs', old, old + more)
    for n, (f, old, secret) in enumerate(SITES * planted, 1): replace(f, old, f'crate::leak({secret}, {4 * n}); {old}')
    rustc = 'rustc --edition 2021 -Copt-level=3 -Ccodegen-units=1 --cap-lints allow --out-dir .'.split()
    sh(*rustc, '--crate-type=rlib', '--emit=asm,metadata', '--crate-name=shannonkem', 'src/lib.rs')
    sh(*rustc, '--crate-type=rlib', '--emit=asm', '--extern=shannonkem=libshannonkem.rmeta', *['--cfg=planted'] * planted, ROOT + '/tools/trace_main.rs')
    sh('cc', '-Wa,-W', '-r', '-nostdlib', '-o', 'traced.o', instrument(d + '/shannonkem.s'), instrument(d + '/trace_main.s'))
    sh(*rustc, '--crate-type=staticlib', '--crate-name=only_std', '/dev/null')
    sh('cc', '-o', 'traced', 'traced.o', 'libonly_std.a')
    return d + '/traced'

def compare(exe, which, backend, runs, threads=1, leak=0):
    """Traces the runs (key, coins, damage to the ciphertext). Returns the number of equal traces and the first difference, if any."""
    first, equal = {}, 0
    for key, coins, damage in runs:
        arguments = SETS.index(which), BACKENDS.index(backend), key, coins, damage, leak, threads
        r = subprocess.run(['setarch', '-R', exe] + ['%06d' % x for x in arguments], capture_output=True, text=True)
        if which.isalpha() and r.returncode and 'Malformed' in r.stderr: continue  # a toy key that fails the weight check
        assert not r.returncode, r.stderr
        steps = [line.split() for line in r.stdout.splitlines()]
        assert steps[0][1] == '1', 'this processor lacks ' + backend
        assert (steps[3][1] == '1') == (damage == 0), 'wrong outcome'
        for step, result, *trace in steps[1:]:
            # Public: the number of rejected candidates, which also moves later heap addresses, and a refusal that is asked for.
            public = {'1': result, '2': steps[1][1], '5': (steps[1][1], result)}.get(step)
            other = first.setdefault((step, public), trace)
            if trace != other:
                same = [a for a, b in zip(trace[2:], other[2:]) if a == b]
                return equal, f'key {key}, step {step}' + (', after entering ' + names[int(same[-1].split(':')[1])] if same else '')
            equal += other is not trace
    assert equal, 'nothing compared'
    return equal, None

# Toy sets: every kind of damage under two keys, then more keys. Full size: the hundred thousands choose a case of trace_rare.
TOY = [(7 + damage % 2, 9, damage) for damage in range(9)] + [(100 + i, 200 + i, i) for i in range(7)]
USUAL = [(7, 9, 0), (8, 10, 5), (100007, 11, 8), (200007, 12, 0), (600007, 13, 2)]
RARE_KEY = [(300007, 9, 0), (400008, 10, 5)]
RARE_SENDER = [(500007, 9, 0), (500008, 10, 5)]

def main(out, backends):
    failed = False
    exe = build(out + '/clean', False)
    for note in sorted(notes):
        print(note, 'in', len(notes[note]), 'functions'); failed |= note.startswith('UNTRACED')
    for b in backends:
        jobs = [('toy ' + s, s, TOY, 1) for s in SETS[3:]] + [('toy %s in three parts' % s, s, TOY, 3) for s in 'gm']
        if b == 'Portable':
            jobs += [('level 1', '1', USUAL[:4], 1)]
        else:
            jobs += [('level 1', '1', USUAL, 1), ('level 3', '3', USUAL[:3], 1), ('level 5', '5', USUAL[:3], 1)]
            jobs += [("level 1, the key's slow case", '1', RARE_KEY, 1), ("level 1, the sender's slow case", '1', RARE_SENDER, 1)]
        for title, s, runs, threads in jobs:
            equal, difference = compare(exe, s, b, runs, threads)
            print(f'{b}, {title}:', 'DIFFERS at ' + difference if difference else f'{equal} traces equal', flush=True)
            failed |= bool(difference)
    exe = build(out + '/planted', True)
    for b in backends:
        sites = [(n, f, 'g' if f == 'gather.rs' else 'k') for n, (f, _, _) in enumerate(SITES, 1) if (f, b) != ('gather.rs', 'Portable')]
        missed = [(f, n, kind) for n, f, s in sites for kind in range(4) if not compare(exe, s, b, TOY, leak=4 * n + kind)[1]]
        false_alarm = any(compare(exe, s, b, TOY)[1] for s in 'gk')
        print(f'{b}: found {4 * len(sites) - len(missed)} of {4 * len(sites)} planted leaks', *missed, *['FALSE ALARM'] * false_alarm, flush=True)
        failed |= bool(missed) or false_alarm
    print('FAILED' if failed else 'passed')
    return failed

if __name__ == '__main__':
    sys.exit(main(os.path.abspath(sys.argv[1]), sys.argv[2:] or BACKENDS) if sys.argv[1:] else __doc__)
