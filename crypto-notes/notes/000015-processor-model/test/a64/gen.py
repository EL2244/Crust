#!/usr/bin/env python3
"""gen.py FORMS OUT.S [VL]: one stub for each line of FORMS (an AArch64 instruction in the text form of the code).

T is a code label (the target of branches), D a data label in the middle of the test buffer.  Each stub loads the
state from sbefore (288 words, numbered as Loc: x_n in Loc.v n 7, sp in Loc.v 31 5, FPSR in Loc.v 31 7,
N Z C V in 18 17 16 19, FPCR in 20, v_n in lanes 0 and 1) through a register that the form does not name, runs the
form, and stores the state to safter through the same register.  That register's value is the address of sbefore
before and after, so the record is true of it as well.  With VL (128 or 256) the stubs load and store whole SVE registers
(lanes 0 .. VL/64-1) and the predicates p0 .. p15 (Loc.v n 4)."""
import re, sys
forms = [l.strip() for l in open(sys.argv[1]) if l.strip() and not l.startswith("#")]
VLB = int(sys.argv[3]) if len(sys.argv) > 3 else 0
X = lambda n: 8 * (32 + 8 * n + 7)
V = lambda n: 8 * (32 + 8 * n)
SP, FPSR, DIT = 8 * (32 + 8 * 31 + 5), 8 * (32 + 8 * 31 + 7), 8 * (32 + 8 * 31 + 6)
o = ['.arch armv8.4-a+sha3+sb+aes+dotprod'] + ['.arch_extension sve', '.arch_extension sve2'] * bool(VLB) + ['.macro FASTP_ADR reg, sym', 'adrp \\reg, \\sym', 'add \\reg, \\reg, :lo12:\\sym', '.endm',
     '.text', '.globl run_stub', 'run_stub:', 'stp x29, x30, [sp, -176]!', 'mov x29, sp']
o += ['stp x%d, x%d, [sp, %d]' % (19 + 2 * i, 20 + 2 * i, 16 + 16 * i) for i in range(5)]
o += ['stp d%d, d%d, [sp, %d]' % (8 + 2 * i, 9 + 2 * i, 96 + 16 * i) for i in range(4)]
o += ['adrp x1, saved', 'add x1, x1, :lo12:saved', 'mov x2, sp', 'str x2, [x1]', 'br x0']

def load(s):
    t = ['adrp x%d, sbefore' % s, 'add x%d, x%d, :lo12:sbefore' % (s, s)]
    t0, t1, t2, t3 = [r for r in range(29) if r != s][:4]
    t += ['adrp x%d, hasdit' % t0, 'ldr x%d, [x%d, :lo12:hasdit]' % (t0, t0), 'cbz x%d, 1f' % t0, 'ldr x%d, [x%d, %d]' % (t0, s, DIT),
          'lsl x%d, x%d, 24' % (t0, t0), 'msr dit, x%d' % t0, '1:']
    if VLB:
        t += ['ldr z%d, [x%d, #%d, mul vl]' % (n, s, V(n) // (VLB // 8)) for n in range(32)]
        t += [l for n in range(16) for l in ('add x%d, x%d, %d' % (t0, s, V(n) + 32), 'ldr p%d, [x%d]' % (n, t0))]
    else:
        t += ['ldr q%d, [x%d, %d]' % (n, s, V(n)) for n in range(32)]
    t += ['ldr x%d, [x%d, %d]' % (t0, s, 8 * 16), 'ldr x%d, [x%d, %d]' % (t1, s, 8 * 17), 'ldr x%d, [x%d, %d]' % (t2, s, 8 * 18),
          'ldr x%d, [x%d, %d]' % (t3, s, 8 * 19), 'lsl x%d, x%d, 31' % (t2, t2), 'orr x%d, x%d, x%d, lsl 30' % (t2, t2, t1),
          'orr x%d, x%d, x%d, lsl 29' % (t2, t2, t0), 'orr x%d, x%d, x%d, lsl 28' % (t2, t2, t3), 'msr nzcv, x%d' % t2,
          'ldr x%d, [x%d, %d]' % (t0, s, 8 * 20), 'msr fpcr, x%d' % t0, 'ldr x%d, [x%d, %d]' % (t0, s, FPSR), 'msr fpsr, x%d' % t0,
          'ldr x%d, [x%d, %d]' % (t0, s, SP), 'mov sp, x%d' % t0]
    t += ['ldr x%d, [x%d, %d]' % (n, s, X(n)) for n in range(31) if n != s]
    return t

def post(s, taken):
    t = ['post%d_%d:' % (s, taken), 'add x%d, x%d, 2304' % (s, s)]
    t += ['str x%d, [x%d, %d]' % (n, s, X(n)) for n in range(31) if n != s]
    if VLB:
        t += ['str z%d, [x%d, #%d, mul vl]' % (n, s, V(n) // (VLB // 8)) for n in range(32)]
        t += [l for n in range(16) for l in ('add x0, x%d, %d' % (s, V(n) + 32), 'str p%d, [x0]' % n)]
    else:
        t += ['str q%d, [x%d, %d]' % (n, s, V(n)) for n in range(32)]
    t += ['mov x0, sp', 'str x0, [x%d, %d]' % (s, SP), 'mrs x0, nzcv']
    t += ['ubfx x1, x0, %d, 1' % b + '\nstr x1, [x%d, %d]' % (s, 8 * l) for b, l in ((31, 18), (30, 17), (29, 16), (28, 19))]
    t += ['mrs x0, fpcr', 'str x0, [x%d, %d]' % (s, 8 * 20), 'mrs x0, fpsr', 'str x0, [x%d, %d]' % (s, FPSR)]
    t += ['adrp x0, hasdit', 'ldr x0, [x0, :lo12:hasdit]', 'cbz x0, 1f', 'mrs x0, dit', 'ubfx x0, x0, 24, 1', 'str x0, [x%d, %d]' % (s, DIT), '1:']
    t += ['mov x0, %d' % taken, 'adrp x1, taken', 'str x0, [x1, :lo12:taken]', 'mov x0, 0', 'msr fpcr, x0',
          'adrp x1, saved', 'ldr x2, [x1, :lo12:saved]', 'mov sp, x2']
    t += ['ldp x%d, x%d, [sp, %d]' % (19 + 2 * i, 20 + 2 * i, 16 + 16 * i) for i in range(5)]
    t += ['ldp d%d, d%d, [sp, %d]' % (8 + 2 * i, 9 + 2 * i, 96 + 16 * i) for i in range(4)]
    t += ['ldp x29, x30, [sp], 176', 'ret']
    return t

used = set()
tab = []
for n, f in enumerate(forms):
    named = {int(x) for x in re.findall(r'\b[xwqdsvhbz](\d+)\b', f)}
    s = next(r for r in range(28, 1, -1) if r not in named)
    used.add(s)
    body = re.sub(r'\bT\b', 't%d' % n, f)
    if f.startswith('adrp x30'): body = 'b 2f\n.p2align 12\n.skip 4092\n2: ' + body      # the last word of a page
    o += ['s%d:' % n] + load(s) + [body, 'n%d:' % n, 'b post%d_0' % s, 't%d:' % n, 'b post%d_1' % s]
    mn = f.split()[0]
    base = index = -1; disp = 0
    m = re.search(r'\[\s*(x\d+|sp)\s*(?:,\s*([-#\w]+))?(?:,\s*([-#\w]+))?', f)
    if m and not mn.startswith('prfm'):
        base = 32 if m.group(1) == 'sp' else int(m.group(1)[1:])
        if m.group(2):
            if re.match(r'[xw]\d+$', m.group(2)): index = int(m.group(2)[1:])
            else: disp = int(m.group(2).lstrip('#'), 0)
        if 'mul vl' in f:       # in vectors, or in predicates for a p register
            disp *= VLB // 64 if re.match(r'(ldr|str) p', f) else VLB // 8
    m = re.search(r'\],\s*#?(-?\w+)', f)
    if m and not re.match(r'[xw]\d+$', m.group(1)): disp = 0
    ret = 30 if mn == 'ret' else int(f.split()[1][1:]) if mn in ('br', 'blr') else -1      # the register that holds the target
    fp = int(bool(re.match(r'f(add|sub|mul|mla|mls|neg)$', mn)))
    m = re.search(r'#?(\d+)$', f)
    tab.append('.quad s%d, n%d, t%d, %d, %d, %d, %d, %d, %d, %s' % (n, n, n, base, index, disp, ret, fp, s, m.group(1) if m and ' ' + m[0] in f else 0))
o += [l for s in sorted(used) for t in (0, 1) for l in post(s, t)]
o += ['.data', '.globl forms, nforms, sbefore, safter, taken, buf, hasdit, vlbits', '.p2align 6', 'forms:'] + tab
o += ['nforms: .quad %d' % len(forms), 'saved: .quad 0', 'taken: .quad 0', 'hasdit: .quad 0', 'vlbits: .quad %d' % VLB, '.p2align 6',
      'sbefore: .skip 2304', 'safter: .skip 2304', '.p2align 12', '.skip 3072', 'buf: .skip 512', 'D: .skip 512', '.skip 4096',
      '.section .note.GNU-stack,"",@progbits']
open(sys.argv[2], 'w').write('\n'.join(o) + '\n')
