#!/usr/bin/env python3
"""lattice.py > FORMS: the integer forms on narrow elements, in every arrangement, with sources apart and on the destination."""
full, half = {8: '16b', 16: '8h', 32: '4s', 64: '2d'}, {8: '8b', 16: '4h', 32: '2s'}
letter = {8: 'b', 16: 'h', 32: 's', 64: 'd'}
both = lambda ws: [a for w in ws for a in (full[w], half[w])]
out = []
def three(ops, arrs):
    out.extend(f'{o} v1.{a}, v{n}.{a}, v{m}.{a}' for o in ops.split() for a in arrs for n, m in ((2, 3), (1, 2), (2, 2)))
three('sqdmulh sqrdmulh', both([16, 32]))
three('mul mla mls uhadd umax umin', both([8, 16, 32]))
three('add sub ushl cmeq cmhi cmhs cmge cmtst addp zip1 zip2 uzp1 uzp2 trn1 trn2', both([8, 16, 32]) + ['2d'])
for o in 'sqdmulh sqrdmulh mul mla mls'.split():
    out += [f'{o} v1.{a}, v2.{a}, v{m}.{letter[w]}[{i}]' for w in (16, 32) for a in both([w]) for i in range(128 // w) for m in (3, 1)]
    out += [f'{o} v1.4s, v2.4s, v31.s[1]', f'{o} v30.8h, v29.8h, v15.h[7]']
for w in (8, 16, 32):
    wide = full[2 * w]
    for up, a in (('', half[w]), ('2', full[w])):
        out += [f'{o}{up} v1.{wide}, v2.{a}, v3.{a}' for o in 'smull smlal umlsl uaddl ssubl'.split()]
        out += [f'smlal{up} v1.{wide}, v2.{a}, v3.{letter[w]}[{i}]' for i in (0, 1, 128 // w - 1) if w > 8]
        out += [f'{o}{up} v1.{wide}, v2.{wide}, v3.{a}' for o in 'uaddw saddw usubw ssubw'.split()]
        out += [f'rshrn{up} v1.{a}, v2.{wide}, #{k}' for k in (1, 2, w // 2 + 1, w - 1, w)]
        out += [f'{o}{up} v1.{wide}, v2.{a}, #{k}' for o in ('ushll', 'sshll') for k in (0, 1, w - 1)]
    out += [f'addhn v1.{half[w]}, v{n}.{wide}, v3.{wide}' for n in (2, 1)]
    out += [f'umaxv {letter[w]}1, v{n}.{a}' for a in both([w]) if w > 8 and a != '2s' for n in (2, 1)]
    out += [f'uaddlv {letter[2 * w]}1, v2.{a}' for a in both([w]) if a != '2s']
for w in (8, 16, 32, 64):
    for a in [full[w]] + ([half[w]] if w < 64 else []):
        out += [f'{o} v1.{a}, v2.{a}, #{k}' for o in 'urshr ushr ssra usra sri'.split() for k in (1, 2, w // 2 + 1, w - 1, w)]
        out += [f'{o} v1.{a}, v2.{a}, #{k}' for o in ('shl', 'sli') for k in (0, 1, w - 1)]
        out += [f'{o} v1.{a}, v2.{a}' for o in ('abs', 'neg')] + [f'cmeq v1.{a}, v2.{a}, #0']
        for first in (1, 30):
            for o, n in (('ld1', 1), ('ld1', 2), ('ld1', 3), ('ld1', 4), ('ld2', 2), ('ld3', 3), ('st2', 2)):
                regs = ', '.join(f'v{(first + k) % 32}.{a}' for k in range(n))
                out += [f'{o} {{{regs}}}, [x1]{p}' for p in ('', f', #{n * (16 if a == full[w] else 8)}')]
            out += [f'ld1r {{v{first}.{a}}}, [x1]{p}' for p in ('', f', #{w // 8}')]
out += [f'cnt v1.{a}, v2.{a}' for a in both([8])]
out += [f'movi v1.{a}, #{v}{s}' for a in both([32]) for v in (0, 0x81, 255) for s in ('', ', msl #8', ', msl #16')]
out += [f'movi v1.{a}, #{v}' for a in both([16]) for v in (0, 0x81)]
out += [f'{o} {r}1, [x2{d}' for o in ('ldr', 'str') for r in 'sdq' for d in (']', ', #16]', ', #-3]!', '], #5', ', x3]')]
out += [f'tbl v1.{a}, {{{", ".join(f"v{(f + k) % 32}.16b" for k in range(n))}}}, v{m}.{a}' for a in both([8]) for n in (1, 2, 3, 4) for f, m in ((2, 7), (30, 1), (1, 6))]
print('\n'.join(out))
