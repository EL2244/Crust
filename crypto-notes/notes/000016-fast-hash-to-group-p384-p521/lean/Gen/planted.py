#!/usr/bin/env python3
"""Plants faults in code/c, one at a time, regenerates this folder and builds the claims on the C programs.

Fails unless each fault is refused.  Prints the step that refused it.  Needs a passing build.  Usage: planted.py [I/N]
"""
import os, re, shutil, subprocess, sys, tempfile

SQUARE = "fastp384_fe_sqr_portable(uint64_t r[6], const uint64_t a[6]) {\n"
LOADS = "  hold(r);\n" + "".join(f"  u64 a{i} = a[{i}];\n" for i in range(6))
FAULTS = [  # file, text, replacement
    ("derive.c", "fe_cmov(r, t, s, good);\n  fe_cmov(w, wt, ws, good);\n  abscissa", "fe_cmov(r, s, t, good);\n  fe_cmov(w, wt, ws, good);\n  abscissa"),
    ("derive.c", "fe_from_bytes(h1, in + L);", "fe_from_bytes(h1, in);"),
    ("derive.c", "mask flip = mask_and(sq, odd_t);", "mask flip = mask_and(good, odd_t);"),
    ("derive.c", "fe_carry(d, w);\n  fe_cneg(d, d, good);", "fe_cneg(d, w, good);"),  # too large a magnitude
    ("derive.c", "fe_cmov(u, s1, t1, good);", "fe_cmov(u, s, t, good);"),  # differs where the unused element is 0
    ("curve.h", "fe_mul(t, xx, x);\n  fe_add(r, t, B);", "fe_mul(xx, xx, x);\n  fe_add(r, xx, B);"),  # a product in place
    ("curve.h", "fe_sub(minus, yy, t);", "fe_sub(minus, yy, u);"),
    ("curve.h", "fe_cmov(j, i, ZERO, z);", "fe_cmov(j, i, j, z);"),  # reads an element without a value
    ("curve.h", "nonzero(z1, p->Z);", "fe_carry(z1, p->Z);"),  # differs for the identity
    ("powers.inc", "CHAIN(step)(r, t, 94, x30);", "CHAIN(step)(r, t, 93, x30);"),
    ("powers.inc", "SQRN(r, a, 518);", "SQRN(r, a, 519);"),
    ("fourth_root.c", "fe_cmov(t, f->k, ZERO, sq);", "fe_carry(t, f->k);"),
    ("rfc9380.c", "fe_cmov(a, a, SSWU_C1, z);", "fe_carry(a, a);"),  # the exceptional case
    ("rfc9380.c", "mask_xor(odd_u, odd_y)", "mask_and(odd_u, odd_y)"),
    ("others.c", "mask other = mask_not(sq);\n  fe_cneg(y, root, flip);", "mask other = mask_not(flip);\n  fe_cneg(y, root, flip);"),
    ("constants.h", "SQRT2 = FE(0x0, 0x0, 0x0, 0x0, 0x20000000,", "SQRT2 = FE(0x0, 0x0, 0x0, 0x0, 0x10000000,"),
    ("field.h", "uint64_t c = top >> 57;", "uint64_t c = top >> 58;"),
    ("field.h", "fold[2] = top;", "fold[2] = 0;"),
    ("field.h", "return hide(0 - (ld(here(w), 0) & 1));", "return hide(0 - (ld(here(a->v), 0) & 1));"),  # parity of a loose value
    ("field.h", "r->v[i] = choose(c, ld(here(v->v), i), ld(here(u->v), i));", "if (c != 0) { r->v[i] = v->v[i]; } else { r->v[i] = u->v[i]; }"),
    ("field.h", "r->v[8] = (top & LOW57) + c;", "r->v[8] = (top & LOW57) + c; uint64_t dead = --r->v[0];"),
    ("curve.h", "fe_add(r, t, B);", "fe_add(r, t, B); fe_sqrn(xx, t, 0);"),  # a call whose result is not used
    ("curve.h", "fe_sqr(yy, y);", "mask n = fe_is_odd(y); fe_carry(yy, y); fe t; fe_sqrn(t, yy, n); fe_carry(yy, t);"),  # a secret count
    ("maps.inc", "DIRECT(derive_c, 2 * L)", "DIRECT(derive_c, 3 * L)"),
    ("maps.c", "put_words(out + W, p->Y);", "put_words(out + W, p->Z);"),
    ("field/portable.c", "u64 t140 = shrd(t129, t130, 32);", "u64 t140 = t129 >> 32;"),  # a rare carry of the product
    ("field/portable.c", "subb(&c5, (u64)c0, 0);", "subb(&c5, 0, 0);"),  # the carry of a sum
    ("field/portable.c", "r[5] = choose(t6, a5, t5);", "r[5] = a5;"),  # differs from p on
    ("field/portable.c", "  fastp521_fe_to_words_portable(w, a);", "  fastp521_fe_tighten_portable(w, a);"),  # p is not seen as 0
    ("field/portable.c", "r[0] = choose(t12, t0, t6);", "if (t12 != 0) { r[0] = t0; } else { r[0] = t6; }"),
    ("field/helpers.h", "~x & (x - 1)", "x - 1"),
    ("field/portable.c", "  r[0] = ld(a, 0) + ld(b, 0);", "  r[0] = ld(a, 1);\n  r[0] = ld(a, 0) + ld(b, 0);"),  # wrong in place only
    ("field/portable.c", SQUARE, SQUARE.replace("r[6]", "r[7]") + "  r[6] = 0;\n"),  # writes beyond the result
    ("field/portable.c", "portable(uint64_t w[6], const uint8_t b[48]) {", "portable(uint64_t w[7], const uint8_t b[48]) {\n  w[6] = 0;"),
    ("field/portable.c", "(uint8_t b[66], const uint64_t w[9], uint64_t mask) {", "(uint8_t b[67], const uint64_t w[9], uint64_t mask) {\n  b[66] = (u8)mask;"),
    ("field/portable.c", SQUARE + LOADS, SQUARE + LOADS.replace("a[", "r[")),  # squares what the result held
    ("field/portable.c", SQUARE + LOADS, SQUARE.replace("a[6]", "a[0]") + LOADS.replace("a[", "r[")),  # the same, with six words in all
    ("symbol.c", "{9, 521, 9, 20, 1,", "{9, 521, 9, 19, 1,"),  # too few steps, which no test input needs
    ("symbol.c", "129 * F->bits + 19 <=", "129 * F->bits - 2000 <="),  # a limb goes too early
    ("symbol.c", "turn(before, after, c.v)", "turn(after, before, c.v)"),
    ("symbol.c", "borrow = hide(borrow);", "if (borrow) borrow = -1;"),  # a branch on a secret
]
VALUES = " ".join("Proof.Program." + m for m in "Chains FourthRootAffine SixthRoot Rfc9380Chord Rfc9380Forward TwoSymbols Swift".split())  # quick, so first
note = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
part, parts = map(int, (sys.argv[1:] or ["0/1"])[0].split("/"))


def refusal(copy):
    for step, command in (("reading", "sh Gen/regen.sh"), ("proofs", f"lake build {VALUES}"),
                          ("proofs", "lake build Proof.Claims.Code Proof.Claims.SymbolText")):
        run = subprocess.run(command, shell=True, cwd=f"{copy}/lean", capture_output=True, text=True)
        if run.returncode:
            lines = [l for l in (run.stdout + run.stderr).splitlines() if re.search("rror|exception", l)
                     and not re.search("exited with code|build failed", l)]  # a process that ran out of memory refuses nothing
            assert lines, "Lean was killed"
            return f"{step}: {lines[0][:110]}"


with tempfile.TemporaryDirectory(dir=os.path.dirname(note), prefix=".planted") as top:
    for other in os.listdir(os.path.dirname(note)):
        os.symlink(f"{os.path.dirname(note)}/{other}", f"{top}/{other}")
    copy = f"{top}/copy"
    for folder in ("code/c", "results", "lean"):
        shutil.copytree(f"{note}/{folder}", f"{copy}/{folder}", ignore=shutil.ignore_patterns("packages" if folder == "lean" else "build"))
    os.symlink(f"{note}/lean/.lake/packages", f"{copy}/lean/.lake/packages")
    assert refusal(copy) is None, "the unchanged text is refused"
    missed = 0
    for file, old, new in FAULTS[part::parts]:
        path = f"{copy}/code/c/{file}"
        text = open(path).read()
        assert old in text, old
        open(path, "w").write(text.replace(old, new, 1))
        why = refusal(copy)
        open(path, "w").write(text)
        missed += why is None
        print(f"{file}: {new.splitlines()[0]} -- {why or 'NOT REFUSED'}", flush=True)
    print(f"COUNT {len(FAULTS[part::parts])} faults, {missed} not refused")
    sys.exit(missed != 0)
