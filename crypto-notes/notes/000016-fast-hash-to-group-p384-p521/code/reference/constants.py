"""Prints code/c/constants.h."""
import fourth_root
from baselines import sswu_z
from curves import P384, P521
from isogeny import swiftec_constants


def table(E):
    c, Z = fourth_root.constants(E), sswu_z(E)
    yield from [
        ("ZERO", 0, "0"), ("ONE", 1, "1"), ("THREE", 3, "3"), ("B", E.b, "b"),
        ("ETA", E.ETA, "SQRT((4 - b^2) / 3)"), ("X0", E.X0, "(b - ETA) / 2"), ("X1", E.X1, "X0 + ETA"),
        ("SSWU_C1", -Z, f"-Z, for Z = {Z}"), ("SSWU_C2", E.sqrt(-Z)[1], "SQRT(-Z)"),
        ("FR_B", c.B, "b / 12"), ("FR_BINV", c.BINV, "12 / b"), ("FR_K", c.K, "-432 / b^2"), ("SQRT2", c.SQRT2, "SQRT(2)"),
        ("FR_KP", c.KP, "w / FR_B, for w = (FR_B^2)^((p + 1) / 8)"), ("FR_KM", c.KM, "SQRT2 FR_KP"),
        ("FA_H0", c.H0, "1 - FA_H1 FA_H2"), ("FA_H1", c.H1, "(3 X0^2 - 3) / ETA^2"), ("FA_H2", c.H2, "3 X0 / ETA"),
        ("FA_ETA3", c.ETA3, "ETA^3"), ("FA_X0", c.X0, "X0 / ETA"),
        ("FA_X1", c.X1, "X1 / gamma^2, for gamma = 2 sign w and sign = -1 if FR_FLIP, else 1"), ("FA_ETA", c.ETA, "ETA / gamma^2"),
        ("FA_W2", c.W2, "sign omega^2, for omega = gamma / SQRT(ETA)"), ("FA_W3", c.W3, "omega^3"),
        ("FA_MP", c.MP, "SQRT(ETA)^3"), ("FA_MM", c.MM, "-SQRT2 ETA^3 / gamma^3"),
        ("FA_IP", c.IP, "w / omega"), ("FA_IM", c.IM, "-w / SQRT2")]
    if E is P384:
        yield "TWO384", 2**384, "2^384"
    else:
        s = swiftec_constants(E)
        yield from [("SW_A", s.a, "the isogenous curve y^2 = x^3 + a x + b: a"), ("SW_B", s.b, "b"), ("SW_A4", 4 * s.a, "4 a")]
        for name, f, text in [("X", s.X, "the point (X(u), Y(u)) of the conic: X"), ("Y", s.Y, "Y"),
                              ("K", s.K[:2], "the isogeny x + M / K + N / K^2: K, monic of degree 2"), ("M", s.M, "M"), ("N", s.N, "N")]:
            for i, a in enumerate(f):
                yield f"SW_{name}{i}", a, f"{text}, coefficient {i}" if i == 0 else f"coefficient {i}"


def header():
    out = ["/* Written by code/reference/constants.py. */"]
    for E, directive, width, count in [(P384, "#if", 64, 6), (P521, "#elif", 58, 9)]:
        out.append(f"{directive} CURVE == {E.name[2:]}")
        flip = "0x0" if fourth_root.constants(E).sign == 1 else "0xffffffffffffffff"
        out += ["/* the mask of: FR_B is not a square */", f"#define FR_FLIP {flip}",
                "/* -Z */", f"#define SSWU_MINUS_Z {-sswu_z(E)}"]
        for name, value, text in table(E):
            limbs = [f"{value % E.p >> width * i & (1 << width) - 1:#x}" for i in range(count)]
            out += [f"/* {text} */", f"static const fe {name} = FE({', '.join(limbs)});"]
    return "\n".join(out + ["#endif"])


if __name__ == "__main__":
    print(header())
