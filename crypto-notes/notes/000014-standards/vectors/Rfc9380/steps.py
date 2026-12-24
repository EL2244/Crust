#!/usr/bin/env python3
"""Usage: ./steps.py rfc9380.txt > steps.vec
It reads the numbered constants and steps of the procedures in Appendices D,
F, G and I from the text of the RFC, runs them as they are printed, and gives what they return."""
import ast, itertools, random, re, sys
rng = random.Random(9380)  # the Mersenne Twister
lines = [l.rstrip() for l in open(sys.argv[1])]

class Elem:
    """a + b * I in GF(p^m), where m is 1 or 2 and I^2 = beta."""
    def __init__(s, a, b=0): s.a, s.b = (a.a, a.b) if isinstance(a, Elem) else (a % p, b % p)
    def __add__(s, o): o = Elem(o); return Elem(s.a + o.a, s.b + o.b)
    def __neg__(s): return Elem(-s.a, -s.b)
    def __sub__(s, o): return s + -Elem(o)
    def __rsub__(s, o): return -s + o
    def __mul__(s, o): o = Elem(o); return Elem(s.a * o.a + beta * s.b * o.b, s.a * o.b + s.b * o.a)
    __radd__, __rmul__ = __add__, __mul__
    def __pow__(s, k): return Elem(1) if k == 0 else (s * s) ** (k // 2) * (s if k % 2 else 1)
    def __eq__(s, o): o = Elem(o); return (s.a, s.b) == (o.a, o.b)
    def __str__(s): return f"{s.a} {s.b}" if m == 2 else str(s.a)

inv0 = lambda x: Elem(x) ** (q - 2)
is_square = lambda x: Elem(x) ** ((q - 1) // 2) != -1
sgn0 = lambda x: (x.a or x.b) % 2
any_element = lambda: Elem(rng.randrange(p), rng.randrange(p) * (m - 1))
where = lambda ok: next(x for x in (any_element() for _ in itertools.count()) if ok(x))

def sqrt(x):
    """The root with sign 0 by the method of Tonelli and Shanks, and 0 if there is none."""
    x, e, odd = Elem(x), ((q - 1) & (1 - q)).bit_length() - 1, (q - 1) // ((q - 1) & (1 - q))
    if x == 0 or not is_square(x): return Elem(0)
    r, c = x ** ((odd + 1) // 2), nonsquare ** odd
    while (t := r * r * inv0(x)) != 1:
        r *= c ** 2 ** (e - 1 - next(i for i in range(e) if t ** 2 ** i == 1))
    return -r if sgn0(r) else r

# Integers stay integers in exact quotients and in powers of 2 with an exponent up to c1.
divide = lambda a, b: a // b if type(a) == type(b) == int and a % b == 0 else a * inv0(b)
power = lambda a, k: a ** k if type(a) == int and ((q - 1) & (1 - q)) >> k else Elem(a) ** k

class Operators(ast.NodeTransformer):
    def visit_BinOp(s, n):
        s.generic_visit(n)
        f = {ast.Div: "divide", ast.Pow: "power"}.get(type(n.op))
        return ast.Call(ast.Name(f, ast.Load()), [n.left, n.right], []) if f else n

def source(name):
    """The procedure whose heading is name(…) on a line of its own, up to its return step."""
    start = max(i for i, l in enumerate(lines) if re.fullmatch(rf"   {name}\(.*\)", l))
    out, depth = [f"def {lines[start].strip()}:"], [(0, 1)]
    for l in lines[start + 1:]:
        if l.startswith("   Notation: x = x0"): out.append("  x0, x1 = Elem(x.a), Elem(x.b)")
        if not (step := re.fullmatch(r"   (\d+\. +)(.*?)( +#.*)?", l)): continue
        text, column = step[2].split(" in F")[0], len(step[1])
        text = text.replace("^", "**").replace("XOR", "^").replace("AND NOT", "and not")
        text = re.sub(r"c1, the largest integer such that 2\*\*c1 divides q - 1.", "c1 = ((q - 1) & (1 - q)).bit_length() - 1", text)
        text = re.sub(r"c4, a non-square value", "c4 = nonsquare", text)
        text = re.sub(r"\(c1, c1 - 1, \.\.\., 2\)", "range(c1, 1, -1)", text)
        text = re.sub(r"\(1, 2, \.\.\., i - 2\)", "range(1, i - 1)", text)
        while column <= depth[-1][0]: depth.pop()  # a step that is not indented more than the loop ends it
        out.append("  " * depth[-1][1] + text)
        if text.startswith("for"): depth.append((column, depth[-1][1] + 1))
        if text.startswith("return"): return "\n".join(out)

def run(name, *args, **parameters):
    scope = dict(globals(), CMOV=lambda a, b, c: Elem(b if c else a), I=Elem(0, 1), **parameters)
    for f in "sqrt_ratio", "map_to_curve_elligator2_curve25519", "map_to_curve_elligator2_curve448", "frobenius", name:
        exec(compile(ast.fix_missing_locations(Operators().visit(ast.parse(source(f)))), f, "exec"), scope)
    r = scope[name](*args)
    return ["b" + str(int(x)) if type(x) == bool else Elem(x) for x in (r if type(r) == tuple else [r])]

def field(*parameters):
    global p, beta, m, q, nonsquare
    p, beta, m = parameters[0], parameters[-1], len(parameters)
    q = p ** m
    nonsquare = where(lambda x: not is_square(x))

elligator2 = "map_to_curve_elligator2"
for parameters in (19,), (29,), (41,), (97,), (65519,), (65521,), (65437,), (65537,), (7, 6), (11, 7), (13, 2), (31, 30):
    field(*parameters)
    Z = nonsquare
    line = lambda op, args, out: print(f"{op}-{m}", *parameters, Z, *args, "=>", *out)
    for u in [Elem(0), Elem(1), Elem(-1), Z] + [any_element() for _ in range(4)]:
        A, B, K, c, v = (where(lambda x: x != 0) for _ in range(5))
        J = where(lambda x: x != 0 and not is_square(x * x - 4))
        line("D.1", [u, v], run("monty_to_edw_generic", u, v))
        g = lambda x: x ** 3 + A * x + B
        if g(c) * (3 * c ** 2 + 4 * A) != 0:
            line("F.1", [A, B, c, u], run("map_to_curve_svdw", u, A=A, B=B, Z=c, g=g))
        line("F.2", [A, B, u], run("map_to_curve_simple_swu", u, A=A, B=B, Z=Z))
        line("F.2.1.1", [u, v], run("sqrt_ratio", u, v, Z=Z))
        line("F.3", [J, K, u], run(elligator2, u, J=J, K=K, Z=Z))
        line("I.4", [u], run("sqrt_ts_ct", u))
        if q % 4 == 3:
            line("F.2.1.2", [u, v], run("sqrt_ratio_3mod4", u, v, Z=Z))
            line("G.2.3", [J, u], run(elligator2 + "_curve448", u, J=J))
            line("G.2.5", [J, K, u], run(elligator2 + "_3mod4", u, J=J, K=K))
            line("I.1", [u], run("sqrt_3mod4", u))
        if q % 8 == 5:
            line("F.2.1.3", [u, v], run("sqrt_ratio_5mod8", u, v, Z=Z))
            line("G.2.1", [J, u], run(elligator2 + "_curve25519", u, J=J))
            line("G.2.6", [J, K, u], run(elligator2 + "_5mod8", u, J=J, K=K))
            line("I.2", [u], run("sqrt_5mod8", u))
        if q % 16 == 9:
            line("I.3", [u], run("sqrt_9mod16", u))
for op, name, prime, J in ("G.2.2", "_edwards25519", 2**255 - 19, 486662), ("G.2.4", "_edwards448", 2**448 - 2**224 - 1, 156326):
    field(prime)
    for u in Elem(0), Elem(1), any_element(), any_element():
        print(op, u, "=>", *run(elligator2 + name, u, J=Elem(J)))
field(0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab, -1)
R = [any_element() for _ in range(4)]
print("G.3", *R, "=>", *run("frobenius", R[0]), *run("psi", *R), *run("psi2", *R))
