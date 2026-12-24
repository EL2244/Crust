"""An imaginary slice bounds the balance of Tr(x^7) on the field with 2^12 elements.

A multilinear monomial is stored as the bit mask of its variables, and a
polynomial over F_2 as the list of its monomials.
"""
from fractions import Fraction

N = 12
SIZE = 1 << N
MODULUS = 0x1053  # t^12 + t^6 + t^4 + t + 1


def multiply(a, b):
    product = 0
    for i in range(N):
        if b >> i & 1:
            product ^= a
        a <<= 1
        if a & SIZE:
            a ^= MODULUS
    return product


def trace_of_seventh_power(x):
    """The sum of the products of every three neighboring conjugates of x."""
    y = [x]
    while len(y) < N:
        y.append(multiply(y[-1], y[-1]))
    total = 0
    for j in range(N):
        total ^= multiply(y[j - 2], multiply(y[j - 1], y[j]))
    assert total in (0, 1)
    return total


def leading_form(truth_table):
    coefficients = list(truth_table)
    for i in range(N):
        for x in range(SIZE):
            if x >> i & 1:
                coefficients[x] ^= coefficients[x ^ (1 << i)]
    degrees = {m: bin(m).count("1") for m in range(SIZE) if coefficients[m]}
    top = max(degrees.values())
    return [m for m in degrees if degrees[m] == top]


def rho(form):
    """The rank of multiplication by the form, with squares set to zero, over 2^N."""
    basis = {}
    for monomial in range(SIZE):
        row = sum(1 << (term | monomial) for term in form if not term & monomial)
        while row and row.bit_length() in basis:
            row ^= basis[row.bit_length()]
        if row:
            basis[row.bit_length()] = row
    return Fraction(len(basis), SIZE)


table = [trace_of_seventh_power(x) for x in range(SIZE)]
circle = [sum(1 << (j + i) % N for i in range(3)) for j in range(N)]
zeros = 1 << 3 | 1 << 7 | 1 << 11

on_slice = rho([term for term in circle if not term & zeros])
in_conjugates = rho(circle)
in_bits = rho(leading_form(table))
rarer_value = Fraction(min(table.count(0), table.count(1)), SIZE)

print(f"rho on the slice                 {float(on_slice):.4f}")
print(f"rho in the conjugates            {float(in_conjugates):.4f}")
print(f"rho in the input bits            {float(in_bits):.4f}")
print(f"probability of the rarer value   {float(rarer_value):.4f}")

assert 1 - 2 * on_slice == Fraction(3, 4) ** 3
assert on_slice <= in_conjugates == in_bits <= rarer_value
