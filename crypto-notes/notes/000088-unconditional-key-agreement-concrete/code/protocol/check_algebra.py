"""Verifies the base codes and the irreducibility of the field polynomials."""
from check_ranges import require
from parameters import BaseCode, Parameters, large_parameters, load


def outside_subtrees(formula):
    """For each vertex other than the root, the leaves outside its subtree."""
    left, right = formula
    for leaves, others in ((left, right), (right, left)):
        for i in range(len(leaves)):
            yield others + leaves[:i] + leaves[i + 1:]  # leaf i
            if i > 0:
                yield others + leaves[i + 1:]  # the inner vertex above the leaves 0..i


def rank_of_monomials(code):
    """If all forms are coordinates, each polynomial is a monomial or zero."""
    return len({sum(1 << leaf for leaf in leaves) for formula in code.formulas
                for leaves in outside_subtrees(formula) if len(set(leaves)) == len(leaves)})


def rank_by_elimination(code):
    """A multilinear polynomial is an integer with one bit for each monomial."""
    r = code.r
    without = [int(("0" * 2 ** i + "1" * 2 ** i) * 2 ** (r - i - 1), 2) for i in range(r)]

    def times(polynomial, form):
        """The part of highest possible degree of a product with a linear form."""
        result = 0
        for i in range(r):
            if form >> i & 1:
                result ^= (polynomial & without[i]) << 2 ** i
        return result

    basis = {}
    for formula in code.formulas:
        for leaves in outside_subtrees(formula):
            polynomial = 1
            for leaf in leaves:
                polynomial = times(polynomial, code.forms[leaf])
            while polynomial.bit_length() in basis:
                polynomial ^= basis[polynomial.bit_length()]
            if polynomial:
                basis[polynomial.bit_length()] = polynomial
    return len(basis)


def check_block_code(r):
    code = BaseCode(r)
    require(len(code.formulas) >= 2, "number of formulas")
    for left, right in code.formulas:
        require(left and right and len(left + right) <= r - 2, "number of leaves")
        require(all(0 <= leaf < len(code.forms) for leaf in left + right), "linear forms")
    if r == 8 and "upsilon" in load("blocks.json")["8"]:
        result = "see ../collisions"
    else:
        rank = rank_by_elimination(code) if code.sums else rank_of_monomials(code)
        require(rank == 2 * code.and_gates, "independence for r = %d" % r)
        result = "independent"
    print("r = %2d: %2d sums, %4d formulas, %5d inner vertices, b = %5d: %s" % (
        r, len(code.sums), len(code.formulas), code.and_gates, code.b, result))


def remainder(x, y):
    while x.bit_length() >= y.bit_length():
        x ^= y << (x.bit_length() - y.bit_length())
    return x


def irreducible(modulus):
    """Rabin's test over F_2; a polynomial is an integer with one bit for each power."""
    degree = modulus.bit_length() - 1
    lower_terms = [i for i in range(degree) if modulus >> i & 1]
    power = 2  # X^(2^i)
    for i in range(1, degree + 1):
        power = int(format(power, "b"), 4)
        while power >> degree:
            high = power >> degree
            power ^= high << degree
            for exponent in lower_terms:
                power ^= high << exponent
        if i < degree and degree % i == 0:
            x, y = modulus, power ^ 2
            while y:
                x, y = y, remainder(x, y)
            if x != 1:
                return False
    return power == 2


def main():
    sets = [Parameters(data) for data in load("ranges.json")]
    for r in sorted({p.r for p in sets + [large_parameters(256)]}):
        check_block_code(r)
    moduli = set()
    for p in sets:
        for s in p.stages:
            require(0 < s.m_middle < s.m and 0 < s.v_middle < s.v, "trinomials")
            moduli.add(s.sampler_modulus)
            moduli.add(2 ** s.m + 2 ** s.m_middle + 1)
            moduli.add(2 ** s.v + 2 ** s.v_middle + 1)
    require(all(irreducible(modulus) for modulus in moduli), "irreducible polynomials")
    print("%d field polynomials: irreducible" % len(moduli))


if __name__ == "__main__":
    main()
