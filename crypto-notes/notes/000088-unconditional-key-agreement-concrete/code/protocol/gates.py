"""Circuit components of Section 9.

A wire is an integer: 0 and 1 are the constants, and nodes are numbered from 2.
A vector or a number is a list of wires, least significant bit first.
A gate of type f on the wires x, y has as its value bit 2x + y of f.
"""
from itertools import combinations
from math import isqrt

from parameters import karatsuba

XOR, AND, OR, NOR, AND_NOT, EQUAL = 6, 8, 14, 1, 4, 9


def constant(value, length):
    return [value >> i & 1 for i in range(length)]


def sampler_columns(bucket, stage, theta):
    """The field elements bucket^h X^i by which the bits of the sampler seed are multiplied."""
    columns = []
    power = bucket
    for _ in range(theta - 1):
        column, power = power, 0
        for i in range(stage.w):
            columns.append(column)
            if bucket >> i & 1:
                power ^= column
            column <<= 1
            if column >> stage.w:
                column ^= stage.sampler_modulus
    return columns


def monomials(variables, degree):
    """The sets of at most 'degree' of the given variables, as integers."""
    return [sum(1 << i for i in subset)
            for size in range(degree + 1) for subset in combinations(variables, size)]


class Circuit:
    """Numbers the nodes and passes each of them to the function emit."""

    def __init__(self, emit):
        self.emit = emit
        self.last = 1

    def node(self, *description):
        self.emit(description)
        self.last += 1
        return self.last


class Builder:
    """Adds nodes of one party to a circuit."""

    def __init__(self, circuit, owner):
        self.circuit = circuit
        self.owner = owner

    def coins(self, count):
        return [self.circuit.node("c", self.owner) for _ in range(count)]

    def gate(self, kind, x, y):
        return self.circuit.node("g", self.owner, kind, x, y)

    # Vectors. Of two vectors of different lengths, the longer is truncated.

    def add(self, u, v):
        return [self.gate(XOR, x, y) for x, y in zip(u, v)]

    def scale(self, bit, v):
        return [self.gate(AND, bit, x) for x in v]

    def add_if(self, u, bit, v):
        return [self.gate(XOR, x, self.gate(AND, bit, y)) for x, y in zip(u, v)]

    def equal(self, u, v, result=1):
        for x, y in zip(u, v):
            result = self.gate(AND, result, self.gate(EQUAL, x, y))
        return result

    def add_inner_product(self, bit, u, v):
        for x, y in zip(u, v):
            bit = self.gate(XOR, bit, self.gate(AND, x, y))
        return bit

    def swap_if(self, bit, u, v):
        return self.swap_given_sum(bit, u, self.add(u, v))

    def swap_given_sum(self, bit, u, total):
        first = self.add_if(u, bit, total)
        return first, self.add(first, total)

    def decode(self, address):
        """The indicator vector of an address."""
        if not address:
            return [1]
        if len(address) == 1:
            return [self.gate(XOR, address[0], 1), address[0]]
        half = (len(address) + 1) // 2
        low = self.decode(address[:half])
        high = self.decode(address[half:])
        return [self.gate(AND, x, y) for y in high for x in low]

    def select(self, indicator, vectors):
        result = self.scale(indicator[0], vectors[0])
        for bit, vector in zip(indicator[1:], vectors[1:]):
            result = self.add_if(result, bit, vector)
        return result

    def tabulate(self, coefficients, degree, count, prefix=0):
        """The values at 0, ..., count - 1 of a polynomial map.

        coefficients[prefix + S] is the coefficient vector of the monomial S."""
        if degree == 0:
            return [coefficients[prefix]] * count
        if count == 1:
            value = coefficients[prefix]
            for _ in range(degree):  # so that the number of gates is exactly as in the paper
                value = self.add(value, [0] * len(value))
            return [value]
        top = 2 ** ((count - 1).bit_length() - 1)
        lower = self.tabulate(coefficients, degree, top, prefix)
        derivative = self.tabulate(coefficients, degree - 1, count - top, prefix + top)
        return lower + [self.add(u, v) for u, v in zip(lower, derivative)]

    # Affine maps, given by the constant term and the columns.

    def all_values(self, columns):
        coefficients = {2 ** i // 2: column for i, column in enumerate(columns)}
        return self.tabulate(coefficients, 1, 2 ** (len(columns) - 1))

    def value_or_coins(self, columns, x, irregular):
        """The value at x, plus fresh coins if the wire 'irregular' is 1."""
        value = columns[0]
        fresh = self.coins(len(value))
        for bit, column in zip(x + [irregular], columns[1:] + [fresh]):
            value = self.add_if(value, bit, column)
        return value

    def draw_involutions(self, dimension, draw_bits):
        """The involutions whose product is the linear part of Bob's bijection."""
        involutions = []
        for h in range(2, dimension + 1):
            vector = [0] * (h - 1) + [1]
            for _ in range(draw_bits // h + 1):  # from the last candidate to the first
                candidate = self.coins(h)
                zero = self.gate(NOR, *candidate[:2])
                for bit in candidate[2:]:
                    zero = self.gate(AND_NOT, zero, bit)
                vector = self.add_if(candidate, zero, vector)
            vector[-1] = self.gate(XOR, vector[-1], 1)
            searching = vector[-1]
            first_one = []
            for bit in vector[:-1]:
                first_one.append(self.gate(AND, searching, bit))
                searching = self.gate(AND_NOT, searching, bit)
            involutions.append((self.coins(h - 1), None))
            involutions.append((first_one, vector))
        return involutions

    def apply_involutions(self, involutions, x):
        for form, vector in involutions:
            h = len(form)
            bit = self.add_inner_product(x[h], form, x)
            if vector is None:
                x = x[:h] + [bit] + x[h + 1:]
            else:
                x = self.add_if(x, bit, vector) + x[h + 1:]
        return x

    # The encoding.

    def code_bit(self, code, block, form_values, shift):
        """The code bit of a block at a position plus the constant 'shift'."""
        bits = iter(block)
        result = next(bits)
        for formula in code.formulas:
            children = []
            for leaves in formula:
                value = None
                for leaf in leaves:
                    negated = (code.forms[leaf] & shift).bit_count() % 2
                    term = self.gate(EQUAL if negated else XOR, form_values[leaf], next(bits))
                    if value is not None:
                        term = self.gate(XOR, self.gate(AND, value, term), next(bits))
                    value = term
                children.append(value)
            result = self.gate(XOR, result, self.gate(AND, *children))
        return result

    # The field F_2[X]/(X^m + X^middle + 1).

    def expand(self, u):
        """The kar(m) linear forms of Karatsuba's method; the last is the top coefficient."""
        if len(u) == 1:
            return u
        half = (len(u) + 1) // 2
        mixed = self.expand(self.add(u, u[half:]) + u[len(u) - half:half])
        if len(u) % 2:
            mixed = mixed[:-1]
        return mixed + self.expand(u[:half]) + self.expand(u[half:])

    def recombine(self, products, m):
        """The 2m - 1 coefficients of a product, from the products of the linear forms."""
        if m == 1:
            return list(products)
        half = (m + 1) // 2
        count = karatsuba(half)[0]
        start = count - m % 2
        low = products[start:start + count]
        mixed = self.recombine(products[:start] + low[start:], half)
        low = self.recombine(low, half)
        high = self.recombine(products[start + count:], m - half)
        mixed = self.add(self.add(mixed[:m - 1], low), high + [0])
        return (low[:half] + self.add(low[half:], mixed) + [mixed[half - 1]]
                + self.add(high, mixed[half:]) + high[m - half - 1:])

    def reduce(self, polynomial, m, middle):
        while len(polynomial) > m:
            top = polynomial.pop()
            for exponent in (middle, 0):
                polynomial[exponent - m] = self.gate(XOR, polynomial[exponent - m], top)
        return polynomial

    def sum_of_products(self, pairs, m, middle):
        """The sum of the products of pairs of expanded elements, and its expansion."""
        total = None
        for u, v in pairs:
            products = [self.gate(AND, x, y) for x, y in zip(u, v)]
            total = products if total is None else self.add(total, products)
        value = self.reduce(self.recombine(total, m), m, middle)
        return value, self.expand(value)

    def square(self, u, middle):
        spread = [y for x in u for y in (x, 0)]
        return self.reduce(spread[:-1], len(u), middle)

    # Masks.

    def masks(self, seed, buckets, stage, p):
        degree = p.theta.bit_length() - 1
        bits = seed[stage.mask_bits:stage.sampler_bits]
        bits += [0] * (-len(bits) % p.d0)
        tables = [self.all_values([[x] for x in [0] + bits[i:i + p.d0]])
                  for i in range(0, len(bits), p.d0)]
        columns, coefficients = {}, {}
        for monomial in monomials(range(p.W - stage.e), degree):
            columns[monomial] = sampler_columns(monomial, stage, p.theta)
            total = [0] * len(columns[monomial])
            for point in monomials([i for i in range(p.W) if monomial >> i & 1], degree):
                total = [x ^ y for x, y in zip(total, columns[point])]
            value = [0] * stage.mask_bits if monomial else seed[:stage.mask_bits]
            for number, table in enumerate(tables):
                part = total[number * p.d0:(number + 1) * p.d0]
                entries = [sum((x >> k & 1) << i for i, x in enumerate(part))
                           for k in range(stage.mask_bits)]
                value = self.add(value, [table[entry][0] for entry in entries])
            coefficients[monomial] = value
        return self.tabulate(coefficients, degree, buckets)

    # Compaction and hashing.

    def compact(self, words, depth, mu):
        """Each word is the success bit of a bucket followed by its symbol."""
        if depth == 0:
            result = []
            for start in range(0, len(words), mu):
                total = [0] * (len(words[0]) - 1)
                for word in words[start:start + mu]:
                    total = self.add(word[1:], total)
                result += total
            return result
        parity = 0
        pairs = []
        for u, v in zip(words[::2], words[1::2]):
            swap = self.gate(EQUAL, parity, u[0])
            parity = self.gate(EQUAL, swap, v[0])
            pairs.append(self.swap_if(swap, u, v))
        first = self.compact([u for u, _ in pairs], depth - 1, mu)
        second = self.compact([v for _, v in pairs], depth - 1, mu)
        return first + second

    def hash(self, seed, string, stage):
        """The next seed; 'seed' is the current seed without its sampler seed."""
        m, v = stage.m, stage.v
        point, multiplier, offset = seed[:m], seed[m:m + v], seed[m + v:]
        string = string + [0] * (-len(string) % m)
        coefficients = [self.expand(string[i:i + m]) for i in range(0, len(string), m)]
        stride = isqrt(stage.C) + 1
        one = Constants(None, None).expand(constant(1, m))
        condensed = []
        for k in range(stage.f):
            values, powers = [None, point], [one, self.expand(point)]
            for exponent in range(2, stride + 1):
                if exponent % 2:
                    value, forms = self.sum_of_products([(powers[-1], powers[1])], m, stage.m_middle)
                else:
                    value = self.square(values[exponent // 2], stage.m_middle)
                    forms = self.expand(value)
                values.append(value)
                powers.append(forms)
            factor = pow(2, (m - stage.eta) * k, stage.C)
            terms = [[] for _ in range(0, stage.C, stride)]
            for h, coefficient in enumerate(coefficients):
                quotient, remainder = divmod(h * factor % stage.C, stride)
                terms[quotient].append((coefficient, powers[remainder]))
            expanded = [0] * len(one)
            for pairs in reversed(terms):
                pairs.append((expanded, powers[stride]))
                value, expanded = self.sum_of_products(pairs, m, stage.m_middle)
            condensed += value
            for _ in range(stage.eta):
                point = self.square(point, stage.m_middle)
        expanded, multiplier = self.expand(condensed[:v]), self.expand(multiplier)
        products = []
        while len(products) < stage.output_bits:
            value, expanded = self.sum_of_products([(expanded, multiplier)], v, stage.v_middle)
            products += value
        result = self.add(condensed[v:v + stage.output_bits], products)
        return self.add(result, offset) + result[stage.offset_bits:]


class Constants(Builder):
    """Computes with the constants 0 and 1, and adds no nodes."""

    def gate(self, kind, x, y):
        return kind >> 2 * x + y & 1
