"""The simulation of a word RAM by replays that share two registers.

The class Simulator follows Figure 3 of the paper. The machine's maps and the
field's products are kept in tables, for speed, where the paper computes them in
small space.

Words and field elements are integers, and adding field elements is XOR. Steps
and blocks count from 1, as in the paper, but coordinates count from 0.
"""
from dataclasses import dataclass


@dataclass
class Machine:
    """A w-bit machine (Definition 3.1), with its five maps given as tables."""
    w: int
    start: int
    init: list
    raddr: list
    waddr: list
    wdata: list
    next: list  # next[state][word read]


class Field:
    """The field with 2^bits elements."""

    def __init__(self, bits):
        self.size = size = 1 << bits

        def remainder(x, y):
            while x.bit_length() >= y.bit_length():
                x ^= y << (x.bit_length() - y.bit_length())
            return x

        modulus = next(f for f in range(size, 2 * size)
                       if all(remainder(f, g) for g in range(2, size)))

        def product(x, y):
            result = 0
            for i in range(bits):
                if y >> i & 1:
                    result ^= x << i
            return remainder(result, modulus)

        self.mul = [[product(x, y) for y in range(size)] for x in range(size)]

    def inverse(self, x):
        return self.mul[x].index(1)


class Simulator:
    """An epoch has the given number of blocks, of a steps each.

    The paper takes both numbers to be t^(1/3), rounded up. The registers U and V
    may hold any field elements; state(i) returns s_i and leaves them unchanged.
    """

    def __init__(self, machine, a, blocks):
        self.machine, self.w = machine, machine.w
        self.a, self.blocks, self.b = a, blocks, a * blocks
        self.words = range(1 << self.w)
        degree = (a + 1) * self.b * self.w
        self.field = Field((degree + 1).bit_length())  # at least degree + 2 elements
        self.U = [0] * (self.b * self.w)
        self.V = [0] * (self.b * self.w)

    # The four procedures (Section 5).

    def state(self, i):
        """Replay the epoch of step i, and return the state after that step."""
        if i == 0:
            return self.machine.start
        e, k = divmod(i - 1, self.b)
        place = slice(k * self.w, (k + 1) * self.w)
        z = self.V[place]
        self.add(e, self.blocks, self.U, self.V)
        z = [before ^ after for before, after in zip(z, self.V[place])]
        self.add(e, self.blocks, self.U, self.V)  # restores V
        return sum(bit << l for l, bit in enumerate(z))

    def add(self, e, j, A, B):
        """Add the history of the first j blocks of epoch e to B, and restore A."""
        if j == 0:
            return
        for c in range(1, self.field.size):
            self.scale(A, c)
            self.add(e, j - 1, B, A)
            for p in range(len(B)):
                y = self.eval(e, j, p, A)
                B[p] ^= y
            self.add(e, j - 1, B, A)
            self.scale(A, self.field.inverse(c))

    def eval(self, e, j, p, A):
        """Return coordinate p of P_{e,j}(A), by equation (4.3)."""
        m = (j - 1) * self.a
        k, l = divmod(p, self.w)
        if k < m:
            return A[p]
        if k >= m + self.a:
            return 0
        total = 0
        for g in range(1 << (self.a + 1) * self.w):
            if self.guessed_state(g, k - m + 1) >> l & 1:
                total ^= self.weight(e, m, A, g)
        return total

    def cell(self, e, address):
        """Return the content of a cell at the start of epoch e."""
        for i in range(e * self.b, 0, -1):
            s = self.state(i)
            if self.machine.waddr[s] == address:
                return self.machine.wdata[s]
        return self.machine.init[address]

    def scale(self, A, c):
        for p in range(len(A)):
            A[p] = self.field.mul[c][A[p]]

    # The polynomials (Section 4), evaluated on a register X, for the block that
    # follows the first m steps of epoch e. A guess g is an integer of a + 1 words.

    def entry(self, g, i):
        """Entry i of the guess (q_0, v_1, ..., v_a)."""
        return (g >> i * self.w) % (1 << self.w)

    def guessed_state(self, g, i):
        """The state q_i of a guess."""
        q = self.entry(g, 0)
        for r in range(1, i + 1):
            q = self.machine.next[q][self.entry(g, r)]
        return q

    def weight(self, e, m, X, g):
        """The weight W_g of Definition 4.2."""
        value = 1
        for i in range(self.a + 1):
            value = self.field.mul[value][self.test(e, m, X, g, i)]
            if value == 0:
                break
        return value

    def test(self, e, m, X, g, i):
        """The factor C_i of Definition 4.2."""
        v = self.entry(g, i)
        if i == 0:
            return self.eq(X, m, v) if m else int(v == self.state(e * self.b))
        address = self.machine.raddr[self.guessed_state(g, i - 1)]
        for r in range(i - 1, 0, -1):
            q = self.guessed_state(g, r)
            if self.machine.waddr[q] == address:
                return int(v == self.machine.wdata[q])
        return self.memory(e, m, X, address, v)

    def memory(self, e, m, X, address, v):
        """M_m(address, v), by equation (4.2)."""
        value = int(self.cell(e, address) == v)
        for k in range(1, m + 1):
            hit = miss = 0
            for s in self.words:
                if self.machine.waddr[s] != address:
                    miss ^= self.eq(X, k, s)
                elif self.machine.wdata[s] == v:
                    hit ^= self.eq(X, k, s)
            value = hit ^ self.field.mul[miss][value]
        return value

    def eq(self, X, k, s):
        """eq(X_k, s), by equation (4.1)."""
        value = 1
        for l in range(self.w):
            value = self.field.mul[value][X[(k - 1) * self.w + l] ^ (s >> l & 1) ^ 1]
        return value
