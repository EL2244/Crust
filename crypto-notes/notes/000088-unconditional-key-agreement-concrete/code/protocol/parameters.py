"""Parameters of the protocol and the exact number of its nodes (Section 9)."""
import json
from fractions import Fraction
from functools import lru_cache
from math import ceil, comb, isqrt
from pathlib import Path


@lru_cache(None)
def load(name):
    return json.loads((Path(__file__).parent / "data" / name).read_text())


class BaseCode:
    """The linear forms and the formulas that encode a block."""

    def __init__(self, r):
        data = load("blocks.json")[str(r)]
        self.r = r
        self.sums = data["sums"]
        self.formulas = data["formulas"]
        self.forms = [1 << i for i in range(r)]
        for i, j in self.sums:
            self.forms.append(self.forms[i] ^ self.forms[j])
        self.and_gates = sum(len(left) + len(right) - 1 for left, right in self.formulas)
        self.b = 2 * self.and_gates + 1
        self.gates = 3 * self.and_gates + len(self.formulas)


FOUR_LABELS = ["00", "01", "10", "11"]


class Stage:
    def __init__(self, p, word, index, data):
        self.data = data
        self.word = word    # the class
        self.index = index  # i_j, the number of earlier stages of the class
        self.label = p.labels[word][index]
        self.earlier_classes = p.classes[:p.classes.index(word)]
        self.e = len(word)
        self.buckets_per_group = 2 ** (p.e_max - self.e)
        self.mask_bits = 2 * (p.r + p.c0 + self.e) + len(self.label)
        self.sampler_modulus = sum(1 << i for i in data["sampler_field"])
        self.w = max(data["sampler_field"])
        self.sampler_bits = self.mask_bits + (p.theta - 1) * self.w
        self.mu = data["mu"]
        self.f = data["f"]
        self.m, self.m_middle = data["m"]
        self.v, self.v_middle = data["v"]
        self.eta = data["eta"]
        self.C = 3 ** data["log3_C"]
        self.chi = data.get("chi")  # chi and nu are used only in the analysis
        self.nu = data.get("nu")
        self.offset_bits = None  # set by Parameters
        self.output_bits = None


class Parameters:
    """All parameters except the number of groups."""

    def __init__(self, data):
        self.r = data["r"]
        self.lam = data["lambda"]
        self.g = data["g"]
        self.c0 = data["c0"]
        self.classes = data["classes"]
        self.labels = dict(zip(self.classes, data.get("labels", [FOUR_LABELS] * len(self.classes))))
        self.parents = [y[:-1] for y in self.classes  # the y for which y0 and y1 are classes
                        if y[-1] == "0" and y[:-1] + "1" in self.classes]
        self.theta = data["theta"]
        self.W = data["W"]
        self.k1 = data["k1"]
        self.d0 = data["d0"]
        self.kappa = data["kappa"]
        self.key_bits = data["key_bits"]
        self.code = BaseCode(self.r)
        self.e_max = len(self.classes[0])
        self.a = self.c0 + self.r - self.g
        self.row_bits = self.lam * self.code.b
        self.unit_blocks = self.lam * 2 ** self.g
        self.group_bits = self.row_bits * 2 ** (self.g + self.e_max + self.a)
        names = [(word, i) for word in self.classes for i in range(len(self.labels[word]))]
        self.stages = [Stage(self, *name, stage)
                       for name, stage in zip(names, data["stages"], strict=True)]
        seed_bits = offset_bits = self.key_bits
        for stage in reversed(self.stages):
            stage.output_bits = seed_bits
            stage.offset_bits = offset_bits
            seed_bits = stage.sampler_bits + stage.m + stage.v + offset_bits
            offset_bits = stage.sampler_bits
        self.first_seed_bits = seed_bits


def first_difference(word, other):
    return next(i + 1 for i, (x, y) in enumerate(zip(word, other)) if x != y)


def ball(dimension, weight):
    return sum(comb(dimension, i) for i in range(weight + 1))


def decoder_gates(bits):
    if bits < 2:
        return bits
    return 2 ** bits + decoder_gates((bits + 1) // 2) + decoder_gates(bits // 2)


@lru_cache(None)
def karatsuba(m):
    """kar(m) and rec(m): the number of products, and of gates that recombine them."""
    if m == 1:
        return 1, 0
    low, high = karatsuba((m + 1) // 2), karatsuba(m // 2)
    return 2 * low[0] + high[0] - m % 2, 2 * low[1] + high[1] + 3 * m - 4


def multiplication_gates(m):
    products, recombination = karatsuba(m)
    return 2 * products + recombination + m - 2


def secret_nodes(p):
    """Nodes of Alice and of Bob for the secrets of one bucket."""
    a, r = p.a, p.r
    alice = 2 ** (a + 1) * r + (r + 4) * ball(a, 2) + (4 * r + 2) * (a + 1) + 5 * r
    bob = 2 ** a * r + a + (a + 1) * p.g
    bob += sum((4 * h - 1) * ((p.W + p.k1) // h) + 6 * h * h + 3 * h - 3 for h in range(2, a + 1))
    return alice, bob


def saved_gates(p):
    """Gates that Alice and Bob save in one group at the switches between two classes."""
    pairs = sum(2 ** (p.e_max - len(y) - 1) for y in p.parents)
    return [pairs * p.r * (2 ** p.a - ball(p.a, degree)) for degree in (2, 1)]


def routing_nodes(p, e):
    """Nodes of either party for the switches that are counted for a bucket."""
    return 2 ** (p.a - 1) * e * (4 * p.unit_blocks + 4 * p.r + 2 * e - 1)


def bucket_nodes(p, stage):
    """Nodes of Alice and of Bob for one bucket in one stage."""
    a, r, g, e, blocks = p.a, p.r, p.g, stage.e, p.unit_blocks
    selection = decoder_gates(a - 1) + (2 ** (a + 1) + 1) * (blocks + e)
    selection += g + decoder_gates(g) + 2 ** g + 2 * blocks - p.lam
    messages = stage.mask_bits - p.c0 + 5 * e + 2
    hulls = (0, 4 * a + 2, 14 * a + 4, 24 * a + 8)[stage.index]
    revealed = sum(len(p.labels[y]) * (2 * (a + len(y) - first_difference(y, stage.word)) + 1)
                   for y in stage.earlier_classes)
    common = selection + messages + hulls + revealed
    return (common + r + (2 * a + 3) * len(stage.label),
            common + 3 * a * a + 4 * a - 2 + (2 * a + 3) * g)


def stage_nodes(p, stage, groups, ceiling):
    """Nodes of either party for the masks, the compaction and the hash of a stage."""
    buckets = Fraction(groups * stage.buckets_per_group)
    degree = p.theta.bit_length() - 1
    tables = ceil(Fraction((p.theta - 1) * stage.w, p.d0))
    masks = tables * (2 ** p.d0 + stage.mask_bits * ball(p.W - stage.e, degree))
    masks += degree * stage.mask_bits * groups * stage.buckets_per_group

    lists = 2 ** p.kappa
    length = ceiling(buckets / lists)
    windows = ceiling(buckets / (stage.mu * lists))
    compaction = lists * length * (p.kappa * (2 * p.lam + 3) + p.lam)

    m, v = stage.m, stage.v
    coefficients = ceiling(Fraction(windows * p.lam * lists) / m)
    stride = isqrt(stage.C) + 1
    forms = (coefficients + stage.f) * (karatsuba(m)[0] - m) + 2 * (karatsuba(v)[0] - v)
    evaluation = 2 * coefficients * karatsuba(m)[0] + stage.eta * (2 * m - 2)
    evaluation += (stride - 1 + ceil(Fraction(stage.C, stride))) * multiplication_gates(m)
    evaluation -= stride // 2 * sum(karatsuba(m))
    output = ceil(Fraction(stage.output_bits, v)) * multiplication_gates(v)
    output += stage.output_bits + stage.offset_bits
    return masks + compaction + forms + stage.f * evaluation + output


def nodes(p, groups, ceiling=ceil):
    """The numbers of nodes of Alice and of Bob."""
    per_group = 2 ** (p.a + p.e_max) * (p.unit_blocks * p.code.gates + len(p.code.sums))
    per_group += sum(2 ** (p.e_max - len(y)) * routing_nodes(p, len(y)) for y in p.classes)
    common = groups * per_group + sum(stage_nodes(p, s, groups, ceiling) for s in p.stages)
    alice, bob = (2 ** p.e_max * secret_nodes(p)[party] - saved_gates(p)[party]
                  + sum(s.buckets_per_group * bucket_nodes(p, s)[party] for s in p.stages)
                  for party in (0, 1))
    return groups * (p.group_bits + alice) + p.first_seed_bits + common, groups * bob + common


def size(p, groups):
    return sum(nodes(p, groups))


def size_bound(p, groups):
    """An affine function of the number of groups that is at least the size."""
    return sum(nodes(p, groups, lambda x: x + 1))


def transcript_bits(p, groups):
    messages = sum(s.buckets_per_group * (s.mask_bits - p.c0) for s in p.stages)
    return groups * (p.group_bits + messages) + p.first_seed_bits


def message_bound(p):
    return 1 + sum(2 + 2 * ((s.e + 1) // 2) for s in p.stages)


def large_parameters(log_n):
    """The parameters for 2^log_n <= n < 2^(log_n + 1), where log_n >= 256."""
    degree = 2
    while degree < 16 * log_n:
        degree *= 3
    log3_C = 0
    while 3 ** log3_C < 2 ** log_n:
        log3_C += 1
    field = [degree, degree // 2]
    stage = {"sampler_field": field + [0], "mu": 1, "f": 7, "m": field, "v": field,
             "eta": log_n + 70, "log3_C": log3_C, "chi": 160, "nu": 2 ** 50 * log_n}
    return Parameters({"r": 32, "lambda": 128, "g": 0, "c0": log_n // 3 - 32,
                       "classes": [format(i, "04b") for i in range(16)], "theta": 2,
                       "W": log_n, "k1": 60, "d0": 1, "kappa": 0, "key_bits": 128,
                       "stages": [stage] * 64})


def interval(data):
    """The ends of a range of sizes."""
    return tuple(2 ** x for x in data["lg_range"])


def member(n):
    """The parameters and the number of groups of the protocol of size at most n."""
    if n < 2 ** 43:
        raise ValueError("n must be at least 2^43")
    if n >= 2 ** 256:
        p = large_parameters(n.bit_length() - 1)
    else:
        p = Parameters(next(data for data in load("ranges.json") if n < interval(data)[1]))
    low, high = 1, n
    while low < high:  # the size increases with the number of groups
        middle = (low + high + 1) // 2
        if size(p, middle) <= n:
            low = middle
        else:
            high = middle - 1
    return p, low
