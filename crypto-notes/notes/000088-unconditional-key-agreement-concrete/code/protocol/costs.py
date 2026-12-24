"""What the parties and the two attacks spend at size 2^43. Not part of the proof."""
from math import ceil, log2

from parameters import bucket_nodes, decoder_gates, member, nodes, stage_nodes, transcript_bits


def main():
    n = 2 ** 43
    p, groups = member(n)
    q = groups * p.group_bits
    alice, bob = nodes(p, groups)
    print("public string %.0f GB, other messages %.0f MB" % (
        q / 8e9, (transcript_bits(p, groups) - q) / 8e6))

    size = (alice + bob) / q
    passes = 2 * p.code.gates / p.code.b
    dealing = 4 * sum(len(y) / 2 ** len(y) for y in p.classes) / p.code.b
    searching = 4 * sum(1 / 2 ** s.e for s in p.stages) / p.code.b
    print("size %.3f q: coins 1, two passes %.3f, dealing and searching %.3f, the rest %.3f" % (
        size, passes, dealing + searching, size - 1 - passes - dealing - searching))

    # A circuit spends at most as much on each stage as Bob does on the whole protocol.
    gates = len(p.stages) * bob
    print("attack by a circuit: at most %.2f q = %.3f n gates" % (gates / q, gates / n))

    # A machine does Bob's work in each stage, except that it does not search stored
    # symbols: it fetches the sampled rows and computes their symbols.
    rows = operations = 0
    for s in p.stages:
        buckets = groups * s.buckets_per_group
        search = decoder_gates(p.a - 1) + (2 ** (p.a + 1) + 1) * (p.unit_blocks + s.e)
        rows += buckets / 2 ** (s.e + len(s.label))
        operations += stage_nodes(p, s, groups, ceil) + buckets * (bucket_nodes(p, s)[1] - search)
    operations += rows * (p.lam * p.code.gates + len(p.code.sums))
    print("attack with random access: reads %.0f MB of rows (%.3f%% of the string) on average," % (
        rows * p.row_bits / 8e6, 100 * rows * p.row_bits / q))
    print("  and makes about 2^%.1f bit operations" % log2(operations))


if __name__ == "__main__":
    main()
