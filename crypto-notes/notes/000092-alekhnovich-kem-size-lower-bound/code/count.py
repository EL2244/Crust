"""The constants of the size bound, and the count at 128 bits of security."""
from math import ceil, exp, log2, sqrt


def flip(theta):
    """Probability that a shared bit is wrong when two error vectors meet theta times on average."""
    return (1 - exp(-2 * theta)) / 2


def divergence(q, p):
    return q * log2(q / p) + (1 - q) * log2((1 - q) / (1 - p))


def capacity(p):
    return divergence(p, 0.5)


def shared_bits(theta, phi):
    """Least number of shared bits per key bit that sphere packing allows at failure probability 2^(-phi lambda).

    A decoding radius q needs 1 / capacity(q) bits, which rises with q, and phi / divergence(q, p) bits, which falls.
    """
    p = flip(theta)
    low, high = p, 0.5
    while phi > 0 and high - low > 1e-12:
        q = (low + high) / 2
        if divergence(q, p) < phi * capacity(q):
            low = q
        else:
            high = q
    return 1 / capacity(low)


def size(theta, phi=0):
    """Bits of public key and ciphertext, divided by lambda^(5/2)."""
    return sqrt(shared_bits(theta, phi)) / theta


def best_overlap(phi=0):
    return min((i / 2000 for i in range(1, 6000)), key=lambda theta: size(theta, phi))


if __name__ == "__main__":
    for phi in (0, 0.5, 1):
        theta = best_overlap(phi)
        print(f"c({phi}) = {size(theta, phi):.4f} at theta = {theta:.3f}, with {flip(theta):.1%} of the bits wrong;"
              f" {size(theta, phi) * 128 ** 2.5 / 8000:.0f} kB at lambda = 128")
    theta = best_overlap()
    n = 128 ** 2 / theta
    print(f"lambda = 128: length {n:.0f}, syndromes of {n / 16000:.2f} kB, capacity {capacity(flip(theta)):.4f},"
          f" {ceil(sqrt(128 * shared_bits(theta, 0)))} syndromes from each party")
