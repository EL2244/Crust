"""The messages and colors of the local rule (Section 7.1 of the paper)."""
LABELS = (-2, -1, 1, 2)
MESSAGES = range(-5, 6)


def psi(label, a, b):
    """The outgoing message."""
    if abs(label) == 2:
        return 5 * label // 2
    return (min((label == 1) + max(a, 0) + max(b, 0), 5)
            - min((label == -1) + max(-a, 0) + max(-b, 0), 5))


def is_plus(eta, label, a, b, c):
    """Whether the color C_label(a, b, c) is +1."""
    if abs(label) == 2:
        return label > 0
    sums = (a + psi(label, b, c), b + psi(label, a, c), c + psi(label, a, b))
    return sum(2 * s > eta for s in sums) >= 2
