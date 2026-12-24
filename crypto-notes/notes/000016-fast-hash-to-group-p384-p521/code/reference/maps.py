"""The functions of code/c by name: the length of the input, and the function from input bytes to output bytes.

A point is written as x and y, the identity as zeros."""
import baselines
import derive
import fourth_root
from curves import P384


def table(E):
    L, wide = E.L, baselines.SUITES[E.name][0]
    point = lambda P: bytes(2 * L) if P is None else E.bytes(P[0]) + E.bytes(P[1])
    on_bytes = lambda n, f: (n, lambda data: point(f(E, data)))
    on_elements = lambda n, f: (n * L, lambda data: point(f(E, *E.elements(data))))
    twice = lambda n, f: (2 * n, lambda data: f(data[:n]) + f(data[n:]))

    derive_map, fourth = on_bytes(2 * L, derive.derive), on_elements(2, fourth_root.written)
    hash_map, encode = on_bytes(2 * wide, baselines.hash_to_curve), on_bytes(wide, baselines.encode_to_curve)
    total_twice = on_elements(2, baselines.total_twice)
    maps = {
        **{"derive_" + form: derive_map for form in ("a_serial", "a", "b", "ac", "c", "c_gcd")},
        "derive_d": (2 * L, lambda data: E.bytes(derive.derive(E, data)[0])),
        "derive_b_x2": twice(*derive_map),
        **{"fourth_root_" + form: fourth for form in ("written", "shared", "forward")},
        "fourth_root_forward_x2": twice(*fourth),
        "fourth_root_inverse_in_power": on_elements(2, fourth_root.almost),
        "sswu_hash_serial": hash_map, "sswu_hash": hash_map, "sswu_hash_forward": hash_map,
        "sswu_hash_inverse_in_power": on_bytes(
            2 * wide, lambda E, data: baselines.sswu_twice_almost(E, *baselines.wide_elements(E, data))),
        "sswu_encode": encode, "sswu_encode_inverse_in_power": encode,
        "total_branch": on_elements(1, baselines.total_branch),
        "total_twice_serial": total_twice, "total_twice": total_twice,
        "two_symbols": on_elements(2, baselines.two_symbols),
    }
    if E is P384:
        maps["sixth_root"] = on_elements(2, baselines.sixth_root_sum)
        maps["sixth_root_inverse_in_power"] = on_elements(2, baselines.sixth_root_almost)
    else:                                             # the sign is the top bit of the first byte
        maps["swiftec"] = (2 * L, lambda data: point(baselines.swiftec(E, *E.elements(data), data[0] >> 7)))
    return maps
