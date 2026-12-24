from Rfc9001 import events, keys, once, x

def capture(path):
    for kind, e, *_ in events(path):
        if kind == "retry":
            yield f"retryValid {x(e[0])} {x(e[1])} => b1"
        elif kind == "packet":
            suite, secret, n, _, offset, packet, pn, header, payload = e
            code, k = f"x{suite or 4865:x}", " ".join(map(x, keys(suite or 4865, secret, n)))
            yield f"keysAt {code} {x(secret)} {n} => {k} b{n % 2}"
            yield f"protect {code} {k} {x(header[:offset])} {pn} {x(payload)} => {x(packet)}"

FORMATS = {"second-quic-capture": once(capture)}
