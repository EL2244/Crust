from Rfc8391 import registered

def verdicts(path):
    """A signature of the wrong length is refused."""
    for c in registered(path):
        whole = len(c["sig"]) == c["skip"] + c["n"] * (1 + c["layers"] * (c["n"] + 3 + c["height"]))
        yield f"second.{c['name']}.verify x{c['sig']} x{c['M']} x{c['PK']} => {int(c['valid']) if whole else 'fail'}"

FORMATS = {"second-xmss-verdicts": verdicts}
