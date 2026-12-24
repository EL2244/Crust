import re
from Rfc9380 import besu, botan, ethereum

def suites(convert):
    """The lines of the first text that concern the suites of section 8."""
    def lines(path):
        for line in convert(path):
            if m := re.fullmatch(r"(\w+?)_XMD:\S+_(RO|NU)_(map-clear)? (.*)", line):
                yield f"second.{m[1]}.{m[3] or m[2]} {m[4]}"
    return lines

FORMATS = {"second-botan-h2c": suites(botan), "second-besu-map": suites(besu), "second-ethereum-map": suites(ethereum)}
