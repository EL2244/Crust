import re

def rsp(path):
    """The records of a CAVP response file. Bracketed lines and a record's fields stay set until replaced."""
    fields, fresh = {}, False
    for line in list(open(path)) + [""]:
        line = line.strip()
        if m := re.fullmatch(r"\[?([^#=\[]+?) ?= ?(\w*)\]?", line):
            fields[m[1]] = m[2]
            fresh = fresh or not line.startswith("[")
        elif line == "FAIL":
            fields["FAIL"] = line
        elif not line and fresh:
            yield dict(fields)
            fields.pop("FAIL", None)
            fresh = False

def botan(path):
    """The records of a file of Botan's tests, each with the heading above it."""
    heading, fields = None, {}
    for line in open(path):
        if m := re.match(r"\[(.*)\]", line):
            heading = m[1]
        elif m := re.match(r"(\w+) = ?(.*)", line):
            fields[m[1]] = m[2].strip()
            if m[1] in ("Out", "Output"):
                yield heading, fields
                fields = {}

def evp(path):
    """The records of a file of OpenSSL's tests. A quoted value becomes hexadecimal, and a control a field."""
    for text in re.sub(r"^#.*\n", "", open(path).read(), flags=re.M).split("\n\n"):
        fields = {}
        for key, value in re.findall(r"^([\w.]+) =[ \t]*(.*)", text, re.M):
            if key.startswith("Ctrl"):
                key, value = value.split(":", 1)
            fields[key] = value[1:-1].encode().hex() if value.startswith('"') else value.strip()
        if fields:
            yield fields

FORMATS = {"lines": lambda path: open(path).read().splitlines()}
