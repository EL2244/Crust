import re

def groups(path):
    for bits, id, p, g in re.findall(r"(\d+)-bit.*group(\d+)\n.*\nP = (\w+)\nG = (\d+)", open(path).read()):
        yield f"group {id} => {bits} {int(p, 16)} {g}"

FORMATS = {"modp-groups": groups}
