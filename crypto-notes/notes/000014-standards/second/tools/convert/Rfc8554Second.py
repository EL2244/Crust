from Rfc8554 import hss, mbedtls

def verdicts(lines):
    for line in lines:
        op, key, S, M, _, result = line.split()
        yield f"second.{op} {key} {M} {S} => {result}"

FORMATS = {"second-hss": lambda p: verdicts(hss(p)), "second-mbedtls-lms": lambda p: verdicts(mbedtls(p))}
