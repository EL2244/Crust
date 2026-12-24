import json, re

def appendix(path):
    """Appendix A. The values under a mode hold for its vectors, and those of a batch are separated by commas."""
    for suite, text in re.findall(r"^A\.\d\. (\w+)-\w+\n(.*?)(?=^A\.\d\. |\Z)", open(path).read(), re.S | re.M):
        for mode, (name, body) in enumerate(re.findall(r"^A[.\d]+ (\w+) Mode\n(.*?)(?=^A[.\d]+ \w+ Mode|\Z)", text, re.S | re.M)):
            fields = lambda s: {k: ["x" + y for y in "".join(v.split()).split(",")]
                                for k, v in re.findall(r"^(\w+) = (.*?)(?=^\w+ = |\Z)", s, re.S | re.M)}
            keys, *vectors = map(fields, re.split(r"^A[.\d]+ Test Vector .*\n", body, flags=re.M))
            (seed,), (info,), (sk,), (pk,) = keys["Seed"], keys["KeyInfo"], keys["skSm"], keys.get("pkSm", [None])
            yield f"{suite}-DeriveKeyPair{'' if pk else '-private'} {mode} {seed} {info} => {sk} {pk or ''}"
            for v in vectors:
                (info,), (proof,), (r,) = (v.get(k, [None]) for k in ("Info", "Proof", "ProofRandomScalar"))
                lists = [v[k] for k in ("Input", "Blind", "EvaluationElement", "BlindedElement", "Output")]
                X, R, B, A, Y = map(" ".join, lists)
                for x, blind, b, a, y in zip(*lists):
                    yield f"{suite}-Blind {mode} {x} {blind} => {blind} {a}"
                    yield f"{suite}-POPRF-Evaluate {sk} {x} {info} => {y}" if info else f"{suite}-Evaluate {mode} {sk} {x} => {y}"
                if name == "OPRF":
                    yield f"{suite}-OPRF-BlindEvaluate {sk} {A} => {B}\n{suite}-OPRF-Finalize {X} {R} {B} => {Y}"
                elif name == "VOPRF" and len(lists[0]) == 1:
                    yield f"{suite}-VOPRF-BlindEvaluate {sk} {pk} {A} {r} => {B} {proof}"
                    yield f"{suite}-VOPRF-Finalize {X} {R} {B} {A} {pk} {proof} => {Y}"
                elif name == "VOPRF":
                    yield f"{suite}-VOPRF-Batch-BlindEvaluate {sk} {pk} {r} {A} => {B} {proof}"
                    yield f"{suite}-VOPRF-Batch-Finalize {pk} {proof} {X} {R} {B} {A} => {Y}"
                elif len(lists[0]) == 1:
                    yield f"{suite}-POPRF-BlindEvaluate {sk} {A} {info} {r} => {B} {proof}"
                    yield f"{suite}-POPRF-client {X} {info} {pk} {R} {B} {proof} => {A} {Y}"
                else:
                    yield f"{suite}-POPRF-Batch-BlindEvaluate {sk} {info} {r} {A} => {B} {proof}"
                    yield f"{suite}-POPRF-Batch-client {info} {pk} {proof} {X} {R} {B} => {Y}"

def swift(path):
    """The cases with a wrong proof. The file has commas before closing brackets."""
    for s in json.loads(re.sub(r",(\s*[]}])", r"\1", open(path).read())):
        suite, pk = s["identifier"].split("-")[0], "x" + s["pkSm"]
        for v in s["vectors"]:
            if v["result"] == "invalidProof":
                X, R, B, A = ("x" + v[k] for k in ("Input", "Blind", "EvaluationElement", "BlindedElement"))
                proof = "x" + v["Proof"]["proof"]
                yield (f"{suite}-VOPRF-Finalize {X} {R} {B} {A} {pk} {proof} => fail" if s["mode"] == 1 else
                       f"{suite}-POPRF-client {X} x{v['Info']} {pk} {R} {B} {proof} => {A} fail")

def libsodium(path):
    for v in json.load(open(path)):
        yield f"ristretto255-HashToGroup {v['mode']} x{v['input']} => x{v['element']}"

FORMATS = {"rfc9497": appendix, "oprf-swift": swift, "oprf-libsodium": libsodium}
