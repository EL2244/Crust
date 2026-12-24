import re

def fields(text):
    return {k: "".join(s.split()).split(",") for k, s in re.findall(r"^(\w+) =(.*?)(?=^\w+ =|\Z)", text, re.S | re.M)}

def appendix(path):
    """Appendix A."""
    for part in re.split(r"^(?=A\.)", open(path).read(), flags=re.M)[1:]:
        heading, _, body = part.partition("\n")
        v = {k: ["x" + s for s in l] for k, l in fields(body).items()}
        if heading.split()[0].count(".") == 2:
            suite = heading.split()[1]
        elif "Mode" in heading:
            name, key = heading.split()[1], v
            mode, sk = ["OPRF", "VOPRF", "POPRF"].index(name), v["skSm"][0]
            if mode:
                pk = v["pkSm"][0]
                yield f"derive-{suite} {mode} {v['Seed'][0]} {v['KeyInfo'][0]} => {sk} {pk}"
                yield f"generate-{suite} {sk} => {sk} {pk}"
            else:
                yield f"secret-{suite} {v['Seed'][0]} {v['KeyInfo'][0]} => {sk}"
        else:
            rows = list(zip(v["Input"], v["Blind"], v["BlindedElement"], v["EvaluationElement"]))
            pending, out = " ".join(" ".join(r) for r in rows), " ".join(v["Output"])
            blinded, evaluated = " ".join(v["BlindedElement"]), " ".join(v["EvaluationElement"])
            info = v["Info"][0] if mode == 2 else ""
            for (i, b, B, E), y in zip(rows, v["Output"]):
                yield f"blind-{suite} {mode} {i} {b} => {B}"
                yield f"POPRF.evaluate-{suite} {sk} {i} {info} => {y}" if mode == 2 else f"evaluate-{suite} {mode} {sk} {i} => {y}"
            if mode == 0:
                yield f"OPRF.blindEvaluate-{suite} {sk} {blinded} => {evaluated}"
                yield f"OPRF.finalize-{suite} {pending} => {out}"
                continue
            proof, r = v["Proof"][0], v["ProofRandomScalar"][0]
            if mode == 1:
                yield f"VOPRF.blindEvaluate-{suite} {sk} {pk} {r} {blinded} => {evaluated} {proof}"
                yield f"VOPRF.finalize-{suite} {pk} {proof} {pending} => {out}"
            else:
                yield f"POPRF.blindEvaluate-{suite} {sk} {info} {r} {blinded} => {evaluated} {proof}"
                yield f"POPRF.client-{suite} {pk} {info} {proof} {pending} => {out}"

FORMATS = {"rfc9497-second": appendix}
