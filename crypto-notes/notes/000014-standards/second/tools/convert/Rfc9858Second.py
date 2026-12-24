import json

def acvp(keep):
    def vectors(path):
        file = json.load(open(path))
        for g in file["testGroups"]:
            for t in g["tests"]:
                K = t.get("publicKey") or g["publicKey"]
                if file["mode"] == "keyGen":
                    line = f"LMS.publicKey {int(K[:8], 16)} {int(K[8:16], 16)} x{t['i']} x{t['seed']} => x{K} x{K[48:]} 0"
                else:
                    line = f"LMS.verify x{K} x{t['message']} x{t['signature']} => {int(t.get('testPassed', True))}"
                if keep(file["mode"] == "keyGen" and "H10" in g["lmsMode"]):
                    yield "second." + line
    return vectors

FORMATS = {"acvp-lms-second": acvp(lambda tall: not tall), "acvp-lms-second-long": acvp(lambda tall: tall)}
