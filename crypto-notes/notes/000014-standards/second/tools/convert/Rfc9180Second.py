import json
from Rfc9180 import boringssl, botan, wycheproof_hpke

def clamp(kem, sk):
    """The vectors print the private keys of X25519 and X448 as they are derived, and 7.1.2 clamps them."""
    k = bytearray.fromhex(sk)
    if kem == 32:
        k[0] &= 248; k[31] &= 127; k[31] |= 64
    if kem == 33:
        k[0] &= 252; k[55] |= 128
    return k.hex()

def hpke(path):
    for t in json.load(open(path)):
        x = lambda *names: " ".join("x" + t.get(n, "") for n in names)
        kem, suite = t["kem_id"], f"{t['kem_id']} {t['kdf_id']} {t['aead_id']}"
        sender = f"{suite} {t['mode']} {x('pkRm', 'info', 'psk', 'psk_id', 'skSm', 'ikmE')}"
        recipient = f"{suite} {t['mode']} {x('enc', 'skRm', 'info', 'psk', 'psk_id', 'pkSm')}"
        for role in (r for r in "ERS" if "ikm" + r in t):
            yield f"second.DeriveKeyPair {kem} {x('ikm' + role)} => x{clamp(kem, t[f'sk{role}m'])} {x(f'pk{role}m')}"
            if kem in (32, 33):
                yield f"second.DeriveKeyPair-string {kem} {x('ikm' + role)} => {x(f'sk{role}m')}"
        yield f"second.encap {kem} {x('pkRm', 'skSm', 'ikmE')} => {x('shared_secret', 'enc')}"
        yield f"second.decap {kem} {x('enc', 'skRm', 'pkSm')} => {x('shared_secret')}"
        channel = f" {x('key', 'base_nonce')} 0" if t["aead_id"] != 0xFFFF else ""
        yield (f"second.KeySchedule {suite} {t['mode']} {x('shared_secret', 'info', 'psk', 'psk_id')} => "
               f"{x('key_schedule_context', 'secret', 'exporter_secret')}{channel}")
        numbered = [(e.get("sequence number", i), e) for i, e in enumerate(t["encryptions"])]
        state = f"{suite} {x('key', 'base_nonce', 'exporter_secret')}"
        for seq, e in numbered:
            yield f"second.ComputeNonce {x('base_nonce')} {seq} => x{e['nonce']}"
            if seq in (4, 255, 256):
                yield f"second.Context.Seal {state} {seq} x{e['aad']} x{e['pt']} => x{e['ct']} {seq + 1}"
                yield f"second.Context.Open {state} {seq} x{e['aad']} x{e['ct']} => x{e['pt']} {seq + 1}"
        if run := [e for i, (seq, e) in enumerate(numbered) if i == seq]:
            words = lambda *names: " ".join("x" + e[n] for e in run for n in names)
            yield f"second.send {sender} {words('aad', 'pt')} => {x('enc')} {words('ct')}"
            yield f"second.receive {recipient} {words('aad', 'ct')} => {words('pt')}"
            e = run[0]
            yield f"second.Seal {sender} x{e['aad']} x{e['pt']} => {x('enc')} x{e['ct']}"
            yield f"second.Open {recipient} x{e['aad']} x{e['ct']} => x{e['pt']}"
        for e in t["exports"]:
            yield (f"second.Context.Export {suite} {x('exporter_secret')} x{e['exporter_context']} {e['L']} => "
                   f"x{e['exported_value']}")
        yield f"second.SendExport {sender} x{e['exporter_context']} {e['L']} => {x('enc')} x{e['exported_value']}"
        yield f"second.ReceiveExport {recipient} x{e['exporter_context']} {e['L']} => x{e['exported_value']}"

def pairs(path):
    return ["second.Derive" + line[8:] for line in open(path).read().splitlines() if line.startswith("GenerateKeyPair")]

def sets(path):
    for t in boringssl(path):
        x = lambda *names: " ".join("x" + t.get(n, "") for n in names)
        kem, suite = t["kem_id"], f"{t['kem_id']} {t['kdf_id']} {t['aead_id']} {t['mode']}"
        recipient = f"{suite} {x('enc', 'skRm', 'info', 'psk', 'psk_id', 'pkSm')}"
        words = lambda *names: " ".join("x" + e[n] for e in t["encryptions"] for n in names)
        yield f"second.DeriveKeyPair {kem} {x('ikmR')} => x{clamp(kem, t['skRm'])} {x('pkRm')}"
        yield f"second.decap {kem} {x('enc', 'skRm', 'pkSm')} => {x('shared_secret')}"
        yield f"second.receive {recipient} {words('aad', 'ct')} => {words('pt')}"
        for e in t["exports"]:
            yield f"second.ReceiveExport {recipient} x{e['exporter_context']} {e['L']} => x{e['exported_value']}"
        if "ikmE" in t:
            yield f"second.encap {kem} {x('pkRm', 'skSm', 'ikmE')} => {x('shared_secret', 'enc')}"
            yield f"second.send {suite} {x('pkRm', 'info', 'psk', 'psk_id', 'skSm', 'ikmE')} {words('aad', 'pt')} => {x('enc')} {words('ct')}"

def wycheproof(path):
    """The errors are ValidationError, DeserializeError and OpenError. The last ends a run of messages."""
    def fail(t):
        flags = " ".join(t["flags"])
        return "fail 0" if "Small" in flags or "Low" in flags else "fail 1" if "Length" in flags or "EncTrailing" in flags else "fail 4"
    for line in wycheproof_hpke(path, "second.", "receive", fail):
        call, result = line.split(" => ")
        yield f"{call} => fail 4" if "receive" in call and "fail" in result else line

FORMATS = {"second-hpke-boringssl": sets, "second-hpke": hpke, "second-hpke-pairs": pairs,
           "second-wycheproof-hpke": wycheproof,
           "second-botan-hpke": lambda path: botan(path, "second.", "receive")}
