import json

x = lambda v, *names: " ".join("fail" if v[n] is None else "x" + v[n] for n in names)
text = lambda s: "x" + s.encode().hex()
flip = lambda s, at=-1: (b := bytearray.fromhex(s), b.__setitem__(at, b[at] ^ 1), b.hex())[-1]
EDDSA = 1, 3, 4, 6

def vec(s):
    n = len(s) // 2
    return (f"{n:02x}" if n < 64 else f"{0x4000 + n:04x}" if n < 16384 else f"{0x80000000 + n:08x}") + s

def context(v, tree_hash=""):
    return (f"x0001{v['cipher_suite']:04x}{vec(v['group_id'])}{v.get('epoch', 0):016x}"
            f"{vec(v.get('tree_hash', tree_hash))}{vec(v.get('confirmed_transcript_hash', ''))}00")

def tree_math(v):
    d = v["n_leaves"].bit_length() - 1
    yield f"root {d} => {v['root']} {v['n_nodes']}"
    for i, row in enumerate(zip(*(v[n] for n in ("left", "right", "parent", "sibling")))):
        yield f"relations {d} {i} => " + " ".join("fail" if n is None else str(n) for n in row)

def crypto_basics(v):
    s = v["cipher_suite"]
    a, b, c, d, e, f = (v[n] for n in ("ref_hash", "expand_with_label", "derive_secret", "derive_tree_secret",
                                       "sign_with_label", "encrypt_with_label"))
    yield f"RefHash {s} {text(a['label'])} {x(a, 'value')} => {x(a, 'out')}"
    yield f"ExpandWithLabel {s} {x(b, 'secret')} {text(b['label'])} {x(b, 'context')} {b['length']} => {x(b, 'out')}"
    yield f"DeriveSecret {s} {x(c, 'secret')} {text(c['label'])} => {x(c, 'out')}"
    yield f"DeriveTreeSecret {s} {x(d, 'secret')} {text(d['label'])} {d['generation']} {d['length']} => {x(d, 'out')}"
    yield f"VerifyWithLabel {s} {x(e, 'pub')} {text(e['label'])} {x(e, 'content', 'signature')} => b1"
    yield f"VerifyWithLabel {s} {x(e, 'pub')} {text(e['label'])} x{flip(e['content'])} {x(e, 'signature')} => b0"
    yield f"sign-verify {s} {x(e, 'priv', 'pub')} {text(e['label'])} {x(e, 'content')} => b1"
    if s in EDDSA:
        yield f"SignWithLabel {s} {x(e, 'priv')} {text(e['label'])} {x(e, 'content')} x => {x(e, 'signature')}"
    yield (f"DecryptWithLabel {s} {x(f, 'priv')} {text(f['label'])} {x(f, 'context', 'kem_output', 'ciphertext')} "
           f"=> {x(f, 'plaintext')}")
    yield f"DecryptWithLabel {s} {x(f, 'priv')} {text(f['label'])} {x(f, 'context', 'kem_output')} x{flip(f['ciphertext'])} => fail"
    yield (f"encrypt-decrypt {s} {x(f, 'priv', 'pub')} {text(f['label'])} {x(f, 'context', 'plaintext')} "
           f"=> {x(f, 'plaintext')}")

def secret_tree(v):
    s, d = v["cipher_suite"], (len(v["leaves"]) - 1).bit_length()
    yield f"sender-data {s} {x(v['sender_data'], 'sender_data_secret', 'ciphertext')} => {x(v['sender_data'], 'key', 'nonce')}"
    for i, leaf in enumerate(v["leaves"]):
        for g in leaf:
            yield (f"secret-tree {s} {x(v, 'encryption_secret')} {d} {i} {g['generation']} => "
                   + x(g, "handshake_key", "handshake_nonce", "application_key", "application_nonce"))

def message_protection(v):
    """Each message also with a change in its last byte, which is in the membership tag or the ciphertext."""
    s, keys = v["cipher_suite"], x(v, "encryption_secret", "sender_data_secret", "membership_key")
    for name in "proposal_pub", "proposal_priv", "commit_pub", "commit_priv", "application_priv":
        raw = v[name.split("_")[0]]
        content = vec(raw) if name[0] == "a" else raw
        head = f"unprotect {s} {context(v)} {x(v, 'signature_pub')}"
        yield f"{head} {x(v, name)} {keys} => x{content}"
        yield f"{head} x{flip(v[name])} {keys} => fail"
        yield (f"protect-again {s} {context(v)} {x(v, 'signature_priv', 'signature_pub', name)} {keys} "
               f"=> {x(v, name)} x{content} b{int(s in EDDSA)}")
    application = f"0001{vec(v['group_id'])}{v['epoch']:016x}01000000010001{vec(v['application'])}00"
    yield f"protect-public {s} x{application} {context(v)} {x(v, 'membership_key')} => fail"

def key_schedule(v):
    s, init = v["cipher_suite"], v["initial_init_secret"]
    for n, e in enumerate(v["epochs"]):
        assert context(v | e | {"epoch": n}) == x(e, "group_context")
        yield f"schedule {s} x{init} {x(e, 'commit_secret', 'psk_secret', 'group_context')} => " + x(e, "joiner_secret",
            "welcome_secret", "init_secret", "sender_data_secret", "encryption_secret", "exporter_secret",
            "epoch_authenticator", "external_secret", "confirmation_key", "membership_key", "resumption_psk", "external_pub")
        p = e["exporter"]
        yield f"MLS-Exporter {s} {x(e, 'exporter_secret')} {text(p['label'])} {x(p, 'context')} {p['length']} => {x(p, 'secret')}"
        init = e["init_secret"]

def psk_secret(v):
    psks = " ".join(f"x01{vec(p['psk_id'])}{vec(p['psk_nonce'])} {x(p, 'psk')}" for p in v["psks"])
    yield f"psk_secret {v['cipher_suite']} {len(v['psks'])} {psks} => {x(v, 'psk_secret')}"

def transcript_hashes(v):
    yield (f"transcript {v['cipher_suite']} {x(v, 'confirmation_key', 'interim_transcript_hash_before', 'authenticated_content')}"
           f" => {x(v, 'confirmed_transcript_hash_after', 'interim_transcript_hash_after')}")

def welcome(v):
    yield f"welcome {v['cipher_suite']} {x(v, 'welcome', 'key_package', 'init_priv', 'signer_pub')} => b1"
    yield f"welcome {v['cipher_suite']} x{flip(v['welcome'])} {x(v, 'key_package', 'init_priv', 'signer_pub')} => b0"

def tree_operations(v):
    yield f"rootHash {v['cipher_suite']} {x(v, 'tree_before')} => {x(v, 'tree_hash_before')}"
    yield f"rootHash {v['cipher_suite']} {x(v, 'tree_after')} => {x(v, 'tree_hash_after')}"
    yield f"apply-tree {x(v, 'tree_before', 'proposal')} {v['proposal_sender']} => {x(v, 'tree_after')}"

def tree_validation(v, last=7):
    s = v["cipher_suite"]
    yield f"treeHash {s} {x(v, 'tree')} => " + " ".join("x" + h for h in v["tree_hashes"])
    yield f"resolutions {x(v, 'tree')} => " + " ".join(" ".join(map(str, r)) + " fail" for r in v["resolutions"])
    root = v["tree_hashes"][len(v["tree_hashes"]) // 2]
    if s <= last:
        yield f"verifyTree {s} {context(v, root)} {x(v, 'tree')} => b1"
    yield f"verifyParentHashes {s} {x(v, 'tree')} => b1"
    yield f"verifyParentHashes-bottom-up {s} {x(v, 'tree')} => b1"

def treekem(v):
    head, leaves = f"{v['cipher_suite']} {context(v)} {x(v, 'ratchet_tree')}", v["leaves_private"]
    ring = lambda m: (f"{m['index']} {x(m, 'encryption_priv')} {len(m['path_secrets'])} "
                      + " ".join(x(s, "path_secret") for s in m["path_secrets"]))
    for m in leaves:
        yield (f"private-state {v['cipher_suite']} {x(v, 'ratchet_tree')} {m['index']} {x(m, 'encryption_priv', 'signature_priv')} "
               f"{len(m['path_secrets'])} {' '.join(str(s['node']) + ' ' + x(s, 'path_secret') for s in m['path_secrets'])} => b111")
    for p in v["update_paths"]:
        others = [m for m in leaves if m["index"] != p["sender"]]
        for m in others:
            yield (f"treekem {head} {p['sender']} {x(p, 'update_path')} {ring(m)} x{p['path_secrets'][m['index']]} "
                   f"=> {x(p, 'tree_hash_after', 'commit_secret')} b1")
        for m in leaves:
            if m["index"] == p["sender"]:
                yield (f"treekem-new {head} {m['index']} {x(m, 'signature_priv')} {len(others)} {' '.join(map(ring, others))} "
                       f"=> b{'1' * len(others)}")

TYPES = {"ratchet_tree": "ratchet_tree", "group_secrets": "GroupSecrets", "add_proposal": "Add", "update_proposal": "Update",
         "remove_proposal": "Remove", "pre_shared_key_proposal": "PreSharedKey", "re_init_proposal": "ReInit",
         "external_init_proposal": "ExternalInit", "group_context_extensions_proposal": "GroupContextExtensions",
         "commit": "Commit"}

def messages(v):
    """Each structure also with one byte more and one byte less."""
    for name in v:
        op = f"recode-{TYPES.get(name, 'MLSMessage')} {x(v, name)}"
        yield f"{op} => {x(v, name)}\n{op}00 => fail\n{op[:-2]} => fail"

def deserialization(v):
    yield f"ReadVarint {x(v, 'vlbytes_header')} => {v['length']} x\nWriteVarint {v['length']} => {x(v, 'vlbytes_header')}"

def passive_keys(v):
    yield f"key-package-keys {v['cipher_suite']} {x(v, 'key_package', 'init_priv', 'encryption_priv', 'signature_priv')} => b111"

def passive_client(v):
    """A long history also up to its second epoch."""
    if len(v["epochs"]) > 100:
        yield from passive_client(v | {"epochs": v["epochs"][:2]})
    psks = " ".join(f"x01{vec(p['psk_id'])}00 {x(p, 'psk')}" for p in v["external_psks"])
    epochs = " ".join(f"{len(e['proposals'])} {' '.join('x' + p for p in e['proposals'])} {x(e, 'commit')}" for e in v["epochs"])
    yield (f"passive {v['cipher_suite']} {x(v, 'key_package', 'init_priv', 'encryption_priv')} {len(v['external_psks'])} {psks} "
           f"{x(v, 'welcome', 'ratchet_tree')} {len(v['epochs'])} {epochs} => {x(v, 'initial_epoch_authenticator')} "
           + " ".join(x(e, "epoch_authenticator") for e in v["epochs"]))

def each(f):
    return lambda path: (line for v in json.load(open(path)) for line in f(v))

FORMATS = {"mls-" + f.__name__.replace("_", "-"): each(f) for f in (tree_math, crypto_basics, secret_tree,
    message_protection, key_schedule, psk_secret, transcript_hashes, welcome, tree_operations, tree_validation, treekem,
    messages, deserialization, passive_keys, passive_client)}
FORMATS["mls-tree-validation-6"] = each(lambda v: tree_validation(v, 6))
