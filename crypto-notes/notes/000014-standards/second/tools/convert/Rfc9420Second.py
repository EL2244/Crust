"""Files in the formats of the working group's test vectors for RFC 9420."""
import json, re

x = lambda s: "fail" if s is None else "x" + s
text = lambda s: "x" + s.encode().hex()
many = lambda items: " ".join([str(len(items)), *items])
EDDSA = (1, 3, 4, 6)
# In treekem.json and in the files from mlspp, leaves are validated for the suites 1 to 6, which they list.
validated = lambda v, line: [line] * (v["cipher_suite"] <= v["last"])

def vector(s):
    n = len(s) // 2
    return (f"{n:02x}" if n < 64 else f"{0x4000 + n:04x}") + s

def context(v, tree_hash):
    return (f"x0001{v['cipher_suite']:04x}{vector(v['group_id'])}{v['epoch']:016x}{vector(tree_hash)}"
            f"{vector(v['confirmed_transcript_hash'])}00")

def changed(s):
    """The string with its last bit changed."""
    return s[:-1] + f"{int(s[-1], 16) ^ 1:x}"

def tree_math(v):
    d = v["n_leaves"].bit_length() - 1
    yield f"size {d} => {v['n_nodes']} {v['root']}"
    pair = lambda a, b: "0" if a is None else f"2 {a} {b}"
    for i in range(v["n_nodes"]):
        yield f"node {d} {i} => {pair(v['left'][i], v['right'][i])} {pair(v['parent'][i], v['sibling'][i])}"

def crypto_basics(v):
    s = v["cipher_suite"]
    r, e, d, t = v["ref_hash"], v["expand_with_label"], v["derive_secret"], v["derive_tree_secret"]
    yield f"ref {s} {text(r['label'])} {x(r['value'])} => {x(r['out'])}"
    yield f"expand {s} {x(e['secret'])} {text(e['label'])} {x(e['context'])} {e['length']} => {x(e['out'])}"
    yield f"derive {s} {x(d['secret'])} {text(d['label'])} => {x(d['out'])}"
    yield f"derive-tree {s} {x(t['secret'])} {text(t['label'])} {t['generation']} {t['length']} => {x(t['out'])}"
    g = v["sign_with_label"]
    what = f"{text(g['label'])} {x(g['content'])}"
    yield f"verify {s} {x(g['pub'])} {what} {x(g['signature'])} => 1"
    yield f"verify {s} {x(g['pub'])} {what}00 {x(g['signature'])} => 0"
    yield f"verify {s} {x(g['pub'])}00 {what} {x(g['signature'])} => 0"
    yield f"sign-verify {s} {x(g['priv'])} {x(g['pub'])} {what} => 1"
    if s in EDDSA:
        yield f"sign {s} {x(g['priv'])} {what} => {x(g['signature'])}"
    c = v["encrypt_with_label"]
    what = f"{text(c['label'])} {x(c['context'])}"
    yield f"decrypt {s} {x(c['priv'])} {what} {x(c['kem_output'])} {x(c['ciphertext'])} => {x(c['plaintext'])}"
    yield f"decrypt {s} {x(c['priv'])} {what}00 {x(c['kem_output'])} {x(c['ciphertext'])} => fail"
    yield f"encrypt-decrypt {s} {x(c['priv'])} {x(c['pub'])} {what} {x(c['plaintext'])} => {x(c['plaintext'])}"

def key_schedule(v):
    s, init = v["cipher_suite"], v["initial_init_secret"]
    for i, e in enumerate(v["epochs"]):
        yield (f"context {s} {x(v['group_id'])} {i} {x(e['tree_hash'])} {x(e['confirmed_transcript_hash'])}"
               f" => {x(e['group_context'])}")
        names = ("joiner_secret welcome_secret sender_data_secret encryption_secret exporter_secret external_secret "
                 "confirmation_key membership_key resumption_psk epoch_authenticator init_secret external_pub")
        yield (f"schedule {s} {x(init)} {x(e['commit_secret'])} {x(e['psk_secret'])} {x(e['group_context'])} => "
               + " ".join(x(e[n]) for n in names.split()))
        p = e["exporter"]
        yield f"export {s} {x(e['exporter_secret'])} {text(p['label'])} {x(p['context'])} {p['length']} => {x(p['secret'])}"
        init = e["init_secret"]

def psk_secret(v):
    psks = [f"{x(p['psk_id'])} {x(p['psk_nonce'])} {x(p['psk'])}" for p in v["psks"]]
    yield f"psk {v['cipher_suite']} {many(psks)} => {x(v['psk_secret'])}"

def secret_tree(v):
    s, d, a = v["cipher_suite"], len(v["leaves"]).bit_length() - 1, v["sender_data"]
    yield f"sender-data {s} {x(a['sender_data_secret'])} {x(a['ciphertext'])} => {x(a['key'])} {x(a['nonce'])}"
    for leaf, steps in enumerate(v["leaves"]):
        for g in steps:
            for kind, name in (1, "application"), (2, "handshake"), (3, "handshake"):
                yield (f"ratchet {s} {x(v['encryption_secret'])} {d} {leaf} {kind} {g['generation']}"
                       f" => {x(g[name + '_key'])} {x(g[name + '_nonce'])}")

def transcript_hashes(v):
    yield (f"transcript {v['cipher_suite']} {x(v['confirmation_key'])} {x(v['interim_transcript_hash_before'])} "
           f"{x(v['authenticated_content'])} => {x(v['confirmed_transcript_hash_after'])} "
           f"{x(v['interim_transcript_hash_after'])} 1")

def message_protection(v):
    head = f"{v['cipher_suite']} {context(v, v['tree_hash'])}"
    other = f"{v['cipher_suite']} {context(v, changed(v['tree_hash']))}"
    public = f"{x(v['signature_pub'])} {x(v['membership_key'])}"
    private = f"{x(v['signature_pub'])} {x(v['sender_data_secret'])} {x(v['encryption_secret'])}"
    for op, keys, end, kinds in ("public", public, "_pub", ()), ("private", private, "_priv", ("application",)):
        for kind in ("proposal", "commit", *kinds):
            content = vector(v[kind]) if kind == "application" else v[kind]
            yield f"{op} {head} {keys} {x(v[kind + end])} => {x(content)} {x(v[kind + end])}"
            yield f"{op} {head} {keys} {x(changed(v[kind + end]))} => fail"
            yield f"{op} {head} {changed(keys)} {x(v[kind + end])} => fail"
            yield f"{op} {other} {keys} {x(v[kind + end])} => fail"
    yield f"application {head} {x(v['membership_key'])} {x(v['application'])} => fail"

def messages(v):
    types = "add update remove pre_shared_key re_init external_init group_context_extensions".split()
    for name, value in v.items():
        if name.endswith("_proposal") and name[:-9] in types:
            op = f"proposal {types.index(name[:-9]) + 1}"
        else:
            op = f"again {dict(ratchet_tree=1, group_secrets=2, commit=3).get(name, 0)}"
        yield f"{op} {x(value)} => {x(value)}"
        yield f"{op} {x(value)}00 => fail"
        yield f"{op} {x(value[:-2])} => fail"

def welcome(v):
    head = f"welcome {v['cipher_suite']} {x(v['key_package'])} {x(v['init_priv'])}"
    yield f"{head} {x(v['signer_pub'])} {x(v['welcome'])} => 1 1"
    yield f"{head} {x(changed(v['signer_pub']))} {x(v['welcome'])} => 0 1"
    yield f"{head} {x(v['signer_pub'])} {x(changed(v['welcome']))} => fail"

def tree_operations(v):
    yield (f"apply {v['cipher_suite']} {x(v['tree_before'])} {v['proposal_sender']} {x(v['proposal'])} => "
           f"{x(v['tree_hash_before'])} {x(v['tree_after'])} {x(v['tree_hash_after'])}")

def tree_validation(v):
    s = v["cipher_suite"]
    for i, r in enumerate(v["resolutions"]):
        yield f"resolution {x(v['tree'])} {i} => {many([str(n) for n in r])}"
    yield f"hashes {s} {x(v['tree'])} => " + " ".join(map(x, v["tree_hashes"]))
    yield from validated(v, f"valid {s} {x(v['tree'])} {x(v['group_id'])} => 1 1 1")

def treekem(v):
    head = f"{v['cipher_suite']} {context(v, '')} {x(v['ratchet_tree'])}"
    members = {m["index"]: m for m in v["leaves_private"]}
    ring = lambda m: f"{m['index']} {x(m['encryption_priv'])} {many([x(p['path_secret']) for p in m['path_secrets']])}"
    for u in v["update_paths"]:
        yield from validated(v, f"leaf {v['cipher_suite']} {x(v['group_id'])} {u['sender']} {x(u['update_path'])} => 1")
        yield f"leaf {v['cipher_suite']} {x(v['group_id'])} {u['sender'] + 1} {x(u['update_path'])} => 0"
        for i, secret in enumerate(u["path_secrets"]):
            if secret is not None and i in members:
                yield (f"treekem {head} {u['sender']} {x(u['update_path'])} {ring(members[i])} => "
                       f"{x(u['tree_hash_after'])} {x(secret)} {x(u['commit_secret'])}")
    first, last = min(members), max(members)
    yield from validated(v, f"treekem-new {head} {first} {x(members[first]['signature_priv'])} {ring(members[last])} => 1 1 1")

def passive_client(v):
    if len(v["epochs"]) > 100:
        yield from passive_client(v | {"epochs": v["epochs"][:2]})
    psks = [f"{x(p['psk_id'])} {x(p['psk'])}" for p in v["external_psks"]]
    epochs = [f"{many([x(p) for p in e['proposals']])} {x(e['commit'])}" for e in v["epochs"]]
    views = [v["initial_epoch_authenticator"]] + [e["epoch_authenticator"] for e in v["epochs"]]
    yield (f"passive {v['cipher_suite']} {x(v['key_package'])} {x(v['init_priv'])} {x(v['encryption_priv'])} "
           f"{many(psks)} {x(v['welcome'])} {x(v['ratchet_tree'])} {many(epochs)} => " + " ".join(map(x, views)))

def deserialization(v):
    yield f"length {x(v['vlbytes_header'])} => {v['length']} x"
    yield f"header {v['length']} => {x(v['vlbytes_header'])}"

def convert(path):
    folder, name = path[:-5].split("/")[-2:]
    kind = globals()[re.sub("client.*", "client", name).replace("-", "_")]
    last = {"last": 6 if folder == "mlspp" or name == "treekem" else 7} if name.startswith("tree") else {}
    return [line for v in json.load(open(path)) for line in kind(v | last)]

FORMATS = {"second-mls": convert}
