import json, re

# The generators, from RFC 9496, A.1, and SP 800-186, 3.2.1.3.
GENERATORS = {"ristretto255": "e2f2ae0a6abc4e71a884a961c500515f58e30b6aa582dd8db6a65945e08d2d76",
              "P256": "036b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296"}

def appendix(path):
    """Appendix C. Intermediate values that no function returns are computed by the operations oprf_key and schedule."""
    for text in re.split(r"^C\.\d\.\d\. .*\n", open(path).read(), flags=re.M)[1:]:
        text = re.sub(r"^C[.\d]+ .*\n", "", text, flags=re.M)
        raw = {k: "".join(v.split()) for k, v in re.findall(r"^(\w+): (.*?)(?=^\w+: |\Z)", text, re.S | re.M)}
        v = lambda *keys: " ".join("x" + raw[k] if k in raw else "0" for k in keys)
        op = lambda s: f"{raw['Group'].split('_')[0]}-{s} {v('Context')}"
        n = {k: int(raw[k]) for k in ("Nok", "Nx", "Nm", "Nh", "Npk", "Nsk")}
        Noe = len(raw["KE1"]) // 2 - 32 - n["Npk"]
        yield f"{op('sizes')} => x{raw['OPRF'].encode().hex()} 1 {Noe} {' '.join(map(str, n.values()))} {n['Npk']}"
        # The printed keys are pairs, and for curve25519 the derivation leaves the private key as it is.
        for side in "client", "server":
            if (k := f"{side}_private_key") in raw:
                B, G = v(f"{side}_public_key"), GENERATORS.get(raw["Group"].split("_")[0])
                yield (f"{op('DiffieHellman')} {v(k)} x{G} => 1 {B}" if G else
                       f"{op('DeriveDiffieHellmanKeyPair')} {v(k)} => {v(k)} {B}")
        server = lambda record: (f"{v('server_identity', 'server_private_key', 'server_public_key')} {record} " + v(
            "credential_identifier", "oprf_seed", "KE1", "client_identity", "masking_nonce", "server_nonce", "server_keyshare_seed"))
        if "KE3" not in raw:
            record = v("client_public_key") + raw["masking_key"] + "00" * (32 + n["Nm"])
            yield f"{op('fakeRecord')} {v('client_public_key', 'masking_key')} => {record}"
            yield f"{op('GenerateKE2-message')} {server(record)} => {v('KE2')}"
            continue
        ids, masking_key = v("server_identity", "client_identity"), raw["registration_upload"][2 * n["Npk"]:][:2 * n["Nh"]]
        yield f"{op('CreateRegistrationRequest')} {v('password', 'blind_registration')} => {v('registration_request', 'blind_registration')}"
        yield f"{op('oprf_key')} {v('credential_identifier', 'oprf_seed')} => {v('oprf_key')}"
        yield (f"{op('CreateRegistrationResponse')} {v('registration_request', 'server_public_key', 'credential_identifier', 'oprf_seed')}"
               f" => {v('registration_response')}")
        yield f"{op('randomize')} {v('password', 'blind_registration')} x{raw['registration_response'][:2 * Noe]} => {v('randomized_password')}"
        yield f"{op('Expand')} {v('randomized_password', 'envelope_nonce')}{b'AuthKey'.hex()} {n['Nh']} => {v('auth_key')}"
        yield (f"{op('Store')} {v('randomized_password', 'server_public_key')} {ids} {v('envelope_nonce')}"
               f" => {v('envelope', 'client_public_key')} x{masking_key} {v('export_key')}")
        yield (f"{op('FinalizeRegistrationRequest')} {v('password', 'blind_registration', 'registration_response')} {ids} "
               f"{v('envelope_nonce')} => {v('registration_upload', 'export_key')}")
        start = v("password", "blind_login", "client_nonce", "client_keyshare_seed")
        yield f"{op('GenerateKE1')} {start} => {v('KE1')}"
        yield f"{op('GenerateKE2')} {server(v('registration_upload'))} => {v('KE2', 'KE3', 'session_key')}"
        for backup in "", v("randomized_password"):
            yield (f"{op('client')} {start} {backup} {v('client_identity', 'server_identity', 'KE2')}"
                   f" => {v('KE3', 'session_key', 'export_key')}")
        yield f"{op('ServerFinish')} {v('KE3', 'session_key', 'KE3')} => {v('session_key')}"
        for side in "client", "server":
            raw.setdefault(f"{side}_identity", raw[f"{side}_public_key"])
        yield (f"{op('schedule')} " + v("client_identity", "KE1", "server_identity", "KE2", "server_private_key",
               "client_public_key", "server_keyshare_seed") + f" => {v('handshake_secret', 'server_mac_key', 'client_mac_key')}")

# The name, the length of an element and the length of a digest.
PARTS = {"RISTRETTO255": ("ristretto255", 32, 64), "CURVE25519": ("curve25519", 32, 64),
         "P256": ("P256", 33, 32), "P384": ("P384", 49, 48), "P521": ("P521", 67, 64)}

def opaque_ke(path):
    """The configuration has the hash function of the OPRF. The key exchange runs where the source uses the same one
    for it, and key pairs are derived where its seeds have Nseed bytes. The nonce of the envelope begins client_s_sk,
    and the server draws its nonce for masking, its seed and its nonce in turn from masking_nonce and server_e_sk."""
    for name, raw in json.load(open(path)).items():
        (oprf, Noe, Nh), (group, Npk, Nx) = (PARTS[k] for k in name.split("_TRIPLE_DH_"))
        family = {(group, group): group, ("ristretto255", "curve25519"): group}.get((oprf, group), f"{oprf}+{group}")
        v = lambda *keys: " ".join("x" + raw[k] for k in keys)
        op = lambda s: f"{family}-{s} {v('context')}"
        record, ke1, ke2 = raw["registration_upload"], raw["credential_request"], raw["credential_response"]
        masking_nonce, seed = "x" + raw["masking_nonce"][:64], "x" + raw["masking_nonce"][64:]
        register = v("password", "blinding_factor", "registration_response", "id_s", "id_u") + " x" + raw["client_s_sk"][:64]
        yield f"{op('CreateRegistrationRequest')} {v('password', 'blinding_factor')} => {v('registration_request', 'blinding_factor')}"
        yield (f"{op('CreateRegistrationResponse')} {v('registration_request', 'server_s_pk', 'credential_identifier', 'oprf_seed')}"
               f" => {v('registration_response')}")
        yield f"{op('masking')} {register} => x{record[2 * Npk:]} {v('export_key')}"
        yield (f"{op('CreateCredentialResponse')} x{ke1[:2 * Noe]} {v('server_s_pk', 'password_file', 'credential_identifier', 'oprf_seed')}"
               f" {masking_nonce} => x{ke2[:2 * (Noe + 32 + Npk + 32 + Nh)]}")
        if Npk > 33:
            if oprf == group:
                yield (f"{op('long-seed')} {v('id_u')} x{ke1} {v('id_s')} x{ke2} {v('server_s_sk')} x{record[:2 * Npk]} {seed}"
                       f"{raw['server_e_sk'][:-64]} => x{ke2[-2 * (Npk + Nh):]} {v('credential_finalization', 'session_key')}")
            continue
        start = v("password", "blinding_factor", "client_nonce", "client_e_sk")
        yield f"{op('FinalizeRegistrationRequest')} {register} => x{record} {v('export_key')}"
        yield f"{op('GenerateKE1')} {start} => x{ke1}"
        if Nh != Nx:
            continue
        KE3 = v("credential_finalization")
        yield (f"{op('GenerateKE2')} {v('id_s', 'server_s_sk', 'server_s_pk', 'password_file', 'credential_identifier', 'oprf_seed')}"
               f" x{ke1} {v('id_u')} {masking_nonce} {v('server_e_sk')} {seed} => x{ke2} {KE3} {v('session_key')}")
        yield f"{op('client')} {start} {v('id_u', 'id_s')} x{ke2} => {KE3} {v('session_key', 'export_key')}"
        yield f"{op('ServerFinish')} {KE3} {v('session_key')} {KE3} => {v('session_key')}"

def hofmann(path):
    """The context is that of Appendix C, and the refusals are the changes that the source makes to its vectors."""
    d = json.load(open(path))
    for name, raw in d["suites"].items():
        (group, Npk, _), raw = PARTS[name.split("_")[0]], raw | d["common"]
        for k in ("blindRegistration", "blindLogin") * (group == "ristretto255"):  # given without reduction
            l = 2**252 + 27742317777372353535851937790883648493
            raw[k] = (int.from_bytes(bytes.fromhex(raw[k]), "little") % l).to_bytes(32, "little").hex()
        v = lambda *keys: " ".join("x" + raw[k] for k in keys)
        op = lambda s: f"{group}-{s} x{b'OPAQUE-POC'.hex()}"
        respond = lambda x: f"{op('CreateRegistrationResponse')} x{x} {v('serverPublicKey', 'credential_identifier', 'oprfSeed')} => "
        request, record, ke2 = raw["registrationRequest"], raw["registrationUpload"], raw["ke2"]
        start = v("password", "blindLogin", "client_nonce", "client_keyshare_seed")
        yield f"{op('CreateRegistrationRequest')} {v('password', 'blindRegistration')} => x{request} {v('blindRegistration')}"
        yield respond(request) + v("registrationResponse")
        yield (f"{op('FinalizeRegistrationRequest')} {v('password', 'blindRegistration', 'registrationResponse')} 0 0 "
               f"{v('envelope_nonce')} => x{record} {v('exportKey')}")
        yield f"{op('GenerateKE1')} {start} => {v('ke1')}"
        yield (f"{op('GenerateKE2')} 0 {v('serverPrivateKey', 'serverPublicKey')} x{record} {v('credential_identifier', 'oprfSeed', 'ke1')}"
               f" 0 {v('masking_nonce', 'server_nonce', 'server_keyshare_seed')} => {v('ke2', 'ke3', 'sessionKey')}")
        yield f"{op('client')} {start} 0 0 x{ke2} => {v('ke3', 'sessionKey', 'exportKey')}"
        yield f"{op('ServerFinish')} {v('ke3', 'sessionKey', 'ke3')} => {v('sessionKey')}"
        wrong = ["00" * 32, "ff" * 32] if Npk == 32 else ["00", "02" + "ff" * (Npk - 1), "04" + request[2:]]
        for x in wrong + [request[:-2]]:
            yield respond(x) + "fail"
        yield f"{op('acceptRecord')} x{'00' * Npk}{record[2 * Npk:]} => fail"
        yield f"{op('client')} {start} 0 0 x{ke2[:-2]}{int(ke2[-2:], 16) ^ 255:02x} => fail"

FORMATS = {"rfc9807": appendix, "opaque-ke": opaque_ke, "opaque-hofmann": hofmann}
