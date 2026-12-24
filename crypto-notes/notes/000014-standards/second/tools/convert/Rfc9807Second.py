import json, re

BASE = {"ristretto255": "xe2f2ae0a6abc4e71a884a961c500515f58e30b6aa582dd8db6a65945e08d2d76",
        "P256": "x036b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296",
        "curve25519": "x09" + "00" * 31, "unclamped": "x09" + "00" * 31}

def appendix(path):
    """Appendix C. The vectors for Curve25519 run under both readings of the private key."""
    for text in re.split(r"^C\.\d\.\d\.  .*\n", open(path).read(), flags=re.M)[1:]:
        v = {k: "".join(s.split()) for k, s in re.findall(r"^   (\w+): (.*?)(?=^   \w+: |^C|\Z)", text, re.S | re.M)}
        x = lambda *names: " ".join("x" + v[k] if k in v else "0" for k in names)
        Ne, Npk, Nm = 2 * (32 + v["OPRF"].startswith("P256")), 2 * int(v["Npk"]), 2 * int(v["Nm"])
        group = v["Group"].split("_")[0]
        for group in [group] + ["unclamped"] * (group == "curve25519"):
            line = lambda op, *s: f"{v['OPRF'].split('-')[0]}-{group}-{op} 0 {x('Context')} {' '.join(s)}"
            ids, oprf = x("server_identity", "client_identity"), x("credential_identifier", "oprf_seed")
            keys = x("server_private_key", "server_public_key")
            draws = x("masking_nonce", "server_nonce", "server_keyshare_seed")
            yield line("sizes", "=>", *(v[k] for k in ("Nh", "Npk", "Nsk", "Nm", "Nx", "Nok")))
            yield line("DH", x("server_private_key"), BASE[group], "=>", x("server_public_key"))
            if "KE3" not in v:
                yield line("DH", x("client_private_key"), BASE[group], "=>", x("client_public_key"))
                yield line("keyshare", x("client_keyshare_seed"), "=> x" + v["KE1"][-Npk:])
                record = "x" + v["client_public_key"] + v["masking_key"] + "0" * (64 + Nm)
                yield line("fake", x("client_public_key", "masking_key"), "=>", record)
                yield line("server-login", ids, keys, record, oprf, draws, x("KE1"), "0 =>", x("KE2"))
                yield line("server-login", ids, keys, record, oprf, draws, x("KE1"), "x" + "0" * Nm, "=> fail 6")
                continue
            client = x("password"), ids, x("blind_login", "client_nonce", "client_keyshare_seed")
            yield line("oprf_key", x("oprf_seed", "credential_identifier"), "=>", x("oprf_key"))
            yield line("randomized_password", x("password", "blind_registration"),
                       "x" + v["registration_response"][:Ne], "=>", x("randomized_password"))
            yield line("auth_key", x("randomized_password", "envelope_nonce"), "=>", x("auth_key"))
            yield line("Store-again", x("randomized_password", "server_public_key"), ids, x("envelope_nonce"), "=>",
                       x("registration_upload", "export_key"))
            yield line("omitted", x("auth_key", "envelope", "server_public_key"), ids, "=>", str(int("client_identity" in v)))
            yield line("register", x("password"), ids, x("blind_registration", "envelope_nonce", "server_public_key"), oprf,
                       "=>", x("registration_request", "registration_response", "registration_upload",
                               "registration_upload", "export_key"))
            yield line("login", *client, keys, x("registration_upload"), oprf, draws, "=>",
                       x("KE1", "KE2", "KE3", "export_key", "session_key", "session_key"))
            yield line("client-backup", x("password", "randomized_password", "blind_login", "client_nonce",
                       "client_keyshare_seed"), ids, x("KE2"), "=>", x("KE3", "export_key", "session_key"))
            yield line("keys", ids, x("server_keyshare_seed"), keys, x("client_public_key", "KE1", "KE2"), "=>",
                       x("handshake_secret", "server_mac_key", "client_mac_key"))
            assert v["registration_upload"] == v["client_public_key"] + v["registration_upload"][Npk:Npk + Nm] + v["envelope"]

def opaque_ke(path):
    """As in Rfc9807.py, the nonces and seeds are cut from the strings that the source draws them from."""
    vectors = json.load(open(path))
    for oprf, group in ("ristretto255",) * 2, ("ristretto255", "curve25519"), ("P256",) * 2, ("P256", "curve25519"):
        v = vectors[f"{oprf}_TRIPLE_DH_{group}".upper()]
        x = lambda *names: " ".join("x" + v[k] for k in names)
        line = lambda op, *s: f"{oprf}-{group}-{op} 0 {x('context')} {' '.join(s)}"
        start, oprf_key = x("password", "id_s", "id_u", "blinding_factor"), x("credential_identifier", "oprf_seed")
        yield line("register", start, x("client_s_sk", "server_s_pk"), oprf_key, "=>", x(
            "registration_request", "registration_response", "registration_upload", "password_file", "export_key"))
        if len(v["session_key"]) == len(v["export_key"]):
            yield line("login", start, x("client_nonce", "client_e_sk", "server_s_sk", "server_s_pk", "password_file"), oprf_key,
                       "x" + v["masking_nonce"][:64], x("server_e_sk"), "x" + v["masking_nonce"][64:], "=>", x(
                       "credential_request", "credential_response", "credential_finalization", "export_key", "session_key", "session_key"))

FORMATS = {"rfc9807-second": appendix, "opaque-ke-second": opaque_ke}
