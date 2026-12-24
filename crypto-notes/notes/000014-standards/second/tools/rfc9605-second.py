#!/usr/bin/env python3
"""rfc9605-second.py rfc9605.txt > ../vectors/Rfc9605Second/rfc.vec: the vectors of appendix C."""
import re, sys

text = open(sys.argv[1]).read()
for case in re.findall(r"\n\n(   (?:kid|cipher_suite): .*?)(?=\n\n)", text[text.rindex("\nAppendix C."):], re.S):
    v = {k: str(int(s, 16)) if s.startswith("0x") else "x" + re.sub(r"\s", "", s)
         for k, s in re.findall(r"(\w+): ([0-9a-fx\s]+?)(?=\n   \w+:|\Z)", case)}
    line = lambda words: print(" ".join(v.get(w, w) for w in words.split()))
    if "header" in v:
        line("encode kid ctr => header")
        line("split header => kid ctr b1 header x")
    elif "enc_key" in v:
        line("subkeys key => enc_key auth_key")
        line("Encrypt cipher_suite key nonce aad pt => ct")
        line("Decrypt cipher_suite key nonce aad ct => pt")
    else:
        line("derive cipher_suite base_key kid ctr => sframe_key_label sframe_salt_label sframe_secret sframe_key "
             "sframe_salt nonce")
        line("additional cipher_suite base_key kid ctr metadata => aad")
        line("encrypt cipher_suite base_key kid ctr metadata pt => ct")
        line("client cipher_suite 3 1 kid base_key 3 metadata ct 4 metadata ct => pt pt")
