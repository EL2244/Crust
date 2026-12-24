#!/usr/bin/env python3
"""rfc9458-second.py rfc9458.txt > ../vectors/Rfc9458Second/rfc.vec: the example of appendix A."""
import re, sys

text = open(sys.argv[1]).read()
values = re.findall(r"\n\n((?:   [0-9a-f]+\n)+)", text[text.rindex("\nAppendix A."):])
skR, config, request, skE, enc, info, enc_request, response, secret, salt, prk, key, nonce, enc_response = (
    "x" + re.sub(r"\s", "", v) for v in values)
labels = "x" + b"message/bhttp request".hex() + " x" + b"message/bhttp response".hex()
parts = f"1 32 x{config[7:71]} 2 {0x00010001} {0x00010003}"
exchange, response_nonce = f"32 1 1 {enc} {secret}", "x" + salt[len(enc):]
print(f"bhttp => {labels}\nconfig {parts} => {config}\nreadConfig {config} => {parts}\ninfo 32 1 1 1 => {info}")
print(f"encapsulateRequest {labels} 32 1 1 {config} {request} {skE} => {enc_request} {enc} {secret}")
print(f"decapsulateRequest {labels} 1 1 32 1 1 {skR} {enc_request} => {request} {enc} {secret}")
print(f"keys {exchange} {response_nonce} => {prk} {key} {nonce} x")
print(f"encapsulateResponse {exchange} {response} {response_nonce} => {enc_response}")
print(f"decapsulateResponse {exchange} {enc_response} => {response}")
