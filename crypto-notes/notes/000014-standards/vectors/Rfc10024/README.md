# Vectors for RFC 10024

The RFC has no vectors.

| Files | Origin |
|---|---|
| `text.vec` | The entries of the registry in section 7 |
| `openssl.vec` | `tools/random/Rfc10024.py 10024 0`: the client's side of handshakes with OpenSSL 3.5.9, and refusals written from the text. The server's secrets are new in each run, so a rerun gives other lines |
| `go.vec` | Computed by `go/`: the server's side of handshakes with the TLS client of Go 1.27.5 |

Terms of the sources: the documents cited (their own terms).
