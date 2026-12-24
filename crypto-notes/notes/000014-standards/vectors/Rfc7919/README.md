# Vectors for RFC 7919

`text.vec` has the numbers of the text and values next to its bounds. The groups are compared with OpenSSL's by `tools/random/Rfc7919.py`. `outside/lowest.py`, which needs gmpy2, tests that each X of Appendix A is the lowest that gives a safe prime. It finds so for all five groups, and for the six of RFC 3526.

Terms of the sources: the documents cited (their own terms).
