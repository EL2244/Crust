# The documents

The first tables give each document's evidence, the next the text that was read and what no outside source reaches, and the last the boundary of the library. [table.py](tools/table.py) writes all but the last from the files of the note and the records in [results](results/).

## Evidence

<!-- sizes -->

|  | Size |  |
| --- | --: | --- |
| Lines of definitions | 42,204 | without lemmas and theorems |
| Clauses | 5,536 | 2,833 defined or proved, 1,514 guidance, 950 elsewhere, 239 omitted |
| Theorems | 4,887 | named in the clause tables |
| Lines of vectors | 866,672 | summed over the documents, some of which share files; 624,110 from ACVP, CAVP and Wycheproof |
| Mutants | 196,559 | 195,194 caught, 1,365 explained |
| Documents proved equal to an outside specification | 34 | by 1,462 theorems, lemmas included |
| Documents with a second text | 71 | 15 of these share a fifth or more of their lines with the first |

<!-- end -->

The tables for ranks A to D link to the definitions, the clause table and the vectors with their origins. *Theorems* is the number of theorems named in the clause table. *Vectors* counts the distinct lines in the complete files, each a call with its expected result. Samples of these files are in the note. Under *Mutants*, the figure in brackets gives the number of mutants that are explained in `survivors.tsv` and links to the reasons.

The last three columns name the outside sources. "Text" means examples in the document itself, and a library under *Published vectors* the values kept with its tests. A remark in brackets narrows a source to a part. Specifications after "=" are proved equal. A proof that reaches only the modes under a construction does not count for the rank. The same goes for Cryptol and HACL*, which are run, often [on some operations only](references/README.md#specifications-in-other-languages).

The name of a language stands for its standard library. The Python packages are cryptography together with its collection cryptography_vectors, PyCryptodome, ecdsa, aioquic and jwcrypto. In Rust the crates are keccak, aegis, sframe, p256 with its siblings, curve25519-dalek, ed448-goldilocks, ark-vrf, akd, privacypass, frost and opaque-ke. For Go they are the modules x/crypto, CIRCL, gnark-crypto and curve25519-voi. noble is in JavaScript, Bouncy Castle in Java, Digest::SHA in Perl, and Botan and mlspp are in C++. PARI is the system for number theory, and CCTV is C2SP's collection of community test vectors. The sources and versions of these and of the other projects are given with the vectors.

<!-- documents -->

**A. Proved equal to an outside specification, and tested on published vectors and outside implementations** (34)

| Document | Clauses | Theorems | Vectors | Mutants | Published vectors | Implementations | Specifications |
| --- | --: | --: | --: | --: | --- | --- | --- |
| [FIPS 180-4](lean/Standards/Fips180.lean), SHA-1, SHA-2 | [72](lean/Standards/Fips180/clauses.tsv) | 52 | [9,520](vectors/Fips180/) | 3,700 ([3](lean/Standards/Fips180/survivors.tsv)) | text, ACVP, CAVP, RFC 6234 | Python, Digest::SHA | = [verified-garbage](references/verified-garbage/Agree/Fips180.lean), [wychelean](references/wychelean/Agree/Fips180.lean); Cryptol, HACL* |
| [FIPS 202](lean/Standards/Fips202.lean), SHA-3, SHAKE | [61](lean/Standards/Fips202/clauses.tsv) | 73 | [52,288](vectors/Fips202/) | 2,293 ([12](lean/Standards/Fips202/survivors.tsv)) | text, ACVP, CAVP, NIST's examples, XKCP, Botan, Rooterberg | Python, PyCryptodome, keccak | = [verified-garbage](references/verified-garbage/Agree/Fips202.lean), [SymCrypt](references/symcrypt/Agree/Fips202.lean), [wychelean](references/wychelean/Agree/Fips202.lean); Cryptol, HACL* |
| [RFC 9861](lean/Standards/Rfc9861.lean), TurboSHAKE, KangarooTwelve | [27](lean/Standards/Rfc9861/clauses.tsv) | 53 | [3,738](vectors/Rfc9861/) | 1,722 ([6](lean/Standards/Rfc9861/survivors.tsv)) | text, noble-hashes (KT128), the VDAF draft (TurboSHAKE128) | PyCryptodome, noble | = [wychelean](references/wychelean/Agree/Rfc9861.lean) (TurboSHAKE) |
| [RFC 7693](lean/Standards/Rfc7693.lean), BLAKE2 | [27](lean/Standards/Rfc7693/clauses.tsv) | 26 | [2,307](vectors/Rfc7693/) | 1,871 ([8](lean/Standards/Rfc7693/survivors.tsv)) | text, cryptography_vectors, BLAKE2/BLAKE2, Botan, OpenSSL | Python, x/crypto, the RFC's code | = [verified-garbage](references/verified-garbage/Agree/Rfc7693.lean); Cryptol, HACL* |
| [FIPS 198-1](lean/Standards/Fips198.lean), HMAC | [13](lean/Standards/Fips198/clauses.tsv) | 14 | [14,389](vectors/Fips198/) | 423 ([4](lean/Standards/Fips198/survivors.tsv)) | ACVP, Wycheproof, RFC 2202, RFC 4231 | Python | = [verified-garbage](references/verified-garbage/Agree/Fips198.lean); Cryptol, HACL* |
| [RFC 2104](lean/Standards/Rfc2104.lean), HMAC | [7](lean/Standards/Rfc2104/clauses.tsv) | 10 | [14,525](vectors/Rfc2104/) | 233 | text, ACVP, Wycheproof, RFC 2202, RFC 4231 | Python | = [verified-garbage](references/verified-garbage/Agree/Rfc2104.lean); Cryptol, HACL* |
| [RFC 5869](lean/Standards/Rfc5869.lean), HKDF | [24](lean/Standards/Rfc5869/clauses.tsv) | 7 | [6,411](vectors/Rfc5869/) | 194 ([2](lean/Standards/Rfc5869/survivors.tsv)) | text, ACVP, Wycheproof | OpenSSL | = [verified-garbage](references/verified-garbage/Agree/Rfc5869.lean); Cryptol, HACL* |
| [SP 800-132](lean/Standards/Sp800132.lean), PBKDF | [24](lean/Standards/Sp800132/clauses.tsv) | 14 | [268](vectors/Sp800132/) | 1,014 ([1](lean/Standards/Sp800132/survivors.tsv)) | ACVP, Wycheproof | Python | = [verified-garbage](references/verified-garbage/Agree/Sp800132.lean) |
| [RFC 8018](lean/Standards/Rfc8018.lean), PKCS #5 | [44](lean/Standards/Rfc8018/clauses.tsv) | 36 | [2,283](vectors/Rfc8018/) | 2,278 ([1](lean/Standards/Rfc8018/survivors.tsv)) | ACVP, Wycheproof, RFC 6070, RFC 9879 | OpenSSL, PyCryptodome | = [verified-garbage](references/verified-garbage/Agree/Rfc8018.lean) (PBKDF2, HMAC, AES-CBC) |
| [RFC 7914](lean/Standards/Rfc7914.lean), scrypt | [18](lean/Standards/Rfc7914/clauses.tsv) | 17 | [688](vectors/Rfc7914/) | 1,092 ([6](lean/Standards/Rfc7914/survivors.tsv)) | text, Botan, scrypt-js, Rooterberg | OpenSSL, PyCryptodome | = [verified-garbage](references/verified-garbage/Agree/Rfc7914.lean); Cryptol |
| [RFC 9106](lean/Standards/Rfc9106.lean), Argon2 | [48](lean/Standards/Rfc9106/clauses.tsv) | 46 | [777](vectors/Rfc9106/) | 3,355 ([5](lean/Standards/Rfc9106/survivors.tsv)) | text, cryptography_vectors, phc-winner-argon2, Botan, OpenSSL | x/crypto, cryptography | = [verified-garbage](references/verified-garbage/Agree/Rfc9106.lean) |
| [FIPS 197](lean/Standards/Fips197.lean), AES | [97](lean/Standards/Fips197/clauses.tsv) | 63 | [7,094](vectors/Fips197/) | 1,505 ([7](lean/Standards/Fips197/survivors.tsv)) | text, ACVP, CAVP | OpenSSL, cryptography | = [verified-garbage](references/verified-garbage/Agree/Fips197.lean), [SymCrypt](references/symcrypt/Agree/Fips197.lean), [wychelean](references/wychelean/Agree/Fips197.lean); Cryptol, HACL* |
| [SP 800-38A](lean/Standards/Sp80038a.lean), ECB, CBC, CFB, OFB, CTR | [82](lean/Standards/Sp80038a/clauses.tsv) | 76 | [30,666](vectors/Sp80038a/) | 2,000 ([6](lean/Standards/Sp80038a/survivors.tsv)) | text, ACVP, CAVP, Wycheproof | OpenSSL, cryptography, PyCryptodome | = [verified-garbage](references/verified-garbage/Agree/Sp80038a.lean); Cryptol, HACL* |
| [SP 800-38B](lean/Standards/Sp80038b.lean), CMAC | [26](lean/Standards/Sp80038b/clauses.tsv) | 25 | [1,854](vectors/Sp80038b/) | 440 ([1](lean/Standards/Sp80038b/survivors.tsv)) | text, ACVP, Wycheproof | cryptography, PyCryptodome | = [verified-garbage](references/verified-garbage/Agree/Sp80038b.lean); Cryptol |
| [RFC 4493](lean/Standards/Rfc4493.lean), AES-CMAC | [18](lean/Standards/Rfc4493/clauses.tsv) | 11 | [1,573](vectors/Rfc4493/) | 453 ([4](lean/Standards/Rfc4493/survivors.tsv)) | text, ACVP, CAVP, Wycheproof, Rooterberg, Botan, LibTomCrypt | cryptography | = [verified-garbage](references/verified-garbage/Agree/Rfc4493.lean); Cryptol |
| [SP 800-38C](lean/Standards/Sp80038c.lean), CCM | [37](lean/Standards/Sp80038c/clauses.tsv) | 47 | [21,939](vectors/Sp80038c/) | 2,238 ([22](lean/Standards/Sp80038c/survivors.tsv)) | text, ACVP, CAVP, Wycheproof | cryptography, PyCryptodome | = [verified-garbage](references/verified-garbage/Agree/Sp80038c.lean) |
| [SP 800-38D](lean/Standards/Sp80038d.lean), GCM, GMAC | [51](lean/Standards/Sp80038d/clauses.tsv) | 37 | [84,074](vectors/Sp80038d/) | 1,895 ([12](lean/Standards/Sp80038d/survivors.tsv)) | ACVP, CAVP, Wycheproof | cryptography | = [verified-garbage](references/verified-garbage/Agree/Sp80038d.lean); Cryptol |
| [RFC 5116](lean/Standards/Rfc5116.lean), the AEAD interface, AES-GCM, AES-CCM | [32](lean/Standards/Rfc5116/clauses.tsv) | 38 | [15,976](vectors/Rfc5116/) | 1,262 ([2](lean/Standards/Rfc5116/survivors.tsv)) | ACVP, CAVP, Wycheproof | cryptography | = [verified-garbage](references/verified-garbage/Agree/Rfc5116.lean) (the four algorithms); Cryptol |
| [RFC 5297](lean/Standards/Rfc5297.lean), AES-SIV | [36](lean/Standards/Rfc5297/clauses.tsv) | 26 | [4,639](vectors/Rfc5297/) | 2,264 ([10](lean/Standards/Rfc5297/survivors.tsv)) | text, Wycheproof, Rooterberg, OpenSSL, Botan | cryptography, PyCryptodome | = [verified-garbage](references/verified-garbage/Agree/Rfc5297.lean); Cryptol |
| [RFC 7253](lean/Standards/Rfc7253.lean), OCB | [16](lean/Standards/Rfc7253/clauses.tsv) | 22 | [2,591](vectors/Rfc7253/) | 1,795 ([1](lean/Standards/Rfc7253/survivors.tsv)) | text, Rooterberg, OpenSSL, go-crypto | cryptography, PyCryptodome | = [verified-garbage](references/verified-garbage/Agree/Rfc7253.lean) |
| [RFC 8439](lean/Standards/Rfc8439.lean), ChaCha20, Poly1305 | [37](lean/Standards/Rfc8439/clauses.tsv) | 41 | [1,259](vectors/Rfc8439/) | 1,528 ([10](lean/Standards/Rfc8439/survivors.tsv)) | text, Wycheproof, BoringSSL, OpenSSL | cryptography, PyCryptodome | = [verified-garbage](references/verified-garbage/Agree/Rfc8439.lean), [wychelean](references/wychelean/Agree/Rfc8439.lean); Cryptol, HACL* |
| [RFC 8452](lean/Standards/Rfc8452.lean), AES-GCM-SIV | [19](lean/Standards/Rfc8452/clauses.tsv) | 30 | [1,796](vectors/Rfc8452/) | 1,381 ([2](lean/Standards/Rfc8452/survivors.tsv)) | text, ACVP, Wycheproof, Rooterberg, BoringSSL, Botan | cryptography | = [verified-garbage](references/verified-garbage/Agree/Rfc8452.lean); Cryptol |
| [SP 800-186](lean/Standards/Sp800186.lean), elliptic curves | [124](lean/Standards/Sp800186/clauses.tsv) | 215 | [2,351](vectors/Sp800186/) | 7,485 ([98](lean/Standards/Sp800186/survivors.tsv)) | text, ACVP, CAVP, Wycheproof, BoringSSL, Botan | cryptography, Bouncy Castle | = [verified-garbage](references/verified-garbage/Agree/Sp800186.lean) (Weierstrass curves over prime fields); Cryptol, HACL* |
| [SEC 1](lean/Standards/Sec1.lean), ECDH, ECMQV, ECDSA, ECIES | [141](lean/Standards/Sec1/clauses.tsv) | 143 | [48,955](vectors/Sec1/) | 7,520 ([93](lean/Standards/Sec1/survivors.tsv)) | ACVP, CAVP, Wycheproof, BoringSSL, Botan | OpenSSL, Bouncy Castle | = [verified-garbage](references/verified-garbage/Agree/Sec1.lean) (ECDH and ECDSA over prime fields); Cryptol, HACL* |
| [FIPS 186-5](lean/Standards/Fips186.lean), RSA, ECDSA, EdDSA, primes | [94](lean/Standards/Fips186/clauses.tsv) | 235 | [44,152](vectors/Fips186/) | 7,770 ([144](lean/Standards/Fips186/survivors.tsv)) | ACVP, CAVP, Wycheproof, CCTV, BoringSSL, Botan | cryptography, PyCryptodome | = [verified-garbage](references/verified-garbage/Agree/Fips186.lean) (ECDSA, EdDSA, RSA with probable primes); Cryptol, HACL* |
| [RFC 6979](lean/Standards/Rfc6979.lean), deterministic DSA and ECDSA | [49](lean/Standards/Rfc6979/clauses.tsv) | 59 | [3,783](vectors/Rfc6979/) | 1,836 ([4](lean/Standards/Rfc6979/survivors.tsv)) | text, ACVP, CAVP, CCTV | cryptography, PyCryptodome, ecdsa, the RFC's code | = [verified-garbage](references/verified-garbage/Agree/Rfc6979.lean) (ECDSA over prime fields); Cryptol, HACL* |
| [RFC 7748](lean/Standards/Rfc7748.lean), X25519, X448 | [20](lean/Standards/Rfc7748/clauses.tsv) | 62 | [3,422](vectors/Rfc7748/) | 1,505 ([13](lean/Standards/Rfc7748/survivors.tsv)) | text, ACVP, Wycheproof | cryptography, PARI | = [verified-garbage](references/verified-garbage/Agree/Rfc7748.lean), [wychelean](references/wychelean/Agree/Rfc7748.lean); Cryptol, HACL* |
| [RFC 8032](lean/Standards/Rfc8032.lean), Ed25519, Ed448 | [49](lean/Standards/Rfc8032/clauses.tsv) | 122 | [13,136](vectors/Rfc8032/) | 3,183 ([18](lean/Standards/Rfc8032/survivors.tsv)) | text, ACVP, Wycheproof, CCTV | cryptography, PyCryptodome, the RFC's code | = [verified-garbage](references/verified-garbage/Agree/Rfc8032/) (two of the five schemes); HACL* |
| [RFC 8017](lean/Standards/Rfc8017.lean), PKCS #1 | [58](lean/Standards/Rfc8017/clauses.tsv) | 98 | [22,016](vectors/Rfc8017/) | 3,235 ([20](lean/Standards/Rfc8017/survivors.tsv)) | ACVP, CAVP, Wycheproof, RSA Laboratories, BoringSSL | OpenSSL, PyCryptodome | = [verified-garbage](references/verified-garbage/Agree/Rfc8017.lean) (two primes); Cryptol, HACL* |
| [SP 800-56A Rev. 3](lean/Standards/Sp80056a.lean), Diffie-Hellman and MQV schemes | [179](lean/Standards/Sp80056a/clauses.tsv) | 114 | [19,499](vectors/Sp80056a/) | 3,968 ([18](lean/Standards/Sp80056a/survivors.tsv)) | ACVP, CAVP, Wycheproof | OpenSSL, Bouncy Castle | = [verified-garbage](references/verified-garbage/Agree/Sp80056a/) (Diffie-Hellman); Cryptol, HACL* |
| [RFC 3526](lean/Standards/Rfc3526.lean), MODP groups | [13](lean/Standards/Rfc3526/clauses.tsv) | 37 | [18](vectors/Rfc3526/) | 659 | text, cryptography_vectors | OpenSSL | = [verified-garbage](references/verified-garbage/Agree/Rfc3526.lean) |
| [RFC 7919](lean/Standards/Rfc7919.lean), FFDHE groups | [35](lean/Standards/Rfc7919/clauses.tsv) | 33 | [91](vectors/Rfc7919/) | 1,378 ([2](lean/Standards/Rfc7919/survivors.tsv)) | text | OpenSSL | = [verified-garbage](references/verified-garbage/Agree/Rfc7919.lean); HACL* |
| [FIPS 203](lean/Standards/Fips203.lean), ML-KEM | [107](lean/Standards/Fips203/clauses.tsv) | 87 | [9,796](vectors/Fips203/) | 4,295 ([17](lean/Standards/Fips203/survivors.tsv)) | ACVP, Wycheproof, CCTV, cryptography_vectors | cryptography | = [verified-garbage](references/verified-garbage/Agree/Fips203.lean), [SymCrypt](references/symcrypt/Agree/Fips203.lean), [wychelean](references/wychelean/Agree/Fips203.lean); Cryptol |
| [FIPS 204](lean/Standards/Fips204.lean), ML-DSA | [103](lean/Standards/Fips204/clauses.tsv) | 167 | [3,907](vectors/Fips204/) | 6,849 ([55](lean/Standards/Fips204/survivors.tsv)) | ACVP, Wycheproof, cryptography_vectors, CCTV, BoringSSL | cryptography | = [verified-garbage](references/verified-garbage/Agree/Fips204.lean), [wychelean](references/wychelean/Agree/Fips204.lean) (without pre-hashing); Cryptol |

**B. Tested on published vectors and outside implementations** (38)

| Document | Clauses | Theorems | Vectors | Mutants | Published vectors | Implementations | Specifications |
| --- | --: | --: | --: | --: | --- | --- | --- |
| [SP 800-185](lean/Standards/Sp800185.lean), cSHAKE, KMAC, TupleHash, ParallelHash | [47](lean/Standards/Sp800185/clauses.tsv) | 86 | [3,749](vectors/Sp800185/) | 2,563 ([8](lean/Standards/Sp800185/survivors.tsv)) | ACVP, Wycheproof, NIST's examples, Botan, Rooterberg | OpenSSL, PyCryptodome, noble |  |
| [SP 800-108 Rev. 1](lean/Standards/Sp800108.lean), key derivation from PRFs | [27](lean/Standards/Sp800108/clauses.tsv) | 30 | [28,034](vectors/Sp800108/) | 1,185 ([3](lean/Standards/Sp800108/survivors.tsv)) | ACVP, CAVP, Botan, OpenSSL | OpenSSL, cryptography, PyCryptodome |  |
| [SP 800-56C Rev. 2](lean/Standards/Sp80056c.lean), key derivation in key establishment | [30](lean/Standards/Sp80056c/clauses.tsv) | 30 | [10,041](vectors/Sp80056c/) | 1,223 ([4](lean/Standards/Sp80056c/survivors.tsv)) | ACVP, Wycheproof | OpenSSL, cryptography |  |
| [SP 800-135 Rev. 1](lean/Standards/Sp800135.lean), key derivation of IKE, TLS 1.2, SSH, SRTP, SNMP, TPM | [25](lean/Standards/Sp800135/clauses.tsv) | 54 | [32,688](vectors/Sp800135/) | 3,195 ([6](lean/Standards/Sp800135/survivors.tsv)) | ACVP, CAVP, examples in the RFCs, NSS, OpenSSL, Botan | OpenSSL |  |
| [Addendum to SP 800-38A](lean/Standards/Sp80038aAdd.lean), ciphertext stealing | [13](lean/Standards/Sp80038aAdd/clauses.tsv) | 20 | [13,336](vectors/Sp80038aAdd/) | 899 ([1](lean/Standards/Sp80038aAdd/survivors.tsv)) | ACVP, RFC 3962 | OpenSSL | [verified-garbage](references/verified-garbage/Agree/Sp80038aAdd.lean) (the modes under it) |
| [SP 800-38F](lean/Standards/Sp80038f.lean), KW, KWP | [50](lean/Standards/Sp80038f/clauses.tsv) | 35 | [18,027](vectors/Sp80038f/) | 1,175 ([42](lean/Standards/Sp80038f/survivors.tsv)) | ACVP, CAVP, Wycheproof, Botan | OpenSSL, cryptography | Cryptol |
| [RFC 3394](lean/Standards/Rfc3394.lean), AES key wrap | [22](lean/Standards/Rfc3394/clauses.tsv) | 9 | [9,152](vectors/Rfc3394/) | 1,055 ([17](lean/Standards/Rfc3394/survivors.tsv)) | text, ACVP, CAVP, Wycheproof | OpenSSL, cryptography | Cryptol |
| [RFC 5649](lean/Standards/Rfc5649.lean), AES key wrap with padding | [16](lean/Standards/Rfc5649/clauses.tsv) | 15 | [4,982](vectors/Rfc5649/) | 569 ([8](lean/Standards/Rfc5649/survivors.tsv)) | text, ACVP, CAVP, Wycheproof | OpenSSL, cryptography | Cryptol |
| [SP 800-38G](lean/Standards/Sp80038g.lean), FF1, FF3 | [33](lean/Standards/Sp80038g/clauses.tsv) | 43 | [60,701](vectors/Sp80038g/) | 2,435 ([8](lean/Standards/Sp80038g/survivors.tsv)) | ACVP (FF1), Wycheproof (FF1), NIST's examples | Bouncy Castle |  |
| [SP 800-232](lean/Standards/Sp800232.lean), Ascon | [142](lean/Standards/Sp800232/clauses.tsv) | 63 | [9,232](vectors/Sp800232/) | 3,210 ([8](lean/Standards/Sp800232/survivors.tsv)) | ACVP, Wycheproof, ascon-c, OpenSSL | Zig, Bouncy Castle |  |
| [RFC 10032](lean/Standards/Rfc10032.lean), AEGIS | [115](lean/Standards/Rfc10032/clauses.tsv) | 66 | [2,546](vectors/Rfc10032/) | 4,956 ([17](lean/Standards/Rfc10032/survivors.tsv)) | text, Wycheproof, libsodium (AEGIS-128L, AEGIS-256) | aegis, Zig | Cryptol |
| [SP 800-90A Rev. 1](lean/Standards/Sp80090a.lean), DRBGs | [139](lean/Standards/Sp80090a/clauses.tsv) | 97 | [22,678](vectors/Sp80090a/) | 4,145 ([23](lean/Standards/Sp80090a/survivors.tsv)) | ACVP, CAVP, BoringSSL | OpenSSL | Cryptol, HACL* |
| [SP 800-56B Rev. 2](lean/Standards/Sp80056b.lean), RSA key establishment | [147](lean/Standards/Sp80056b/clauses.tsv) | 137 | [10,369](vectors/Sp80056b/) | 4,329 ([90](lean/Standards/Sp80056b/survivors.tsv)) | ACVP, Wycheproof, RSA Laboratories | OpenSSL, cryptography, PyCryptodome |  |
| [FIPS 205](lean/Standards/Fips205.lean), SLH-DSA | [98](lean/Standards/Fips205/clauses.tsv) | 106 | [3,520](vectors/Fips205/) | 5,273 ([21](lean/Standards/Fips205/survivors.tsv)) | ACVP, BoringSSL, Botan | CIRCL |  |
| [RFC 8391](lean/Standards/Rfc8391.lean), XMSS | [97](lean/Standards/Rfc8391/clauses.tsv) | 121 | [692](vectors/Rfc8391/) | 4,442 ([32](lean/Standards/Rfc8391/survivors.tsv)) | RFC 9802 (two signatures), Botan, liboqs | Bouncy Castle, Botan | Cryptol |
| [RFC 8554](lean/Standards/Rfc8554.lean), LMS, HSS | [67](lean/Standards/Rfc8554/clauses.tsv) | 81 | [262](vectors/Rfc8554/) | 3,450 ([29](lean/Standards/Rfc8554/survivors.tsv)) | text, Botan, liboqs, TF-PSA-Crypto | Bouncy Castle, OpenJDK |  |
| [RFC 9858](lean/Standards/Rfc9858.lean), more parameter sets for LMS | [40](lean/Standards/Rfc9858/clauses.tsv) | 6 | [302](vectors/Rfc9858/) | 345 ([4](lean/Standards/Rfc9858/survivors.tsv)) | text, ACVP | Bouncy Castle |  |
| [RFC 9180](lean/Standards/Rfc9180.lean), HPKE | [153](lean/Standards/Rfc9180/clauses.tsv) | 87 | [79,968](vectors/Rfc9180/) | 2,101 ([44](lean/Standards/Rfc9180/survivors.tsv)) | text, the CFRG's file, Wycheproof (X25519), Botan (P-384), BoringSSL | Go, cryptography, PyCryptodome | HACL* |
| [RFC 9380](lean/Standards/Rfc9380.lean), hashing to curves | [142](lean/Standards/Rfc9380/clauses.tsv) | 192 | [2,525](vectors/Rfc9380/) | 8,318 ([139](lean/Standards/Rfc9380/survivors.tsv)) | text, Wycheproof (BLS12-381 G2), Botan, besu-native, execution-specs, bls12_381, Constantine, noble-curves, Monocypher | CIRCL, gnark-crypto, curve25519-dalek, ed448-goldilocks, p256 |  |
| [RFC 9496](lean/Standards/Rfc9496.lean), ristretto255, decaf448 | [38](lean/Standards/Rfc9496/clauses.tsv) | 54 | [603](vectors/Rfc9496/) | 1,480 ([12](lean/Standards/Rfc9496/survivors.tsv)) | text, CIRCL, curve25519-voi, fastcrypto, libsodium | curve25519-dalek, ed448-goldilocks |  |
| [RFC 9497](lean/Standards/Rfc9497.lean), OPRFs | [108](lean/Standards/Rfc9497/clauses.tsv) | 81 | [655](vectors/Rfc9497/) | 1,586 ([1](lean/Standards/Rfc9497/survivors.tsv)) | text, swift-crypto (wrong proofs), libsodium (HashToGroup) | noble |  |
| [RFC 9474](lean/Standards/Rfc9474.lean), blind RSA | [30](lean/Standards/Rfc9474/clauses.tsv) | 20 | [500](vectors/Rfc9474/) | 442 ([5](lean/Standards/Rfc9474/survivors.tsv)) | text, Wycheproof (verification), privacypass (one variant) | CIRCL |  |
| [RFC 9591](lean/Standards/Rfc9591.lean), FROST | [52](lean/Standards/Rfc9591/clauses.tsv) | 65 | [2,949](vectors/Rfc9591/) | 1,581 ([4](lean/Standards/Rfc9591/survivors.tsv)) | text, ZcashFoundation/frost, CCTV (Ed25519) | noble |  |
| [RFC 9846](lean/Standards/Rfc9846.lean), TLS 1.3 | [147](lean/Standards/Rfc9846/clauses.tsv) | 77 | [8,601](vectors/Rfc9846/) | 4,616 ([26](lean/Standards/Rfc9846/survivors.tsv)) | RFC 8448, ACVP, captured connections, Botan, OpenSSL, Mbed TLS (exporters), TLS-Attacker (CCM) | OpenSSL |  |
| [RFC 9001](lean/Standards/Rfc9001.lean), QUIC packet protection | [86](lean/Standards/Rfc9001/clauses.tsv) | 39 | [1,385](vectors/Rfc9001/) | 882 ([6](lean/Standards/Rfc9001/survivors.tsv)) | text, captured connections | aioquic |  |
| [RFC 9420](lean/Standards/Rfc9420.lean), MLS | [172](lean/Standards/Rfc9420/clauses.tsv) | 192 | [22,988](vectors/Rfc9420/) | 3,709 ([20](lean/Standards/Rfc9420/survivors.tsv)) | the working group's files | mlspp |  |
| [RFC 9605](lean/Standards/Rfc9605.lean), SFrame | [70](lean/Standards/Rfc9605/clauses.tsv) | 57 | [1,342](vectors/Rfc9605/) | 1,233 ([2](lean/Standards/Rfc9605/survivors.tsv)) | text, RFC 10079 | sframe |  |
| [RFC 4648](lean/Standards/Rfc4648.lean), base16, base32, base64 | [28](lean/Standards/Rfc4648/clauses.tsv) | 13 | [62](vectors/Rfc4648/) | 147 | text | Python |  |
| [RFC 7515](lean/Standards/Rfc7515.lean), JWS | [81](lean/Standards/Rfc7515/clauses.tsv) | 46 | [521](vectors/Rfc7515/) | 587 | text, Wycheproof | jwcrypto |  |
| [RFC 7516](lean/Standards/Rfc7516.lean), JWE | [93](lean/Standards/Rfc7516/clauses.tsv) | 15 | [258](vectors/Rfc7516/) | 542 ([6](lean/Standards/Rfc7516/survivors.tsv)) | text, Wycheproof | jwcrypto |  |
| [RFC 7518](lean/Standards/Rfc7518.lean), JWA | [113](lean/Standards/Rfc7518/clauses.tsv) | 42 | [3,908](vectors/Rfc7518/) | 3,543 ([2](lean/Standards/Rfc7518/survivors.tsv)) | text, Wycheproof | jwcrypto |  |
| [RFC 8037](lean/Standards/Rfc8037.lean), X25519, X448, EdDSA in JOSE | [22](lean/Standards/Rfc8037/clauses.tsv) | 13 | [1,363](vectors/Rfc8037/) | 200 | text, Wycheproof | jwcrypto |  |
| [X.690](lean/Standards/X690.lean), DER | [265](lean/Standards/X690/clauses.tsv) | 32 | [215](vectors/X690/) | 866 ([9](lean/Standards/X690/survivors.tsv)) | text | PyCryptodome, cryptography |  |
| [RFC 5480](lean/Standards/Rfc5480.lean), elliptic curve keys in X.509 | [17](lean/Standards/Rfc5480/clauses.tsv) | 18 | [4,735](vectors/Rfc5480/) | 821 | Wycheproof, cryptography_vectors, pkilint, ZLint | OpenSSL, cryptography |  |
| [RFC 8410](lean/Standards/Rfc8410.lean), EdDSA, X25519, X448 in X.509 | [19](lean/Standards/Rfc8410/clauses.tsv) | 11 | [1,360](vectors/Rfc8410/) | 206 ([2](lean/Standards/Rfc8410/survivors.tsv)) | text, Wycheproof, pkilint, BoringSSL | Bouncy Castle, cryptography |  |
| [RFC 9881](lean/Standards/Rfc9881.lean), ML-DSA in X.509 | [40](lean/Standards/Rfc9881/clauses.tsv) | 20 | [1,918](vectors/Rfc9881/) | 474 ([4](lean/Standards/Rfc9881/survivors.tsv)) | text, ACVP, Wycheproof, IETF Hackathon, pkilint, ZLint, BoringSSL | Bouncy Castle, cryptography |  |
| [RFC 9909](lean/Standards/Rfc9909.lean), SLH-DSA in X.509 | [21](lean/Standards/Rfc9909/clauses.tsv) | 12 | [1,795](vectors/Rfc9909/) | 543 ([4](lean/Standards/Rfc9909/survivors.tsv)) | text, IETF Hackathon, pkilint, BoringSSL | Bouncy Castle |  |
| [RFC 9935](lean/Standards/Rfc9935.lean), ML-KEM in X.509 | [35](lean/Standards/Rfc9935/clauses.tsv) | 14 | [476](vectors/Rfc9935/) | 358 | text, IETF Hackathon, pkilint, BoringSSL | Bouncy Castle, cryptography |  |

**C. One kind of outside source, or sources that reach a part** (13)

| Document | Clauses | Theorems | Vectors | Mutants | Published vectors | Implementations | Specifications |
| --- | --: | --: | --: | --: | --- | --- | --- |
| [SP 800-38E](lean/Standards/Sp80038e.lean), XTS-AES, lengths and ordering only | [6](lean/Standards/Sp80038e/clauses.tsv) | 5 | [41](vectors/Sp80038e/) | 227 |  | OpenSSL (lengths) |  |
| [RFC 8645](lean/Standards/Rfc8645.lean), re-keying | [50](lean/Standards/Rfc8645/clauses.tsv) | 85 | [28,312](vectors/Rfc8645/) | 9,043 ([7](lean/Standards/Rfc8645/survivors.tsv)) | text, ACVP (GCM), CAVP (GCM), Wycheproof (GCM) |  | [verified-garbage](references/verified-garbage/Agree/Rfc8645.lean) (the modes under it) |
| [SP 800-90B](lean/Standards/Sp80090b.lean), entropy sources | [94](lean/Standards/Sp80090b/clauses.tsv) | 49 | [1,397](vectors/Sp80090b/) | 1,626 ([6](lean/Standards/Sp80090b/survivors.tsv)) | ACVP (conditioning), SP800-90B_EntropyAssessment (initial estimate), jitterentropy-library (health tests), wolfSSL (cutoffs) |  |  |
| [SP 800-208](lean/Standards/Sp800208.lean), stateful hash-based signatures | [74](lean/Standards/Sp800208/clauses.tsv) | 54 | [610](vectors/Sp800208/) | 1,870 ([20](lean/Standards/Sp800208/survivors.tsv)) | ACVP (LMS), RFC 9802 (two signatures), Botan (XMSS), liboqs (XMSS) | Bouncy Castle (in part) |  |
| [SP 800-227](lean/Standards/Sp800227.lean), use of KEMs | [76](lean/Standards/Sp800227/clauses.tsv) | 57 | [932](vectors/Sp800227/) | 6,020 | ACVP (three KEMs, MACs, Equation 15), BoringSSL (a composite KEM) | cryptography (two KEMs, MACs) |  |
| [RFC 9381](lean/Standards/Rfc9381.lean), VRFs | [57](lean/Standards/Rfc9381/clauses.tsv) | 62 | [855](vectors/Rfc9381/) | 1,012 ([5](lean/Standards/Rfc9381/survivors.tsv)) | text, ark-vrf (one suite), akd (one suite), cardano-base (one suite) | curve25519-voi (one suite) |  |
| [RFC 9578](lean/Standards/Rfc9578.lean), Privacy Pass issuance | [36](lean/Standards/Rfc9578/clauses.tsv) | 22 | [460](vectors/Rfc9578/) | 531 ([1](lean/Standards/Rfc9578/survivors.tsv)) | text, privacypass, pat-go, privacypass-ts | noble (the VOPRF) |  |
| [RFC 9382](lean/Standards/Rfc9382.lean), SPAKE2 | [17](lean/Standards/Rfc9382/clauses.tsv) | 53 | [129](vectors/Rfc9382/) | 1,686 ([5](lean/Standards/Rfc9382/survivors.tsv)) | text, krb5 (shares and K), connectedhomeip (points, confirmation keys) |  |  |
| [RFC 9383](lean/Standards/Rfc9383.lean), SPAKE2+ | [22](lean/Standards/Rfc9383/clauses.tsv) | 26 | [242](vectors/Rfc9383/) | 1,200 | text, Botan, connectedhomeip, matter.js |  |  |
| [RFC 9807](lean/Standards/Rfc9807.lean), OPAQUE | [120](lean/Standards/Rfc9807/clauses.tsv) | 65 | [287](vectors/Rfc9807/) | 1,797 ([39](lean/Standards/Rfc9807/survivors.tsv)) | text, opaque-ke, hofmann-elimination |  |  |
| [RFC 7664](lean/Standards/Rfc7664.lean), Dragonfly | [21](lean/Standards/Rfc7664/clauses.tsv) | 52 | [65](vectors/Rfc7664/) | 1,014 ([10](lean/Standards/Rfc7664/survivors.tsv)) | RFC 8492, hostap |  |  |
| [RFC 10024](lean/Standards/Rfc10024.lean), hybrid groups for TLS 1.3 | [17](lean/Standards/Rfc10024/clauses.tsv) | 9 | [58](vectors/Rfc10024/) | 194 |  | OpenSSL, Go |  |
| [RFC 9458](lean/Standards/Rfc9458.lean), Oblivious HTTP | [58](lean/Standards/Rfc9458/clauses.tsv) | 28 | [76](vectors/Rfc9458/) | 873 ([7](lean/Standards/Rfc9458/survivors.tsv)) | text, QUICHE |  |  |

**D. No outside source for the document's own constructions; the vectors are written from the text or exercise borrowed functions** (3)

| Document | Clauses | Theorems | Vectors | Mutants | Published vectors | Implementations | Specifications |
| --- | --: | --: | --: | --: | --- | --- | --- |
| [SP 800-90C](lean/Standards/Sp80090c.lean), RBG constructions | [202](lean/Standards/Sp80090c/clauses.tsv) | 44 | [192](vectors/Sp80090c/) | 1,839 ([7](lean/Standards/Sp80090c/survivors.tsv)) |  |  |  |
| [SP 800-133 Rev. 2](lean/Standards/Sp800133.lean), key generation | [46](lean/Standards/Sp800133/clauses.tsv) | 32 | [12,577](vectors/Sp800133/) | 417 ([7](lean/Standards/Sp800133/survivors.tsv)) |  |  |  |
| [RFC 8937](lean/Standards/Rfc8937.lean), randomness wrapper | [12](lean/Standards/Rfc8937/clauses.tsv) | 9 | [220](vectors/Rfc8937/) | 369 |  |  |  |

<!-- end -->

## Texts and gaps

The RFCs were compared with the RFC Editor's files; NIST's publications were read as text extracted from PDF files or, for SP 800-232, in a retyping, and were then compared with the printed pages. [texts.tsv](results/texts.tsv) has the address of each copy. The copies fall into the following kinds.

- *RFC text*: a copy with the same words as the RFC Editor's text file, whose SHA-256 heads the document's `outline.tsv`.
- *Web page, compared*: a copy that had lost references or exponents. Each difference from the RFC Editor's file that could touch a definition was compared with the Lean.
- *PDF text*: text extracted from the PDF file, which loses the figures and often exponents, ceilings and root signs. These were restored from the context, from vectors and from the retyping below. *Compared* means that the formulas and figures were checked against the printed pages.
- *Retyping*: [a third party's rendering](https://tex2e.github.io/nist-translator/) of NIST's publications, with formulas in LaTeX.

*Errata* gives the month of the list that was read, which for NIST is the publication's page with its notes on corrections. For RFCs it is the RFC Editor's list as [a third party's repository](https://github.com/tex2e/rfc-translater) stores it. The errata reports that were rejected are from the IETF's copy of March 2026, which has the same text for the entries that both hold. *No list* means that none was read, whether or not one exists. Some NIST pages point to a *spreadsheet* of corrections. *In extracts* means that all of a list was read in excerpts from it, not in the original. Verified errata that touch a computation are applied. The clause tables name the errata that bear on a reading. A later RFC that updates a document is followed only where the clause table names it.

A [second text](second/README.md) is *alike* if at least a fifth of its lines of code also appear in the first. The rest are in an *other form*, as when loops are replaced by closed formulas or relations. Some cover a part of the document, as their clause tables show.

The last column names the main gaps, with more in the READMEs next to the vectors. Limits on lengths and refusals that are tested only against the text are common to all documents and usually not repeated.

<!-- texts -->

| Document | Edition | Copy | Errata | Second text | No outside vector or implementation for |
| --- | --- | --- | --- | --- | --- |
| FIPS 180-4 | August 2015 | PDF text, compared | 2026-03 |  | SHA-512/t for other t than 224 and 256 |
| FIPS 202 | August 2015 | PDF text, compared | 2026-05 |  | more than 12 + 2l rounds; sponges of width below 200 |
| SP 800-185 | December 2016 | PDF text, compared | 2026-03 | [alike](second/lean/Standards/Sp800185Second.lean) | most strings that end within a byte; Appendix B |
| RFC 9861 | October 2025 | RFC text | 2026-12 | [alike](second/lean/Standards/Rfc9861Second.lean) |  |
| RFC 7693 | November 2015 | RFC text | 2026-12 |  | the identifier macAlgs |
| FIPS 198-1 | July 2008 | PDF text, compared | 2026-04 |  | texts and keys that end within a byte |
| RFC 2104 | February 1997 | RFC text | 2026-12 |  |  |
| RFC 5869 | May 2010 | RFC text | 2026-12 |  | the refusal of a short PRK |
| SP 800-108 Rev. 1 | August 2022, updated February 2024 | PDF text, compared | 2026-04 | [other form](second/lean/Standards/Sp800108Second.lean) | counters that repeat or end within a byte; the guards of 4.1 and 4.2 |
| SP 800-56C Rev. 2 | August 2020 | PDF text, compared | 2026-03 | [other form](second/lean/Standards/Sp80056cSecond.lean) | two steps with AES-CMAC or in another mode than feedback, as a whole; strings that end within a byte |
| SP 800-135 Rev. 1 | December 2011 | PDF text, compared | 2025-06, and the note of 2016 | [other form](second/lean/Standards/Sp800135Second.lean) | IKEv1's Ke and the keys of IKEv2's child SAs |
| SP 800-132 | December 2010 | PDF text, compared in another file of the edition | 2026-07 | [other form](second/lean/Standards/Sp800132Second.lean) | strings that end within a byte |
| RFC 8018 | January 2017 | RFC text | 2026-12 | [other form](second/lean/Standards/Rfc8018Second.lean) | RC5-CBC-Pad |
| RFC 7914 | August 2016 | RFC text | 2026-12 | [other form](second/lean/Standards/Rfc7914Second.lean) |  |
| RFC 9106 | September 2021 | web page, compared | 2026-12 |  |  |
| FIPS 197 | update 1, May 2023 | PDF text, compared | 2026-04 |  | numbers of rounds other than 10, 12 and 14 |
| SP 800-38A | December 2001 | PDF text, compared | 2026-03 | [other form](second/lean/Standards/Sp80038aSecond.lean) | segments that are neither one bit nor whole bytes |
| Addendum to SP 800-38A | October 2010 | PDF text, compared | 2026-05 | [other form](second/lean/Standards/Sp80038aAddSecond.lean) |  |
| SP 800-38B | May 2005, updated October 2016 | PDF text, compared | 2026-05 |  | messages that end within a byte |
| RFC 4493 | June 2006 | RFC text | 2026-12 |  |  |
| SP 800-38C | May 2004, updated July 2007 | PDF text, compared | 2026-05 | [alike](second/lean/Standards/Sp80038cSecond.lean) | associated data of 2^32 octets or more |
| SP 800-38D | November 2007 | PDF text, compared | 2026-03 |  | strings that end within a byte; the construction of IVs and the limits on use |
| SP 800-38E | January 2010 | PDF text, compared | 2026-11 | [other form](second/lean/Standards/Sp80038eSecond.lean) | the ordering of the last two blocks |
| SP 800-38F | December 2012 | PDF text, compared | 2026-12 | [alike](second/lean/Standards/Sp80038fSecond.lean) | the upper limits of Table 1 |
| RFC 3394 | September 2002 | RFC text | 2026-12 | [alike](second/lean/Standards/Rfc3394Second.lean) |  |
| RFC 5649 | August 2009 | RFC text | 2026-12 | [other form](second/lean/Standards/Rfc5649Second.lean) |  |
| SP 800-38G | March 2016, updated August 2016 | PDF text, compared | 2026-12 | [other form](second/lean/Standards/Sp80038gSecond.lean) | FF3 on inputs with fewer than a million values |
| SP 800-232 | August 2025 | retyping, compared | 2026-04 | [alike](second/lean/Standards/Sp800232Second.lean) | 13 to 16 rounds; refusals; the streaming interface |
| RFC 5116 | January 2008 | RFC text | 2026-12 | [other form](second/lean/Standards/Rfc5116Second.lean) | the interface and the formation of nonces |
| RFC 5297 | October 2008 | RFC text | 2026-12 |  | strings that end within a byte; S2V on no strings |
| RFC 7253 | May 2014 | RFC text | 2026-12 |  | strings that end within a byte; tags below 64 bits |
| RFC 8439 | June 2018 | RFC text | 2026-12 | [other form](second/lean/Standards/Rfc8439Second.lean) |  |
| RFC 8452 | April 2019 | web page, compared | 2026-12 |  | the limits of 2^36 bytes |
| RFC 8645 | August 2019 | RFC text | 2026-12 | [other form](second/lean/Standards/Rfc8645Second.lean) | blocks of other sizes than 128 bits |
| RFC 10032 | September 2026 | RFC text | 2026-12 | [alike](second/lean/Standards/Rfc10032Second.lean) | strings that end within a byte; degrees other than 1, 2 and 4; 9.1.2 |
| SP 800-90A Rev. 1 | June 2015 | PDF text, compared | 2026-03 | [alike](second/lean/Standards/Sp80090aSecond.lean) | the statuses of section 9, the error state, A.5, Appendix B |
| SP 800-90B | January 2018 | PDF text, compared | 2025-05 | [other form](second/lean/Standards/Sp80090bSecond.lean) | the sanity check, restart tests, the entropy of conditioned outputs |
| SP 800-90C | September 2025 | PDF text, compared | 2026-03 | [other form](second/lean/Standards/Sp80090cSecond.lean) | all constructions |
| SP 800-133 Rev. 2 | June 2020 | PDF text, compared | 2026-03 | [other form](second/lean/Standards/Sp800133Second.lean) | all but method 3 of 6.3, which is HMAC |
| RFC 8937 | October 2020 | RFC text | 2026-12 | [other form](second/lean/Standards/Rfc8937Second.lean) | the wrapper, apart from HKDF and the signature in it |
| SP 800-186 | February 2023 | PDF text, compared | spreadsheet of 2023-04 | [alike](second/lean/Standards/Sp800186Second.lean) | most maps and routines of Appendices B, C, E and G |
| SEC 1 | May 2009 | PDF text, compared | no list | [alike](second/lean/Standards/Sec1Second.lean) | point selection, self-signing, options of ECIES |
| FIPS 186-5 | February 2023 | PDF text, compared | spreadsheet not read | [other form](second/lean/Standards/Fips186Second.lean) | limits and refusals in the generation of keys and primes |
| RFC 6979 | August 2013 | RFC text | 2026-12 | [alike](second/lean/Standards/Rfc6979Second.lean) | secret data of another length than the key |
| RFC 7748 | January 2016 | RFC text | 2026-12 |  |  |
| RFC 8032 | January 2017 | RFC text | 2026-12 | [alike](second/lean/Standards/Rfc8032Second.lean) | section 3 for other parameters; the plain equation with k not reduced |
| RFC 8017 | November 2016 | RFC text | 2026-12 | [other form](second/lean/Standards/Rfc8017Second.lean) |  |
| SP 800-56A Rev. 3 | April 2018 | PDF text, compared | 2026-03 | [other form](second/lean/Standards/Sp80056aSecond.lean) | the rules on roles and on the choice of schemes |
| SP 800-56B Rev. 2 | March 2019 | PDF text, compared in another file of the edition | 2026-06 | [other form](second/lean/Standards/Sp80056bSecond.lean) | most refusals in validation; Appendix C |
| RFC 3526 | May 2003 | web page, compared | 2026-12 | [other form](second/lean/Standards/Rfc3526Second.lean) |  |
| RFC 7919 | August 2016 | RFC text | 2026-12 | [other form](second/lean/Standards/Rfc7919Second.lean) | the rules of negotiation |
| FIPS 203 | August 2024 | PDF text, compared | spreadsheet not read |  |  |
| FIPS 204 | August 2024 | PDF text, compared | spreadsheet of 2026-07, in extracts | [alike](second/lean/Standards/Fips204Second.lean) | intermediate values other than those of 7.4; messages that end within a byte |
| FIPS 205 | August 2024 | PDF text, compared | 2026-05 | [alike](second/lean/Standards/Fips205Second.lean) | intermediate values other than WOTS+ and FORS; refusals in key checks |
| RFC 8391 | May 2018 | RFC text | 2026-12 | [other form](second/lean/Standards/Rfc8391Second.lean) | w = 4; intermediate values; whole trees above height 10 |
| RFC 8554 | April 2019 | RFC text | 2026-12 | [other form](second/lean/Standards/Rfc8554Second.lean) | whole trees above height 10 |
| RFC 9858 | October 2025 | RFC text | 2026-12 | [other form](second/lean/Standards/Rfc9858Second.lean) | whole trees above height 10 |
| SP 800-208 | October 2020 | PDF text, compared | 2026-04 | [other form](second/lean/Standards/Sp800208Second.lean) | XMSS^MT with n = 24 or SHAKE256; whole trees above height 10; the external device |
| SP 800-227 | September 2025 | PDF text, compared in another file of the edition | 2026-03 | [other form](second/lean/Standards/Sp800227Second.lean) | the other constructions and the protocols |
| RFC 9180 | February 2022 | RFC text | 2026-12 | [other form](second/lean/Standards/Rfc9180Second.lean) |  |
| RFC 9380 | August 2023 | RFC text | 2026-12 | [other form](second/lean/Standards/Rfc9380Second.lean) | exceptional inputs of the mappings but for BLS12-381 |
| RFC 9496 | December 2023 | RFC text | 2026-12 | [alike](second/lean/Standards/Rfc9496Second.lean) |  |
| RFC 9381 | August 2023 | web page, compared | 2026-12 | [other form](second/lean/Standards/Rfc9381Second.lean) | refusals and salts in five of seven suites; uncompressed keys |
| RFC 9497 | December 2023 | web page, compared | 2026-12 | [other form](second/lean/Standards/Rfc9497Second.lean) |  |
| RFC 9578 | June 2024 | web page, compared | 2026-12 | [other form](second/lean/Standards/Rfc9578Second.lean) | refusals |
| RFC 9474 | October 2023 | web page, compared | 2026-12 | [other form](second/lean/Standards/Rfc9474Second.lean) |  |
| RFC 9591 | June 2024 | RFC text | 2026-12 | [other form](second/lean/Standards/Rfc9591Second.lean) |  |
| RFC 9382 | September 2023 | RFC text | 2026-12 | [other form](second/lean/Standards/Rfc9382Second.lean) | edwards448; the transcript and keys in all rows of Table 1 but one; refusals other than of points |
| RFC 9383 | September 2023 | RFC text | 2026-12 | [other form](second/lean/Standards/Rfc9383Second.lean) | Edwards curves; the input of the PBKDF; wrong confirmations |
| RFC 9807 | July 2025 | RFC text | 2026-12 | [other form](second/lean/Standards/Rfc9807Second.lean) | key stretching; 10.13; B.1 |
| RFC 7664 | November 2015 | RFC text | 2026-12 | [other form](second/lean/Standards/Rfc7664Second.lean) | hunting and pecking modulo a prime; the reduction of the seed but for one value; the keys and the confirmation |
| RFC 9846 | July 2026 | RFC text | 2026-12 | [other form](second/lean/Standards/Rfc9846Second.lean) | a binder whose PSK and suite differ in the hash function |
| RFC 10024 | August 2026 | RFC text | 2026-12 | [other form](second/lean/Standards/Rfc10024Second.lean) | refusals |
| RFC 9001 | May 2021 | RFC text | 2026-12 | [other form](second/lean/Standards/Rfc9001Second.lean) | packets under AES-CCM |
| RFC 9420 | July 2023 | RFC text | 2026-12 | [other form](second/lean/Standards/Rfc9420Second.lean) | most refusals |
| RFC 9458 | January 2024 | RFC text | 2026-12 | [other form](second/lean/Standards/Rfc9458Second.lean) | KEMs and KDFs other than X25519 with HKDF-SHA256; ChaCha20-Poly1305 |
| RFC 9605 | August 2024 | RFC text | 2026-12 | [other form](second/lean/Standards/Rfc9605Second.lean) | the ratchet of 5.1 and the epochs of 5.2 |
| RFC 4648 | October 2006 | RFC text | 2026-12 |  |  |
| RFC 7515 | May 2015 | web page, compared | 2026-12 | [other form](second/lean/Standards/Rfc7515Second.lean) |  |
| RFC 7516 | May 2015 | web page, compared | 2026-12 | [other form](second/lean/Standards/Rfc7516Second.lean) | a substituted CEK; recipients that differ in "enc"; section 9 |
| RFC 7518 | May 2015 | web page, compared | 2026-12 | [other form](second/lean/Standards/Rfc7518Second.lean) |  |
| RFC 8037 | January 2017 | RFC text | 2026-12 | [other form](second/lean/Standards/Rfc8037Second.lean) |  |
| X.690 | February 2021 | PDF text of 2002, compared with that of 2021 | erratum of 2021, without its figure | [other form](second/lean/Standards/X690Second.lean) |  |
| RFC 5480 | March 2009 | web page, compared | 2026-12 | [other form](second/lean/Standards/Rfc5480Second.lean) | key usage for id-ecDH, id-ecMQV and CA certificates |
| RFC 8410 | August 2018 | RFC text | 2026-12 | [other form](second/lean/Standards/Rfc8410Second.lean) | key usage before RFC 9295 |
| RFC 9881 | October 2025 | RFC text | 2026-12 | [other form](second/lean/Standards/Rfc9881Second.lean) |  |
| RFC 9909 | December 2025 | RFC text | 2026-12 | [other form](second/lean/Standards/Rfc9909Second.lean) | refusals of key usage |
| RFC 9935 | March 2026 | RFC text | 2026-12 | [other form](second/lean/Standards/Rfc9935Second.lean) |  |

<!-- end -->

## Scope

The rows of kind *omitted* in the clause tables give the detail.

| Not transcribed | Why |
|---|---|
| The derivation of security strengths, failure rates of decryption, speeds | They are estimates. Printed strengths appear as values where a requirement uses them. |
| State machines and negotiation of TLS and QUIC, processing of certificates | They are behaviour over time or policy, not functions of their inputs. |
| TDEA, DES, MD2, MD5, RC2, RC5, Dual_EC_DRBG | They are withdrawn or legacy. A cipher or hash function that a current scheme can take is an argument there, and vectors supply its values. |
| XTS-AES | SP 800-38E only points to IEEE 1619. |
| The statistical tests and estimators of SP 800-90B | They assess a noise source. Their results are arguments of the definitions. |
| Most of RFC 5280, 5912, 5958, 7517, SEC 2, FIPS 186-4 and BER | Only the types, values and encodings that keys, signatures and identifiers need are taken. |
| Brainpool curves, SP 800-57, SP 800-89, SP 800-106, ANSI X9.31 | They are cited for single options or tables. |
| Sample programs in RFCs | Prose and pseudocode are transcribed. Some programs are run as outside implementations. |
