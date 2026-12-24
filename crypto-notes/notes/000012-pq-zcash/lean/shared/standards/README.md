# Adapters to the standards

The theorems of this note name Keccak, SHA-256, BLAKE2b, AES, ML-DSA and SLH-DSA by the definitions of [note 000014](../../../../000014-standards/), which follow the documents clause by clause and operate on bit strings and byte strings. The models operate on lanes, machine words and field elements. An *adapter* is a definition of a few lines that converts the input, calls the standard's function and converts the output. Adapters needed by several folders are kept here; the rest sit alongside their models.

| File | Adapter |
|-|-|
| [Keccak.lean](Words/Keccak.lean), [Keccak12.lean](Words/Keccak12.lean), [KeccakField.lean](Words/KeccakField.lean) | KECCAK-p on lanes, on arrays of lanes and over the field of two elements |
| [Chi.lean](Words/Chi.lean) | The step χ on one row |
| [Sha3.lean](Words/Sha3.lean), [Shake.lean](Words/Shake.lean) | SHA3-256 of sixteen lanes; SHAKE256 from bytes to words |
| [ShakeCall.lean](Words/ShakeCall.lean) | No adapter: one call of the permutation on 21 lanes that end in the byte 0x9f is SHAKE128 of 167 bytes (`shake128_call`) |
| [Blake2b.lean](Words/Blake2b.lean) | BLAKE2b with a personal string, which RFC 7693 sets to zero, over the RFC's compression function |
| [Machine.lean](Words/Machine.lean) | KECCAK-p and BLAKE2b on machine words |
| [Rounding.lean](Words/Rounding.lean), [Ball.lean](Words/Ball.lean) | The rounding functions of FIPS 204 on integers; its sampler under a cap on the bytes read |

Most adapters `f` have a second form `Fast.f` on words, and a theorem `f_eq_fast` that the two are equal. Proofs compute with the second form, and the attribute `csimp` makes compiled programs run it too. When a statement names the adapter, only the adapter need be read.

Circuits, their honest witnesses and the verifiers of layered proofs keep their own rounds and tables. [claims.txt](../../claims.txt) lists as witnesses the theorems that tie these to the standard: `aes256_rounds` and `toByte_sb` for the AES circuits, `chi_standard`, `layers_rep` and `st_24` for layers of Keccak, and `perm_eq_run`, `keccak_p`, `keccak_perm` and `keccak_sponge` for its gates.

Three short texts under statements repeat a part of a standard.

- `blake2b` has the loop of RFC 7693 over blocks, and is tied to it by `blake2b_zero` and `blake2b_block`.
- `capped` counts the bytes that the sampler keeps by the test of Algorithm 29 (`pick`), and is tied to it by `of_capped` and `exists_capped`.
- `hash64`, below, has the padding of SHA-256.

An adapter also has to answer outside its standard's domain.

- The checks of SLH-DSA-SHA2-128f refuse keys of another length, contexts over 255 bytes and messages too long for SHA-256.
- The transparent pool's SHA-256 goes on past the standard's limit of $2^{61}$ bytes by the same padding and compression function (`hash64` in note 000014's `Forms/Sha2.lean`), since a fixed answer there would be a free collision.
- The pool's signer is deterministic unless it is given 16 bytes of randomness. Its key generation and signing give the empty string on inputs that the standard refuses, as `Fips202.sponge` does at a rate of zero or above the width.
- `aes256` is zero after the sixteenth byte.
- `SpendWindowRules.turbo` is zero on 168 bytes or more and on a wrong domain byte. Every call has 167 bytes, which hold its message (`block_lt`), and the domain byte 2B or 2C.
