# svm-000003: A post-quantum key vault for Solana

By 8bit ([Solizardking](https://github.com/Solizardking)).

[svm-000001](../svm-000001-solana-pq-authorization/README.md) lists why a Solana user cannot move funds behind a post-quantum key: the address *is* an Ed25519 key, and no precompile checks anything else. This note is a program that closes that gap for SOL held in a vault, with what mainnet offers today and no protocol change.

**Unaudited, and not deployed.** Do not put funds in it that you cannot lose.

## Claim

SOL in this vault can leave only with a valid FN-DSA-512 signature, checked on chain, over the exact withdrawal. An Ed25519 key, stolen or forged, is never enough. One withdrawal is one legacy transaction: 992 bytes and about 0.56M of the 1.4M compute units.

| Gap in svm-000001 | What the vault does |
|-|-|
| The address is the key | The address is a hash of the policy: scheme version, cluster, FN-DSA key, optional classical authority and cutover slot. It can be funded before the vault is created, and only that policy can create it. |
| No PQ precompile | It calls the certified FN-DSA-512 verifier from [lean-svm PR #37](https://github.com/aeyakovenko/lean-svm/pull/37), 10,872 bytes. The verifier's address is compiled in, so nobody can pass another. |
| Transactions are small | The 897-byte key is stored once, in the vault. A withdrawal carries only the 666-byte signature. |
| Hybrid migration | Before the cutover slot both signatures are required. From it on, FN-DSA alone is enough. |
| The fee payer is Ed25519 | Unsolved, and harmless to the vault: the fee payer has no authority. Anyone can relay a signed withdrawal, and only as signed. |

[SIMD-0759](https://solana.com/upgrades/post-quantum-transaction-signing) will add native ML-DSA-44 signers that can also pay fees. It has no mainnet gate yet. Until it does, a vault program is the way to put funds behind a post-quantum key on mainnet; afterwards, withdrawing from a vault to such an address is the natural exit.

There is no operator, attester, admin, rotation or recovery path. To change keys, withdraw to a new vault. Losing the key file loses the funds.

## Scheme version

The vault accepts one format, `fn-dsa-draft-0.4.0`, and that name is hashed into its address and signed in every message. It is not Falcon round-3, whose keys have the same length: the program refuses them when a vault is created, so nobody can fund a vault that could never be opened. It is not FIPS 206 either, which is not final. A final-standard version will be another program, with new keys and new addresses. Keys are never converted.

## What is proved, tested, and run

[EVIDENCE.md](EVIDENCE.md) has every figure and its label. In short: six properties of the withdrawal rule are proved in Lean about a [model](spec/pq_key_vault.crust); the program passes 15 LiteSVM tests against the real verifier ELF, most of them attempts to steal; and the [`pqv`](client/src/main.rs) client is tested end to end. The proofs are about the model, not the compiled program.

## What is trusted

- FN-DSA-512, a pre-standard scheme, and `fn-dsa` 0.4.0's key generation and signing.
- The verifier. Its compiler run is certified, but the proof that the program computes the whole specification is not complete ([bunker-mode BUNKER-V2](https://github.com/Solizardking/bunker-mode/blob/main/docs/BUNKER-V2.md)).
- This program, which no one else has reviewed.
- **That both programs are immutable.** Their upgrade keys are Ed25519. While one exists, whoever holds it can replace the program and take everything, which defeats the purpose. A Squads vault has the same problem.
- Ed25519 consensus. A quantum attacker on validators is out of scope.

## Compared with bunker-mode

[bunker-mode](https://github.com/Solizardking/bunker-mode) has three schemes, attesters, timelocks and recovery. Its operator can withdraw with an Ed25519 key in Normal state, its verifier is optional, and two of its schemes are checked off chain. This vault does much less and has no classical path.

## Check it

```
./check.sh                       # model proofs, receipt and note structure
PQ_VERIFIER_ID=11111111111111111111111111111112 \
FNDSA_VERIFIER_SO=/path/to/fndsa512_verify.so scripts/build.sh    # build, then all 16 tests
```

[DEPLOY.md](DEPLOY.md) is the path to devnet and mainnet.
