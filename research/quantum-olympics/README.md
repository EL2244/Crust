# Crust Quantum Olympics — research inventory (v0.1 proposal)

Tracking: [#453](https://github.com/Solizardking/Crust/issues/453).
Source: [Solana Quantum Readiness Challenges](https://solana.com/quantum/readiness-challenges/), reviewed December 24, 2026.
This is an independent community research companion, not an official contest or endorsement.

| Challenge | Research topic | Evidence status |
|---|---|---|
| 01 — Harvest Now, Decrypt Later | Transaction envelope and provenance | Official challenge listed; Crust evidence not yet indexed |
| 02 — First Vector | Falcon wallet and transfer | Official challenge listed; Crust evidence not yet indexed |
| 03 — One-Time Vault | Hash-based signature authorization model | Official challenge listed; Crust evidence not yet indexed |
| 04 — Falcon Gate | Signature verification | Official challenge listed; Crust evidence not yet indexed |
| 05 — The Heavy Key | ML-DSA verification | Official challenge listed; Crust evidence not yet indexed |
| 06 — Quantum Swap | Authorization semantics, research scope only | Official challenge listed; Crust evidence not yet indexed |
| 07 — Airlock | Multi-scheme authorization model | Official challenge listed; Crust evidence not yet indexed |
| 08 — Crypto Agility | Key rotation model | Official challenge listed; Crust evidence not yet indexed |
| 09 — SPHINCS+ the Hard Way | SLH-DSA verification and evidence scope | Official challenge listed; Crust evidence not yet indexed |
| 10 — Q-Day Audit | Authority inventory and migration assumptions | Official challenge listed; Crust evidence not yet indexed |

## Benchmark track

Start with a benign offline arithmetic/hash workload and valid public vectors; measure size, local execution cost and build reproducibility using pinned compiler versions and identical inputs. Record source and artifact SHA-256, host, workload, time, outcome, reviewer and limitations. Separate official judge evidence from author-reported tests, local measurements and formal model results. Never convert a local CU figure into network throughput.

## Evidence and discovery

Reuse the existing evidence catalog and read-only research MCP. Publish only public research records with provenance, scope and an explicit review status. Link [PQai](https://github.com/Solizardking/pqai) and [Bunker Mode](https://github.com/Solizardking/bunker-mode) for relevant research after evidence review. A key commitment does not enforce a signature scheme.

## Boundaries

No execution, signing, deployment, wallet access, new funding, accounts, or contributor appointments. No private keys, cryptographic attacks, live target testing or real funds. The official challenge suite is devnet only and its verifier components are unaudited. No mainnet or quantum-security claims. This inventory establishes challenge names only; it does not assert completion, ranking, proof or independent reproduction. Any later benchmark or release requires separately reviewed evidence.

Related: #339, #351, #442, #453.
