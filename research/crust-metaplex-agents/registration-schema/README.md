# MPL-01: inert registration-field schema (Crust native)

<!-- SPDX-License-Identifier: Apache-2.0 -->

**Question.** Can a small slice of an ERC-8004-style agent registration file be
represented as one inert Crust integer, decoded back without loss, and
cross-referenced to the upstream field names deterministically?

**Answer (offline, synthetic only).** Yes, for three self-chosen axes of
selected fields. `schema.crust` encodes a label, a service entry and a trust
entry into an id in `0..45`, decodes the id back, and reports how many
upstream top-level registration fields the id implies. 46 hand-written rows,
all results identical on the interpreter and the generated Python backend,
9 out-of-range inputs refused, 6/6 source mutations detected (`receipt.json`).

## Run

From the repository root:

```
python3 -B research/crust-metaplex-agents/registration-schema/replay.py
python3 -B research/crust-metaplex-agents/registration-schema/replay.py --record
```

`--record` rewrites `receipt.json`; without it the run must reproduce it
byte-for-byte or raise `receipt mismatch`. No network, no keys, no files
outside this directory are read or written.

## Encoding

| axis | values (index 0..n) | upstream EIP-8004 registration field |
| --- | --- | --- |
| label | 0 `-` (nothing published), 1 `Atlas`, 2 `Boreal`, 3 `Cinder` | `name` (a short display label) |
| service | 0 `-` (absent), 1 `web`, 2 `A2A`, 3 `MCP`, 4 `OASF` | `services[].name` (one entry) |
| trust | 0 `-` (absent/empty), 1 `reputation`, 2 `crypto-economic` | `supportedTrust[]` (one entry) |

`id = 0` means nothing is published; `record_id` refuses (`assert`) a
non-zero service or trust on `id == 0`. Otherwise
`id = 1 + ((label - 1) * 5 + service) * 3 + trust`, i.e. `label_of`,
`service_of`, `trust_of` are exact inverses for ids `1..45`.
`xref_fields(id)` returns 0 for id 0, else 1 (label only), 2 (label +
service) or 3 (label + service + trust): the number of upstream top-level
registration fields the id implies. Out-of-range ids (`> 45`) and out-of-range
axes are refused with `assert`.

## Cross-reference to upstream metadata

The mapping is one-way documentary, not a serialiser. Upstream structure
(EIP-8004 registration file, fetched 2026-12-25 from
<https://eips.ethereum.org/EIPS/eip-8004>, ~73.9 kB):
`{"type": "https://eips.ethereum.org/EIPS/eip-8004#registration-v1", "name",
"description", "image", "services": [{"name", "endpoint", "version"}],
"x402Support", "active", "registrations": [{"agentId", "agentRegistry"}],
"supportedTrust": [...]}`. This slice only covers `name`-label, one
`services[].name` and one `supportedTrust[]` value; `supportedTrust` is
optional upstream, and its absence or empty list maps to trust index 0.

## Limitations (explicit)

- Not a validator, not a signer, not a serialiser: no file is produced or
  parsed. Only the three axes above are represented.
- `description`, `image`, service `endpoint` and `version`, `agentId`,
  `agentRegistry`, `type` string, `x402Support`, `active` (bool) are **not**
  represented, nor are multiple services/trust entries or their order.
- The label strings `Atlas`/`Boreal`/`Cinder` are synthetic fixtures, not
  real registrations; ids 0..45 are an enumeration of the fixture, not an
  on-chain registry.
- Arithmetic is u64 only; no bitwise operators are used (Crust has none).
- No real funds, deployment, signing, wallets or live targets are touched.

## References (pinned)

- Crust compiler + research directory: commit
  `a5d4f6063067b07ee9060ba95e6235270cd78f71` (shallow sparse clone).
- `research/crust-metaplex-agents/README.md` at that commit: keep the public
  EIP-8004 document compatible; explore compact local representations and
  content-addressed evidence manifests.
- EIP-8004 (ERC-8004) registration file, retrieved 2026-12-25 from
  <https://eips.ethereum.org/EIPS/eip-8004>.

## AI assistance

This work (schema, replay script, receipt, README) was produced with AI
assistance and reviewed locally by the contributor; it was run offline on
synthetic data only. Signed-off commits carry the developer sign-off.
