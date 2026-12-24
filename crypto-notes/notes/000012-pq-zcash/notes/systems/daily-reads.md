# What a wallet reads in a day, by scanning and by private lookup

How much must a wallet download to find its payments? We compare four wallets at ten payments per second on [the recursive design](recursive-design.md), a shielded ledger built on hash-based proofs. A wallet that tries to decrypt every payment reads about 2 GB per day. Our wallet that knows what to ask for reads 18 MB if it holds a dozen notes, and 53 MB if they pile up at one a day for a year. Tachyon's delivery flow, priced on the same tables, reads 13 and 48 MB, so lookup wins a factor of over a hundred with a dozen notes and about forty with a year's pile, and our own rules give a little of it back.

## Scanning and asking

The *scanning wallet* treats its files as a cache that may be lost. Each payment carries its own ML-KEM-1024 ciphertext and takes 2,272 bytes, and the wallet fetches all 864,000 of the day's payments. With block headers, that is 1,965 MB.

The *channel wallet* of [the design's specification](recursive-design-specification.md) relies on its files. A sender's first payment sets up a shared key, the *channel*, and each later payment carries a tag derived from that key and a counter. So the wallet knows which tags come next, and asks a server for them by private information retrieval. It asks in the same way whether each of its notes has been spent. The answers are checked against digests on which two servers must agree. Hiding which records the wallet asks for rests on one of them being honest, and on key-dependent Ring-LWE.

A first payment has no channel yet, so its tag is a hash of the address's KEM key. The wallet downloads a list with 8 bytes of every such tag, and looks for its own. Having to enumerate them caps the number of its addresses.

Our yardstick is the *baseline wallet*, a cost model of the delivery flow of [Tachyon](../../01-tachyon.md), Zcash's proposed next protocol, on this ledger. It too has channels and tags. A payment carries one tag and a 64-byte memo, and the wallet asks for one tag per channel and for five addresses that await a first payment.

## A day of lookups

Take a wallet with 30 channels and 12 notes, which syncs three times per day and receives one payment. Suppose that one payment in five on the chain opens a channel.

A lookup conceals which records are fetched but not their number, and a *padded* wallet blurs that number with dummy requests, rounding its counts of tags and notes up to a power of two. Whatever a send's fee does not use also comes back as a new note. After a year, a wallet that sends every day and never spends such notes is watching 377 notes. Both wallets need identical *witnesses*, namely the Merkle paths establishing that a note exists and went unspent in past epochs, which last 3.6 days each.

| MB per day, with headers and uploaded queries | Unpadded | Padded | Padded, 377 notes |
|-|-|-|-|
| Baseline wallet, finding payments | 6.6 | 10.8 | 38.6 |
| Channel wallet, finding payments | 9.8 | 15.8 | 43.6 |
| Witnesses, for either | 1.3 | 2.6 | 9.4 |
| Baseline wallet, in all | 8.0 | 13.4 | 48.0 |
| Channel wallet, in all | 11.2 | **18.4** | **53.0** |

We [derive these figures](../../code/systems/daily-reads/reads.py) from the sizes of the tables that the servers keep. For both wallets, we assume that the table that says whether a note is spent indexes, on average, 5.5 of the nine 32-byte values that each payment publishes. A table of all nine would raise both wallets' reads for finding payments by the same amount: 0.4 MB unpadded, 0.5 MB padded and 4.0 MB at 377 notes. Sends go uncounted in the table, as do the address registry, notes minted from the transparent pool (where Zcash's public coins live), backups kept on the chain and repeat reads after an upgrade.

These figures are sensitive to how the tables are arranged. In every column a server answers 16 requests at a time on spent notes, and 8 on past epochs. Doubling both cuts the last column's totals to 35 and 40 MB, and moves the other totals by under 1 MB. With 64 and 16, the last column's totals are 29 and 34 MB, and the others rise by under 2 MB. Under [other layouts](payment-layer-costs.md#what-five-wallets-write-and-read) the baseline's unpadded number comes out anywhere between 5 and 10 MB. The rounding matters too. Thirty channels, at two tags each and four more, just fill a class of 64, so a 31st adds 1.7 MB to the channel wallet's padded figures and nothing to the baseline's.

At 12 notes the channel wallet needs 1.5 times the baseline's reads to find its payments. The difference lies in its rules. Its payments carry dummy entries and a change record; it checks two tags ahead on each channel; and it downloads the list of first payments, whose size grows linearly with traffic. Any tag that turns up on chain for a second time is also added to the list. We assume one such copy per 100 payments, and listing and fetching copies takes 1.6 MB of the padded difference of 5.0, while the baseline is priced as if nobody copied a tag. Blocks packed with junk can [push the list to 0.8 GB per day](../../code/wallets/file-keeping-wallet/channel_wallet_reads.py).

Each of two design variants adds to these reads. The first [proves that a note is included by way of the tree of transaction ids](../wallets/paying-once.md), sparing validators the need for a separate tree of notes. Its rows are longer, which costs a padded day another 0.3 MB. The second lifts the cap on the channel wallet's addresses for an extra 2.8 MB, and its format of tag must be set at genesis (Proposition 3 of [the wallets with fresh addresses](../delivery/one-key-kem-wallets.md)). Both together put the channel wallet at 21 MB, or 56 at 377 notes.

The design's relay rules allow only 6.7 payments per second. At that rate the scan falls in proportion, to 1.3 GB, while the channel wallet's 18.4 MB falls only to 16.2.

The scan does not depend on the number of syncs, but lookups grow with it, since each sync queries the open epoch's tables afresh. At ten payments per second, each further padded sync adds 4.2 MB for the channel wallet and 3.3 for the baseline, or 12.5 and 11.7 at 377 notes. At 12 notes, a fourth sync takes the channel wallet's lead over the scan below a factor of a hundred, and hourly syncs, at 106 MB, cut it to 18.

## Sending, sleeping and restoring

For either lookup wallet, a send raises that day's total by 1.6 MB: a further pass over the table of spent notes, recent headers and the witnesses of its inputs. The scan does not grow at all.

After a year asleep, the scanning wallet has 717 GB to read. The lookup wallets query each missed epoch's tables and fetch the headers. With one padded round for each epoch, that is 1.1 GB for the baseline and 2.0 GB for the channel wallet, which also fetches its list, or 3.0 GB with both variants. The witnesses that the notes stayed unspent add 0.2 GB. These figures keep the wallet at 12 notes. If a payment a day keeps arriving on the same channels, the notes grow to 377, and one round per epoch with witnesses comes to 3.2 GB for the baseline and 4.1 for the channel wallet.

Losing its files can cost far more. The channel wallet backs up its state in encrypted *posts* on chain, and must read everyone's posts to find its own latest. If that is a year old, it reads 43 GB, at one post of about 4 kB for every 30 payments. However recent the post, the wallet must also look up its notes in every epoch since the oldest was made, and with two ten-year-old notes it [rereads 8 GB](../sets/absence-proof-merging.md#appendix-b-the-service-in-a-wallets-whole-budget) of headers, spends and paths, not counting the witnesses that they stayed unspent.

## Short reads without files

The [*light wallet*](../wallets/seed-chain-payment-recovery.md) finds its funds from seed and chain, on a ledger with two edits to the design's circuit. It downloads a list with about ten bytes for every payment, and fetches its matches by private lookup, again under key-dependent Ring-LWE. With four syncs, eight accounts and up to 16 notes, its prototype [reads](../../code/wallets/seed-chain-payment-recovery/reader/day.out) 15 MB per day from one server. Priced on the two-server lookups above, the same day comes to 25 MB. A send costs one more sync, and a restore reads 5 GB for each year since the wallet was created, or since the chain began if that date is lost.

These figures assume that someone proves that the list matches the chain. With no such prover the wallet checks the list itself, for 290 MB more per day.

[The costs of the payment layer](payment-layer-costs.md) gives the channel and scanning wallets at other rates.
