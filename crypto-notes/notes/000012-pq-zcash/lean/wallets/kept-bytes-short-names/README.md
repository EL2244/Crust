# Lean for dealt names, certificates and collateral

These files go with [the lower bounds on the bytes a ledger keeps](../../../notes/wallets/kept-bytes-short-names.md). They prove the small constructions that accompany those bounds. The lower bounds themselves are proved on paper.

## Dealt names: `RankedRecords.lean`

The model is the abstract ledger of Section G. Each record has a rank, a location, a writer, a final status (filled or null) and a dealt name. What anyone other than its writer decodes from a record is arbitrary. Ranks and names are natural numbers, and a finite ledger is the case in which all later records are null, have no location and are dealt unused numbers.

**Lemma 16** is `Cells.own_src`, `Cells.own_fun` and `Cells.read_own`. A name has at most one owner over all time, and a record at an owned cell has that owner as its writer. The hypotheses (H1) to (H3) are collected in `Cells.Valid`: no name is dealt twice, a filled record's writer decodes that record's name, and whoever writes at a cell owns it.

**Lemma 17** is `Cells.walk_fun`, `Cells.once_per_ordinal` and `Cells.all_counted`. Walks of one identity at one ordinal list the same records, each ordinal has at most one spend, and a walk lists every spend below its ordinal. These assume `Cells.Once`, which is (H4). The claim that the identity wrote every record listed is `Cells.passed_own`, which assumes `Cells.Valid` and (H5). The claim that every record with a location is a spend of its writer is `Cells.located_spend`, which assumes (H3), (H5) and `Cells.Placed`, which is (H6).

`CellsWitness.lean` has the instances. `Cells.chain_member` is a ledger that meets (H1) to (H6), with two identities and walks of every length, in which one identity decodes the names that the other will use. In `Cells.expire_member` a name expires and the account goes on at its next wide location. `Cells.needs_H1` to `Cells.needs_H6` give, for each hypothesis, a ledger on which a lemma fails without it.

`Cells.pass` proves that one pass of the three-server shuffle in [dealing.py](../../../code/wallets/kept-bytes-short-names/dealing.py) is correct: whatever the masks, the new shares XOR to the permuted vector of names.

## Certificates and collateral: `Reads.lean` and `TreeOrder.lean`

**Theorem 11(b).** In the page's tree each cell switches a path left or right. `SwitchTreeCores.pascal` shows that the tree has $\binom{a+b}{a}$ leaves, and that a path has at most $a$ right turns and $b$ left turns. `SwitchTreeCores.g_lt` shows that every table selects a leaf. `SwitchTreeCores.lo_le` and `SwitchTreeCores.le_up` show that this leaf lies between any accepted lower and upper certificates. `SwitchTreeCores.lo_g` and `SwitchTreeCores.up_g` show that both of its own certificates are accepted. `SwitchTreeCores.order` shows that the table of the first $i$ cells selects leaf $i$, and `SwitchTreeCores.attained` that each count is therefore certified from both sides on its table. `SwitchTreeCores.six` checks, for the page's example, the six counts, the table for count 2 and the effect of a false cell 3.

**Withheld receipts** (Section D). `SwitchTreeCores.trim` shows that if the $m$ largest receipts are withheld, and at most $m$ of the receipts read are false, then the credited sum is at most the sum of the true receipts read, credited or withheld. In `SwitchTreeCores.trim_tight` one receipt is withheld, and two false ones create value.

**Capped payments** (Section D). A running total stands in a sequence of cells, with steps between 0 and $D$. The true cells come first, and false ones may follow. `SwitchTreeCores.excess` shows that a read which starts at a true cell and checks every step exceeds the true total by at most $D$ for each false cell, which is why a lock of $mD$ covers $m$ of them. The bound is attained (`SwitchTreeCores.excess_tight`).
