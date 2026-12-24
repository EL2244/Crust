import OneKey.Advantage.Main
import OneKey.ThreeRounds.Table
import OneKey.OnePermutation.Theorem
import OneKey.Rotation
import OneKey.JustAsMany
import OneKey.FullChains
import OneKey.SumCapture
import OneKey.Known.IndependentKeys
import OneKey.Known.GenericAttack
import OneKey.Known.TryingKeys
import OneKey.Known.Slide
import OneKey.Known.ManyChains
import OneKey.Sanity

/-!
# A guide to the proofs

Theorem 1.1 has two halves.

* **A key with few chains is almost as likely in the real world as in the ideal world** (Section 7). `Game` reduces the
  advantage to the ratio of these probabilities (`Adv_le_of_deficit`). `Words` and `Cipher` define chains around the cycle of
  permutations, and `Ratio` bounds the ratio by their numbers (`deficit_le_chains`).
* **Few keys have many chains** (`few_keys_have_many_chains`, in `FewKeys`). This is the central step. `Events` (Section 8) shows
  that the ideal world almost always has three properties, one of which says that no short sample predicts many answers.
  `Counting` (Section 9) shows that too many keys with many chains would yield such a sample. Start at `Counting/Induction`.

`Advantage` (Section 10) joins the halves for a uniform key, and then passes to any distribution of the key and to any number
of queries to the cipher.

The other two theorems can be read in either order.

* `ThreeRounds` (Section 11) samples more economically, for chains of length four. Start at `LengthFour` and `Compression`.
* `OnePermutation` (Section 12) keeps the second half and replaces the first by an argument about a forest. Start at
  `Forest`, and go on to `Weights`, `Completion`, `Merge` and `Potential`.

`Rotation`, `JustAsMany` and `FullChains` draw the corollaries of the abstract, and `SumCapture` restates Theorem 8.5 in the
terms of the statements. `Known` proves the results with which the paper compares its own.
-/
