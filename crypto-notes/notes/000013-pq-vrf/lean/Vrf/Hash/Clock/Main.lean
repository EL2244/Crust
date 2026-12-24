import Vrf.Hash.Clock.Proof.Many.Final
import Vrf.Hash.Clock.Proof.Bytes
import Vrf.Hash.Clock.Proof.Serves
import Vrf.Hash.Clock.Proof.Count
import Vrf.Hash.Clock.Witness.Needs
import Vrf.Hash.Clock.Witness.Many
import Vrf.Hash.Clock.Witness.Joined
import Vrf.Hash.Clock.Proof.Salted
import Vrf.Hash.Clock.Witness.Long
/-! # Theorem 7: clocked keys -/
namespace Vrf.Hash.Clock
theorem forward : FromRule ∧ Counted ∧ Superposed ∧ Pointwise := ⟨fromRule, counted_of fromRule, superposed_of fromRule, pointwise⟩
theorem many : ManyFromRule ∧ ManyCounted ∧ ManySuperposed ∧ ManyPointwise ∧ ManyNumbers :=
  ⟨manyFromRule, manyCounted, manySuperposed, manyPointwise, manyNumbers⟩
theorem under_tree : Hung ∧ HungFigures := ⟨hung, hungFigures_of hung⟩
open Joined in
theorem above : Hides ∧ Binds ∧ Unique ∧ Fair ∧ Opens := ⟨hides, binds, unique, fair, opens⟩
open JoinedTable in
theorem above_table : Hides ∧ Binds ∧ Unique ∧ Fair ∧ Opens := ⟨hides, binds, unique, fair, opens⟩
theorem above_salted : Joined.FairSalted ∧ Given.Hides ∧ Given.Opens := ⟨Joined.fairSalted, Given.hides, Given.opens⟩
theorem honest : Correct ∧ Serves ∧ Checks ∧ Fails := ⟨correct, serves, checks, fails⟩
theorem figures : Numbers ∧ Sizes ∧ Forfeits ∧ Encodes := ⟨numbers, sizes, forfeits, encodes⟩
theorem witnesses : Broken ∧ Needs ∧ Pins ∧ Meets ∧ Lives := ⟨broken, needs, pins, meets, lives⟩
theorem many_witnesses : ManyPins ∧ ManyMeets ∧ ManyLives := ⟨manyPins, manyMeets, manyLives⟩
theorem above_witnesses : Links ∧ Mounts ∧ Opening ∧ Proves ∧ Tells ∧ Bare := ⟨links, mounts, opening, proves, tells, bare⟩
theorem long : Long.One ∧ Long.Crowded ∧ Long.Under := ⟨Long.one, Long.crowded, Long.under⟩
theorem long_figures : Long.Numbers ∧ Long.Sizes ∧ Long.Count ∧ Long.Fails := ⟨Long.numbers, Long.sizes, Long.count, Long.fails⟩
theorem long_witnesses : Long.Reads ∧ Long.Sums ∧ Long.Cases ∧ Long.Broken := ⟨Long.reads, Long.sums, Long.cases, Long.broken⟩
end Vrf.Hash.Clock
