import Superlinear.Saving.Plan
import Superlinear.Saving.Rewiring
import Superlinear.Saving.Choosing

/-! # Rewriting all pairs, and choosing the merge (Steps 5 and 6 of Proposition 11.2)

One auxiliary bit for each pair selects one of its two terms. Merge the nodes either way, and put in the gadgets of the
selected terms. The two resulting networks have the same value, and its sum over the auxiliary bits is the old value, up
to a power of two.

Whatever these bits are, the weighted average of the two energies is small if the pairs held much of the old energy. So
one of the two networks has a low energy, and a counter tells which. -/

noncomputable section
namespace Superlinear
open Complexity Finset Translations Network
variable {k b c D wires y : ℕ} {Δ U : Type} [Bits Δ] [Fintype U] [DecidableEq U] {f : Frame}
  {N : Network (Word k) Δ} {A : Translations (Word k) Δ}

/-- A fixed choice of the two terms of Lemma 11.3. Loads above `y`, which do not occur, are treated as `y`. -/
def savingTerm (y : ℕ) (p : Bool → ℕ) : Bool → SavingTerm y fun k => min (p k) y :=
  (rewrite_pair fun k => min_le_right (p k) y).choose

theorem sum_savingTerm {p : Bool → ℕ} {x : Terminal → ℕ} (fits : FitsPair (fun k => min (p k) y) x) :
    ∑ ξ, (savingTerm y p ξ).value x = 2 ^ y * 𝟙[∀ k, x (nearEnd k) = x (farEnd k)] :=
  (rewrite_pair fun k => min_le_right (p k) y).choose_spec x fits

/-! ## The energy that a pairing promises -/

/-- After rewriting, the two merges together count the energy of a wire with this weight. A paired wire saves one unit.
The energy with these weights is the paper's `f_S`. -/
def Pairing.weight {W : Type} (P : Pairing W) (e : W) : ℕ :=
  (P.kind e).elim (fun _ => totalWeight - 1) fun _ => totalWeight

theorem Pairing.weight_le {W : Type} (P : Pairing W) (e : W) : P.weight e ≤ totalWeight := by
  unfold weight
  cases P.kind e
  exacts [Nat.sub_le _ _, le_rfl]

theorem Pairing.weightedEnergy_add_energy (P : Pairing N.Wire) (A : Translations (Word k) Δ) (δ : Δ) :
    N.weightedEnergy A P.weight δ + P.energy A δ = totalWeight * N.energy A δ := by
  rw [weightedEnergy, Pairing.energy, Network.energy, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  obtain ⟨n, total⟩ : ∃ n, totalWeight = n + 1 := ⟨outwardWeight + 19, rfl⟩
  simp only [P.sum_wires, weight, P.kind_wire, P.kind_single, Sum.elim_inl, Sum.elim_inr, ← mul_sum, total,
    Nat.add_sub_cancel]
  ring

namespace Plan
variable (plan : Plan N A U b)

/-! ## The two rewritten networks -/

/-- The new auxiliary bits: one for each pair at each site. -/
abbrev Selection : Type := Word k → plan.pairing.Pair → Bool

/-- The loads of the two wires of a pair of site 0. -/
def loads (p : plan.pairing.Pair) (δ : Δ) (second : Bool) : ℕ := N.load (plan.pairing.wire p second) δ

/-- The gadget for a pair of site 0, for its loads and for the term that its auxiliary bit selects. -/
def gadget (y : ℕ) (o : Merging) (p : plan.pairing.Pair) (x : Δ × plan.Selection) : Gadget o :=
  (savingTerm y (plan.loads p x.1) (x.2 0 p)).gadget o

/-- The old network after one of the two merges. -/
abbrev afterMerge (o : Merging) : Network (Word k) (Δ × plan.Selection) :=
  (N.ignoring plan.Selection).merge (A.withArray _) (plan.host o) (plan.lag o)

/-- The paper's `N_S^in` and `N_S^out`, for loads up to `y`. -/
abbrev rewritten (y : ℕ) (o : Merging) : Network (Word k) (Δ × plan.Selection) :=
  Pairing.rewired (N := plan.afterMerge o) (P := plan.pairing) (A.withArray _) (plan.gadget y o) (plan.merged o)

/-! ## Their value -/

theorem fitsPair (small : ∀ e δ, N.load e δ ≤ y) {δ : Δ} {Y : plan.pairing.Pair × Word k → Terminal → ℕ}
    (fits : Y ∈ plan.pairing.endValues A δ) (p : plan.pairing.Pair × Word k) :
    FitsPair (fun second => min (plan.loads p.1 (A.act p.2 δ) second) y) (Y p) := fun i => by
  simpa only [loads, min_eq_left (small _ _)] using (plan.pairing.mem_endValues A).1 fits p i

/-- After either merge, the selected terms take the place of the pairs. So the value does not depend on the merge. -/
theorem contraction_rewritten (small : ∀ e δ, N.load e δ ≤ y) (o : Merging) (δ : Δ) (ξ : plan.Selection) :
    (plan.rewritten y o).contraction (A.withArray _) (δ, ξ) = ∑ Y ∈ plan.pairing.endValues A δ,
      (∏ p, (savingTerm y (plan.loads p.1 (A.act p.2 δ)) (ξ p.2 p.1)).value (Y p)) * plan.pairing.opened A δ Y := by
  refine (Pairing.contraction_rewired ..).trans (sum_congr rfl fun Y fits => congrArg₂ (· * ·) ?_ ?_)
  · refine prod_congr rfl fun p _ => ?_
    simp only [gadget, prod_act, arrays_act, zero_add]
    exact ((savingTerm y _ _).computes o).value_eq _ (plan.fitsPair small fits p)
  · exact Pairing.opened_merge (N := N.ignoring plan.Selection) plan.pairing (A.withArray _) _ _ (δ, ξ) Y

/-- Summing over the auxiliary bits restores the old wires, with a factor `2 ^ y` for each pair. -/
theorem sum_rewritten (small : ∀ e δ, N.load e δ ≤ y) (o : Merging) (δ : Δ) :
    ∑ ξ, (plan.rewritten y o).contraction (A.withArray _) (δ, ξ) =
      2 ^ (y * Fintype.card (plan.pairing.Pair × Word k)) * N.contraction A δ := by
  rw [sum_congr rfl fun ξ _ => plan.contraction_rewritten small o δ ξ, plan.pairing.contraction_eq_opened, mul_sum]
  refine sum_comm.trans (sum_congr rfl fun Y fits => ?_)
  rw [← sum_mul, ← mul_assoc, pow_mul, ← card_univ, ← prod_const, ← prod_mul_distrib,
    ← prod_congr rfl fun p _ => sum_savingTerm (plan.fitsPair small fits p), Fintype.prod_sum]
  let uncurry : plan.Selection ≃ (plan.pairing.Pair × Word k → Bool) := (Equiv.piComm _).trans (Equiv.curry ..).symm
  exact congrArg (· * _) (Fintype.sum_equiv uncurry _ _ fun _ => rfl)

/-! ## Their bounds -/

/-- A constant of tameness that covers `b` guests, and the loads and heights of the gadgets. -/
def mergedTame (c b : ℕ) : ℕ := b * c + 3 * c + 8000 * c ^ 2 + 1

/-- The constant of tameness after rewriting. -/
def rewrittenTame (c b : ℕ) : ℕ := 2 * (mergedTame c b + mergedTame c b * mergedTame c b)

/-- A gadget reads two loads and one auxiliary bit. -/
theorem gadget_reads (reads : ∀ e, Reads c (N.load e)) (o : Merging) (p : plan.pairing.Pair) :
    Reads (2 * c + 1) (plan.gadget y o p) := by
  have both : Reads _ (plan.loads p) := .of_family univ (fun second => reads (plan.pairing.wire p second))
    fun _ _ same => funext fun second => same second (mem_univ second)
  have selected := (Reads.all fun ξ : Bool => ξ).comp (φ := fun x : Δ × plan.Selection => x.2 0 p)
    (Circ.entry (Circ.entry (Circ.snd Circ.id) 0) p)
  exact (((both.comp (Circ.fst Circ.id)).pair selected).map fun x => (savingTerm y x.1 x.2).gadget o).mono (by simp)

/-- Rewriting adds no wires, and at most triples the largest load. -/
theorem rewritten_bounded (bounded : N.Bounded f D wires y c) (b_pos : 0 < b) (large : 512 ≤ y) (o : Merging) :
    (plan.rewritten y o).Bounded f (2 * b) wires (3 * y) (rewrittenTame c b) := by
  have small := bounded.load_tame
  have merged : (plan.afterMerge o).Tame (2 ^ f.h) f.r (mergedTame c b) :=
    ((bounded.isTame.ignoring _).merge _ _ (plan.guests o) b_pos).mono (by unfold mergedTame; omega)
  have loads (p x second) : (plan.gadget y o p x).load second ≤ 3 * y :=
    ((savingTerm y _ _).load_le o second).trans (by omega)
  have loadsTame : 3 * y ≤ mergedTame c b * 2 ^ f.h :=
    calc _ ≤ 3 * c * 2 ^ f.h := by linarith
      _ ≤ _ := Nat.mul_le_mul_right _ (by unfold mergedTame; omega)
  have heightsTame : gadgetHeight y ≤ mergedTame c b * (2 ^ f.h) ^ 2 :=
    calc 2000 * (y + 1) ^ 2 ≤ 2000 * (2 * (c * 2 ^ f.h)) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
      _ = 8000 * c ^ 2 * (2 ^ f.h) ^ 2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by unfold mergedTame; omega)
  exact
    { degree_le := Pairing.rewired_degree _ _ _ (plan.degree o)
      wires_le := bounded.wires_le
      load_le e x := by
        show (plan.pairing.kind e).elim _ _ ≤ _
        cases plan.pairing.kind e
        exacts [loads _ _ _, (bounded.load_le _ _).trans (by omega)]
      load_tame := loadsTame.trans (Nat.mul_le_mul_right _ (by unfold rewrittenTame; omega))
      isTame := Pairing.rewired_tame _ _ _ merged f.r_pos
        (reads := fun p => (plan.gadget_reads bounded.isTame.load_reads o p).mono (by unfold mergedTame; omega))
        (loads := fun p x second => (loads p x second).trans loadsTame)
        (heights := fun _ _ _ _ _ => (((savingTerm y _ _).computes o).height _ _ _).mono heightsTame) }

/-! ## Their energy -/

/-- **Inequality (11.6).** -/
theorem energy_rewritten (small : ∀ e δ, N.load e δ ≤ y) (x : Δ × plan.Selection) :
    outwardWeight * (plan.rewritten y .outward).energy (A.withArray _) x +
      inwardWeight * (plan.rewritten y .inward).energy (A.withArray _) x ≤
    N.weightedEnergy A plan.pairing.weight x.1 + 2 ^ k * (Fintype.card plan.pairing.Pair * roundingEnergy y) := by
  -- At one site, add up Lemma 11.3 over the pairs. The single wires are the same in all three networks.
  have site (x : Δ × plan.Selection) :
      outwardWeight * ∑ e : N.Wire, (plan.rewritten y .outward).load e x ^ 2 +
        inwardWeight * ∑ e : N.Wire, (plan.rewritten y .inward).load e x ^ 2 ≤
      ∑ e, plan.pairing.weight e * N.load e x.1 ^ 2 + Fintype.card plan.pairing.Pair * roundingEnergy y := by
    have capped (p second) : min (plan.loads p x.1 second) y = N.load (plan.pairing.wire p second) x.1 :=
      min_eq_left (small _ _)
    have pairs := sum_le_sum (s := univ) fun p _ => (savingTerm y (plan.loads p x.1) (x.2 0 p)).saves
    simp only [Gadget.energy, capped, sum_add_distrib, sum_const, ← mul_sum, card_univ, smul_eq_mul] at pairs
    simp only [gadget, plan.pairing.sum_wires, Pairing.weight, Pairing.kind_wire, Pairing.kind_single, Sum.elim_inl,
      Sum.elim_inr, ← mul_sum]
    generalize totalWeight - 1 = pairedWeight at pairs ⊢
    rw [totalWeight]
    linarith
  have total := sum_le_sum (s := univ) fun a _ => site ((A.withArray _).act a x)
  rwa [sum_add_distrib, sum_add_distrib, sum_const, ← mul_sum, ← mul_sum, card_univ, card_word] at total

end Plan

/-- One saving step leaves this fraction of the energy. It is about `1 - 3 / 10 ^ 12`. -/
def savingFactor : ℝ := 1 - 1 / (16 * totalWeight)

theorem savingFactor_bounds : 1 / 2 ≤ savingFactor ∧ savingFactor < 1 := by
  norm_num [savingFactor, totalWeight, outwardWeight, inwardWeight]

/-- If the average over the two merges is low, then so is one of them. Rounding takes at most half of the promised
saving. -/
theorem exists_low_merging {energy : Merging → ℕ} {promised rounding : ℕ} {E : ℝ}
    (average : outwardWeight * energy .outward + inwardWeight * energy .inward ≤ promised + rounding)
    (low : promised ≤ (totalWeight - 1 / 8) * E) (negligible : 16 * rounding ≤ E) :
    ∃ o, energy o ≤ savingFactor * E := by
  by_contra! high
  have outward := high .outward
  have inward := high .inward
  have average := (Nat.cast_le (α := ℝ)).2 average
  norm_num [savingFactor, totalWeight, outwardWeight, inwardWeight] at average outward inward low
  linarith

/-- The factor by which rewriting raises the cost: for the choice of the merge, for the division by a power of two, and
for the auxiliary bits. -/
def Plan.cost (c b : ℕ) : ℕ := 85 ^ Fintype.card Merging * countingCost (Plan.rewrittenTame c b) + (64 * c + 74)

/-- **Steps 5 and 6, for one plan.** Suppose that networks like the rewritten ones are easy where their energy is at
most `savingFactor * E`. Then `N` is easy where its pairs promise enough of a saving, compared with the energy `E`. -/
theorem Plan.easy {ports g : ℕ} {E : ℝ} (plan : Plan N A U b) (bounded : N.Bounded f D wires y c) (b_pos : 0 < b)
    (counts : f.CanCount k wires (countingCost (rewrittenTame c b)) g) (large : 512 ≤ y)
    (negligible : 16 * (wires * roundingEnergy y : ℕ) ≤ E) (hosts : 2 * b * (Fintype.card U * 2 ^ k) ≤ ports)
    (easy : f.LowEnergyAreEasy k (2 * b) ports wires (3 * y) (savingFactor * E) (rewrittenTame c b) g) :
    Easy f.budget A (Plan.cost c b * g) (fun δ => N.weightedEnergy A plan.pairing.weight δ ≤ (totalWeight - 1 / 8) * E)
      (N.contraction A) := by
  have shape := plan.rewritten_bounded bounded b_pos large
  have pairs : Fintype.card plan.pairing.Pair * 2 ^ k ≤ wires :=
    (Nat.mul_le_mul_right _ plan.pairing.card_pair_le).trans bounded.wires_le
  have affordable := pairs.trans counts.wires_le
  -- The common value of the two rewritten networks is easy wherever one of them has a low energy.
  have either := Easy.of_some_low_energy (A := A.withArray _) (θ := savingFactor * E)
    (F := (plan.rewritten y .outward).contraction (A.withArray _)) (plan.rewritten y) (fun _ _ => 1) counts shape
    (weights := fun _ _ => by decide)
    (θ_nonneg := mul_nonneg (by linarith [savingFactor_bounds.1]) (le_trans (by positivity) negligible))
    fun o => (easy _ _ _ (shape o) hosts).weaken le_rfl fun (δ, ξ) low => ⟨by rwa [weightedEnergy_one] at low,
      by rw [plan.contraction_rewritten bounded.load_le, plan.contraction_rewritten bounded.load_le]⟩
  -- Sum over the auxiliary bits, and divide by the power of two.
  have summed := either.sum (g' := 64) (by lengths; exact affordable)
  have exponent : y * Fintype.card (plan.pairing.Pair × Word k) ≤ 64 * c * 2 ^ f.budget.w := by
    have counter : f.budget.unit * 2 ^ f.h ≤ 2 ^ f.budget.w :=
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (by omega))).trans f.counters
    lengths
    linarith [Nat.mul_le_mul bounded.load_tame affordable, Nat.mul_le_mul_left c counter]
  refine (summed.div_two_pow counts.sites exponent).weaken ?cost fun δ low => ⟨fun ξ => ?covered, ?value⟩
  case value => rw [plan.sum_rewritten bounded.load_le, mul_div_cancel_left₀ _ (by positivity)]
  case covered =>
    -- Whatever the auxiliary bits are, one of the two merges has a low energy.
    simp only [weightedEnergy_one]
    refine exists_low_merging ((plan.energy_rewritten bounded.load_le (δ, ξ)).trans ?_) low negligible
    exact Nat.add_le_add_left (by linarith [Nat.mul_le_mul_right (roundingEnergy y) pairs]) _
  case cost =>
    have g_pos : 0 < g := (countingCost_pos _).trans_le (counts.thick.trans counts.cost_ge)
    unfold Plan.cost
    linarith [Nat.le_mul_of_pos_right (64 * c + 74) g_pos]

end Superlinear
