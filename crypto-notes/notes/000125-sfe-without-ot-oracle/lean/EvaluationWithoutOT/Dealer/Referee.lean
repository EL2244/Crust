import EvaluationWithoutOT.Dealer.Density

/-!
# The referee makes the backup bits independent (Lemma 8.3(a))

In each step the referee either is silent or discloses all the bits that have been dealt. Given his statements and what
the dealer has published, the bits that are still hidden are uniform.
-/

noncomputable section
namespace EvaluationWithoutOT.Dealer
open Finset

variable (d : Dealer) {x y : Session} {i m v : ℕ} {z z' : Bits} {ρ ρ' : Finset ℕ}

/-! ## What the referee says -/

/-- The bits of the phases below `v`, as the set of those that are 1. -/
def pattern (v : ℕ) (z : Bits) : Finset (Role × ℕ) := (univ ×ˢ range v).filter fun c => z c.1 c.2

theorem agreeBelow_pattern (v : ℕ) (z : Bits) : AgreeBelow v (fun j w => (j, w) ∈ pattern v z) z := fun j w hw => by
  simp [pattern, hw, -Fintype.univ_bool]

theorem pattern_eq_iff : pattern v z = pattern v z' ↔ AgreeBelow v z z' :=
  ⟨fun h => (agreeBelow_pattern v z).symm.trans (h ▸ agreeBelow_pattern v z'),
    fun h => filter_congr fun c hc => by rw [h _ _ (mem_range.1 (mem_product.1 hc).2)]⟩

theorem pattern_mem (h : v ≤ d.W + 1) (z : Bits) : pattern v z ∈ (univ ×ˢ range (d.W + 1)).powerset :=
  mem_powerset.2 ((filter_subset ..).trans (by gcongr))

/-- The steps in which the referee of the session `x` would speak, if the backup bits were `z`. -/
def decisions (z : Bits) (x : Session) : Finset ℕ :=
  (range (2 * d.W)).filter fun m => x (.referee m (pattern (dealt (m + 1)) z)) ≠ 1

/-- The steps in which he does speak. -/
def speaks (x : Session) : Finset ℕ := d.decisions (backup x) x

theorem mem_decisions : m ∈ d.decisions z x ↔ m < 2 * d.W ∧ x (.referee m (pattern (dealt (m + 1)) z)) ≠ 1 := by
  rw [decisions, mem_filter, mem_range]

/-- He looks only at the bits that have been dealt. -/
theorem mem_decisions_congr (h : AgreeBelow (dealt (m + 1)) z z') : m ∈ d.decisions z x ↔ m ∈ d.decisions z' x := by
  rw [mem_decisions, mem_decisions, pattern_eq_iff.2 h]

theorem decisions_congr (h : AgreeBelow (d.W + 1) z z') : d.decisions z x = d.decisions z' x :=
  filter_congr fun m hm => by
    rw [pattern_eq_iff.2 (h.mono (u := dealt (m + 1)) (by have := mem_range.1 hm; unfold dealt; omega))]

theorem speaks_congr (secrets : ∀ a : Addr, a.Secret → x a = y a) (coins : ∀ m z, x (.referee m z) = y (.referee m z)) :
    d.speaks x = d.speaks y := Finset.ext fun m => by
  rw [speaks, speaks, mem_decisions, mem_decisions, backup_congr secrets, coins]

theorem pr_mem_decisions (hm : m < 2 * d.W) (z : Bits) :
    d.service.sessionLaw.pr (m ∈ d.decisions z ·) = 1 - d.silence m z := by
  have law : d.service.sessionLaw.map (· (.referee m (pattern (dealt (m + 1)) z))) = bitLaw (d.silence m z) :=
    (randomCells_map_of_mem d.cellLaw (mem_union_right _ (mem_image.2 ⟨(m, _), mem_product.2
      ⟨mem_range.2 hm, d.pattern_mem (v := dealt (m + 1)) (by unfold dealt; omega) z⟩, rfl⟩))).trans
      (congrArg bitLaw (d.silence_congr (agreeBelow_pattern _ z)))
  obtain ⟨low, high⟩ := d.silence_bounds hm z
  have speak := pr_bitLaw ((sq_nonneg _).trans low) high (· ≠ 1)
  rw [← law] at speak
  simpa [mem_decisions, hm] using speak

/-- What the referee has said by the stage `i`, if he speaks in the steps `ρ`. -/
def statements (ρ : Finset ℕ) (i : ℕ) (z : Bits) (m : ℕ) : Option (Finset (Role × ℕ)) :=
  if m < i ∧ m ∈ ρ then some (pattern (dealt (m + 1)) z) else none

theorem statements_eq_iff : statements ρ i z = statements ρ' i z' ↔
    ∀ m < i, (m ∈ ρ ↔ m ∈ ρ') ∧ (m ∈ ρ → AgreeBelow (dealt (m + 1)) z z') := by
  refine funext_iff.trans (forall_congr' fun m => ?_)
  by_cases h : m < i <;> by_cases h₁ : m ∈ ρ <;> by_cases h₂ : m ∈ ρ' <;> simp [statements, h, h₁, h₂, pattern_eq_iff]

/-! ## The bits that he has not disclosed are uniform -/

/-- Up to a constant factor, the probability that the bits dealt are those of `z` and that the referee speaks in the
steps `ρ`. -/
def weight (ρ : Finset ℕ) (i : ℕ) (z : Bits) : ℝ :=
  d.density i z * ∏ m ∈ range i, if m ∈ ρ then 1 - d.silence m z else d.silence m z

theorem weight_eq (hi : i ≤ 2 * d.W) (ρ : Finset ℕ) (z : Bits) : d.weight ρ i z =
    4 ^ dealt i * d.service.sessionLaw.pr fun x => Ongoing i z x ∧ ∀ m ∈ range i, (m ∈ ρ ↔ m ∈ d.decisions z x) := by
  rw [d.indep.pr_and (dependsOn_ongoing i z) fun x y e => by simp only [mem_decisions, fun m s => e (.referee m s) id],
    d.indep.pr_forall (range i) (T := fun m => {.referee m (pattern (dealt (m + 1)) z)})
      (fun m _ x y e => by simp only [mem_decisions, e _ rfl])
      (fun m _ n _ a (h : a = _) (h' : a = _) => (Addr.referee.inj (h.symm.trans h')).1),
    ← mul_assoc, ← density_eq]
  refine congrArg _ (prod_congr rfl fun m hm => ?_)
  have := d.pr_mem_decisions (Nat.lt_of_lt_of_le (mem_range.1 hm) hi) z
  by_cases h : m ∈ ρ
  · simp only [h, ite_true, true_iff, this]
  · simp only [h, ite_false, false_iff, Law.pr_not, this, sub_sub_cancel]

/-- The weight depends only on the bits that the referee has disclosed, since each silence multiplies it by a
constant. -/
theorem weight_congr (hi : i ≤ 2 * d.W) (h : ∀ m < i, m ∈ ρ → AgreeBelow (dealt (m + 1)) z z') :
    d.weight ρ i z = d.weight ρ i z' := by
  induction i with
  | zero => simp only [weight, range_zero, prod_empty, density_zero]
  | succ i ih =>
    by_cases speak : i ∈ ρ
    · have agree := h i (Nat.lt_succ_self i) speak
      rw [weight, weight, d.density_congr agree]
      exact congrArg _ (prod_congr rfl fun m hm => by rw [d.silence_congr (agree.mono (dealt_mono (mem_range.1 hm)))])
    · have silent (z) : d.weight ρ (i + 1) z = d.evenness i * d.weight ρ i z := by
        rw [weight, weight, prod_range_succ, ite_eq_right speak, ← mul_assoc (d.evenness i), ← d.density_mul_silence hi z]
        ring
      rw [silent, silent, ih (by omega) fun m hm => h m (by omega)]

/-- At the stage `i`, the dealer has published and the referee has said the same things in the two sessions. -/
structure SameRecord (i : ℕ) (x y : Session) : Prop where
  time : min (x .time) (i / 2) = min (y .time) (i / 2)
  past : AgreeBelow (i / 2) (backup x) (backup y)
  said : statements (d.speaks x) i (backup x) = statements (d.speaks y) i (backup y)

variable {d} in
/-- Once `τ` has been published, so has the outcome, and with it every backup bit. -/
theorem SameRecord.backup_eq (h : d.SameRecord i x y) (passed : x .time < i / 2) : backup x = backup y := by
  funext j v
  have time : y .time = x .time := by have := h.time; omega
  by_cases early : v < x .time
  · exact h.past j v (by omega)
  · simpa only [backup, time, early, Nat.lt_irrefl, ite_false] using h.past j _ passed

/-- Until then, the weight gives the probability of the record together with any bits that fit it. -/
theorem weight_eq_pr_sameRecord (hi : i ≤ 2 * d.W) (ongoing : i / 2 ≤ x .time) (past : AgreeBelow (i / 2) (backup x) z)
    (said : ∀ m < i, m ∈ d.speaks x → AgreeBelow (dealt (m + 1)) (backup x) z) : d.weight (d.speaks x) i z =
      4 ^ dealt i * d.service.sessionLaw.pr fun y => d.SameRecord i x y ∧ AgreeBelow (dealt i) (backup y) z := by
  rw [d.weight_eq hi]
  refine congrArg _ (Law.pr_congr _ fun y => ⟨fun ⟨⟨time, agree⟩, same⟩ => ⟨?_, agree⟩, fun ⟨h, agree⟩ => ?_⟩)
  · refine ⟨by omega, past.trans (agree.symm.mono (by unfold dealt; omega)), statements_eq_iff.2 fun m hm => ?_⟩
    have agree := agree.symm.mono (dealt_mono hm)
    exact ⟨(same m (mem_range.2 hm)).trans (d.mem_decisions_congr agree), fun h => (said m hm h).trans agree⟩
  · exact ⟨⟨by have := h.time; omega, agree⟩, fun m hm => (statements_eq_iff.1 h.said m (mem_range.1 hm)).1.trans
      (d.mem_decisions_congr (agree.mono (dealt_mono (mem_range.1 hm))))⟩

/-- **Lemma 8.3(a).** Given the record of the session `x`, all combinations of possible backup bits of the one role and
possible backup bits of the other are equally likely. -/
theorem pr_sameRecord (hi : i ≤ 2 * d.W) (possible : ∀ j, ∃ y, d.SameRecord i x y ∧ z j = backup y j) :
    (d.service.sessionLaw.pr fun y => d.SameRecord i x y ∧ AgreeBelow (dealt i) (backup y) z) =
      d.service.sessionLaw.pr fun y => d.SameRecord i x y ∧ AgreeBelow (dealt i) (backup y) (backup x) := by
  choose y record bits using possible
  rcases Nat.lt_or_ge (x .time) (i / 2) with passed | ongoing
  · rw [show z = backup x from funext fun j => by rw [bits, (record j).backup_eq passed]]
  have past : AgreeBelow (i / 2) (backup x) z := fun j => bits j ▸ (record j).past j
  have said (m) (hm : m < i) (speak : m ∈ d.speaks x) : AgreeBelow (dealt (m + 1)) (backup x) z :=
    fun j => bits j ▸ (statements_eq_iff.1 (record j).said m hm).2 speak j
  refine mul_left_cancel₀ (by positivity : (4 : ℝ) ^ dealt i ≠ 0) ?_
  rw [← d.weight_eq_pr_sameRecord hi ongoing past said,
    ← d.weight_eq_pr_sameRecord hi ongoing (.refl _ _) fun _ _ _ => .refl _ _, d.weight_congr hi said]

end EvaluationWithoutOT.Dealer
