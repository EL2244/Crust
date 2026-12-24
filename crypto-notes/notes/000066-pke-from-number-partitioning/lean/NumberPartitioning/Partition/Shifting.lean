import NumberPartitioning.Partition.Rounding
import NumberPartitioning.Background.Polynomial

/-!
# A signed sum of prescribed size (Step 1 of Section 5.4)

There are few integers for a relation to land on, so two calls of the solver often land on the same one, and their difference
is nearly zero. To get a sum of size `τ` instead, one number is secretly shifted by `τ` before the first call. The shifted
block is still uniform, so the solver cannot avoid that number on purpose.
-/

noncomputable section
namespace NumberPartitioning
open Complexity Cryptography Finset

/-- Two independent good samples often have the same label, if there are few labels. -/
theorem sq_pr_le_pr_same_label {α β : Type} (μ : Law α) {good : α → Prop} (label : α → β) {labels : Finset β}
    (mem : ∀ a, good a → label a ∈ labels) :
    μ.pr good ^ 2 ≤ #labels * (μ.prod μ).pr fun v => good v.1 ∧ good v.2 ∧ label v.1 = label v.2 := by
  classical
  have split {γ : Type} (ν : Law γ) (E : γ → Prop) (f : γ → β) (mem : ∀ c, E c → f c ∈ labels) :
      ν.pr E = ∑ b ∈ labels, ν.pr fun c => f c = b ∧ E c := by
    simp only [Law.pr_eq, ← Law.ex_sum]
    exact Law.ex_congr _ fun c => by by_cases h : E c <;> simp [h, mem c]
  rw [split μ good label mem, split (μ.prod μ) _ (fun v => label v.1) fun v h => mem _ h.1]
  refine sq_sum_le_card_mul_sum_sq.trans (le_of_eq (congrArg _ (sum_congr rfl fun b _ => ?_)))
  rw [sq, ← Law.pr_prod_and]
  exact Law.pr_congr _ fun v => by grind

namespace Shifting
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G q τ η : ℕ} [NeZero G] [NeZero q]

/-- The shift by `τ` at one position, upwards or downwards. -/
def shift (τ : ℕ) (c : ι × Bool) : ι → ZMod G := Pi.single c.1 ((if c.2 then τ else -τ : ℤ) : ZMod G)

/-- The difference of signed sums on two blocks. -/
def difference (x x' : ι → Coeff 1) : ι ⊕ ι → Coeff 1 := Sum.elim x fun i => -x' i

/-- Run `F` on two blocks, after taking `v` off the first, and subtract the results. -/
def trial (F : (ι → ZMod G) → Law (ι → Coeff 1)) (v : ι → ZMod G) (A : ι ⊕ ι → ZMod G) : Law (ι ⊕ ι → Coeff 1) :=
  ((F fun i => A (.inl i) - v i).prod (F fun i => A (.inr i))).map fun x => difference x.1 x.2

/-- What `F` sees and does is independent of the shift. -/
theorem experiment_trial (F : (ι → ZMod G) → Law (ι → Coeff 1)) (v : ι → ZMod G) : experiment (trial F v) =
    ((experiment F).prod (experiment F)).map fun e => (Sum.elim (e.1.1 + v) e.2.1, difference e.1.2 e.2.2) := by
  have blocks : (law fun A : (ι → ZMod G) × (ι → ZMod G) => Sum.elim (A.1 + v) A.2) = unif _ :=
    law_bijective (Function.bijective_iff_has_inverse.2 ⟨fun A => (fun i => A (.inl i) - v i, fun i => A (.inr i)),
      fun A => by simp, fun A => by ext (_ | _) <;> simp⟩)
  refine Law.ext' fun φ => ?_
  rw [experiment, Law.ex_bind, ← ex_unif_comp blocks, ex_unif_pair]
  refine Law.ex_congr _ fun A => ?_
  simp only [trial, Sum.elim_inl, Sum.elim_inr, Pi.add_apply, add_sub_cancel_right]
  exact Law.ex_comm (unif _) (F A) _

/-- At a position that the sum uses, one of the two shifts does not wrap around, and changes the sum by `τ`. -/
theorem exists_shift (small : 2 * τ ≤ G) (A : ι → ZMod G) {x : ι → Coeff 1} (nonzero : ∃ i, (x i).val ≠ 0) :
    ∃ c, (signedSum x (A + shift τ c) - signedSum x A).natAbs = τ := by
  obtain ⟨i, used⟩ := nonzero
  have lt := (A i).val_lt
  refine ⟨(i, decide ((A i).val + τ < G)), ?_⟩
  have moved (δ : ℤ) (lower : 0 ≤ (A i).val + δ) (upper : (A i).val + δ < G) : ((A i + δ).val : ℤ) = (A i).val + δ := by
    rw [← Int.emod_eq_of_lt lower upper, ← ZMod.val_intCast, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [signedSum, signedSum, ← sum_sub_distrib,
    sum_eq_single_of_mem i (mem_univ i) fun j _ ne => by simp [shift, ne], ← mul_sub, Int.natAbs_mul,
    show (x i).val.natAbs = 1 by have := (x i).bounded; omega, one_mul, Pi.add_apply, shift, Pi.single_eq_same]
  simp only [decide_eq_true_eq]
  split_ifs <;> rw [moved _ (by omega) (by omega)] <;> omega

/-- Some fixed shift gives a signed sum of size about `τ` with probability `1 / (8 M²)`. -/
theorem exists_good_shift [Nonempty ι] {F : (ι → ZMod G) → Law (ι → Coeff 1)} (small : 2 * τ ≤ G)
    (tolerance : Fintype.card ι * G ≤ η * q) (works : 9 / 10 ≤ (experiment F).pr fun e => IsRelation (rounded q e.1) e.2) :
    ∃ c, 1 / (8 * Fintype.card ι ^ 2) ≤
      (experiment (trial F (shift τ c))).pr fun e => IsAbout τ (2 * η) (signedSum e.2 e.1) := by
  classical
  have M : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.2 Fintype.card_pos
  let both := (experiment F).prod (experiment F)
  let Agree (e : ((ι → ZMod G) × (ι → Coeff 1)) × (ι → ZMod G) × (ι → Coeff 1)) : Prop :=
    IsRelation (rounded q e.1.1) e.1.2 ∧ IsRelation (rounded q e.2.1) e.2.2 ∧
      nearestInteger q e.1.2 e.1.1 = nearestInteger q e.2.2 e.2.1
  -- Both calls succeed, with the same integer.
  have agree : 1 / (4 * Fintype.card ι) ≤ both.pr Agree := by
    have same : _ ≤ _ * both.pr Agree := (pow_le_pow_left₀ (by norm_num) works 2).trans
      (sq_pr_le_pr_same_label (experiment F) (fun e => nearestInteger q e.2 e.1) fun _ => nearestInteger_mem)
    rw [show #(Icc (-Fintype.card ι : ℤ) (Fintype.card ι)) = 2 * Fintype.card ι + 1 by rw [Int.card_Icc]; omega] at same
    push_cast at same
    rw [div_le_iff₀ (by linarith)]
    linarith [mul_le_mul_of_nonneg_right M (both.pr_nonneg Agree)]
  -- Then one of the 2 M shifts works.
  have lucky (e) : (if Agree e then 1 else 0) * (1 / (Fintype.card ι * 2)) ≤ (unif (ι × Bool)).pr fun c =>
      IsAbout τ (2 * η) (signedSum (difference e.1.2 e.2.2) (Sum.elim (e.1.1 + shift τ c) e.2.1)) := by
    split_ifs with h
    · obtain ⟨c, shifted⟩ := exists_shift small e.1.1 h.1.1
      have first := near_nearestInteger h.1 tolerance
      have second := near_nearestInteger h.2.1 tolerance
      rw [h.2.2] at first
      refine le_trans (by simp [mass_unif]) (Law.mass_le_pr _ (a := c) ?_)
      rw [show signedSum (difference e.1.2 e.2.2) (Sum.elim (e.1.1 + shift τ c) e.2.1) =
        signedSum e.1.2 (e.1.1 + shift τ c) - signedSum e.2.2 e.2.1 by
          simp only [signedSum, difference, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Coeff.val_neg, neg_mul,
            sum_neg_distrib, sub_eq_add_neg], IsAbout]
      omega
    · exact (zero_mul _).trans_le (Law.pr_nonneg _ _)
  obtain ⟨c, best⟩ := (unif (ι × Bool)).exists_ex_le fun c =>
    (experiment (trial F (shift τ c))).pr fun e => IsAbout τ (2 * η) (signedSum e.2 e.1)
  have mean := both.ex_mono lucky
  rw [Law.ex_mul_const, ← Law.pr_eq] at mean
  refine ⟨c, le_trans ?_ (mean.trans (le_trans (le_of_eq ?_) best))⟩
  · generalize (Fintype.card ι : ℝ) = n at M agree ⊢
    exact le_trans (le_of_eq (by field_simp; ring)) (mul_le_mul_of_nonneg_right agree (by positivity))
  · simp only [experiment_trial]
    exact Law.ex_comm _ _ _

end Shifting

/-- **Step 1.** With two calls to a solver for `M` numbers, a circuit finds a signed sum of size about `τ` with probability
`1 / (8 M²)`. -/
theorem sum_of_prescribed_size : ∃ c : ℕ, ∀ (m G q M s η τ : ℕ) [NeZero G] [NeZero q], 2 ≤ m → G ≤ 2 ^ m → M ≤ s →
    20 * M * q ≤ G → M * G ≤ η * q → 2 * τ ≤ G → HasSolver q M 1 (1 / 20) s →
      FindsSum G (Fin M ⊕ Fin M) τ (2 * η) (1 / (8 * M ^ 2)) (s * m ^ c) := by
  apply Exists.intro
  intro m G q M s η τ _ _ hm hG hM fine tolerance small solver
  have M_pos := solver.length_pos (by norm_num)
  have : Nonempty (Fin M) := ⟨⟨0, M_pos⟩⟩
  have hq : q ≤ 2 ^ m := ((Nat.le_mul_of_pos_left q (by omega)).trans fine).trans hG
  obtain ⟨S, size, fails⟩ := solver
  have works : 9 / 10 ≤ (experiment fun A : Fin M → ZMod G => S (rounded q A)).pr fun e =>
      IsRelation (rounded q e.1) e.2 := by
    have loss : (Fintype.card (Fin M) : ℝ) * (q / G) ≤ 1 / 20 := by
      rw [Fintype.card_fin, ← mul_div_assoc, div_le_iff₀ (Nat.cast_pos.2 (NeZero.pos G))]
      linarith [show (20 * M * q : ℝ) ≤ G by exact_mod_cast fine]
    linarith [successRate_le_rounded (G := G) S, failureRate_eq S]
  obtain ⟨c, often⟩ := Shifting.exists_good_shift (η := η) small (by rwa [Fintype.card_fin]) works
  rw [Fintype.card_fin] at often
  refine ⟨_, ?_, often⟩
  have rounding : HasCirc (rounded (ι := Fin M) (G := G) q) _ := hasCirc_family fun i =>
    hasCirc_rescale (b := 0) hG hq hq (Nat.zero_le _) hG (hasCirc_wiring (IsProj.apply i))
  have call := size.comp enoughGates rounding
  apply Shared.Quantum.HasQCirc.mono
  · apply Shared.Quantum.HasQCirc.map enoughGates
    · apply Shared.Quantum.HasQCirc.prod enoughGates
      · apply call.comp enoughGates
        circuit []
      · apply call.comp enoughGates
        circuit []
    · apply (hasCirc_wiring (IsProj.id.fst.sumElim IsProj.id.snd)).comp₂ (φ := Sum.elim)
      · circuit []
      · circuit [hasCirc_lookUp (Neg.neg : Coeff 1 → Coeff 1)]
  · polynomial [hM, len_zmod_le hq, len_zmod_le hG, Coeff.len_le 1, (Coeff.card_eq (K := 1)).le]

end NumberPartitioning
