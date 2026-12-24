import DecodingToLWE.Preliminaries.Probability.Conditioning
import DecodingToLWE.Preliminaries.Probability.Independence
import Shared.Algebra.Codes.Volume

/-! # Sparse vectors

The two kinds of sparse errors, over any finite set of positions: a uniform vector of a given weight, as in decoding, and
independent entries that are usually zero, as in LPN. -/

noncomputable section
namespace DecodingToLWE
open Classical
open Fintype (card)
variable {R m ι κ : Type} [Zero R] [Fintype m] [Fintype ι] [Fintype κ]

/-! ## Weight -/

section
variable [DecidableEq R]

theorem hammingNorm_sumElim (e : ι → R) (v : κ → R) : hammingNorm (Sum.elim e v) = hammingNorm e + hammingNorm v := by
  simp only [hammingNorm_eq_sum, Fintype.sum_sum_type]; rfl

/-- `hammingNorm_comp_equiv` with the composition written out. -/
theorem hammingNorm_reindex (e : m → R) (π : κ ≃ m) : hammingNorm (fun i => e (π i)) = hammingNorm e :=
  hammingNorm_comp_equiv π e

/-- Two vectors of the same weight have the same support up to a permutation. -/
theorem exists_perm_of_weight_eq {x y : m → R} (h : hammingNorm y = hammingNorm x) :
    ∃ ρ : m ≃ m, ∀ i, x (ρ i) = 0 ↔ y i = 0 := by
  have e : {i // y i ≠ 0} ≃ {i // x i ≠ 0} := Fintype.equivOfCardEq (by rwa [Fintype.card_subtype, Fintype.card_subtype])
  exact ⟨e.extendSubtype, fun i => not_iff_not.1 ⟨not_imp_not.1 (e.extendSubtype_not_mem i), e.extendSubtype_mem i⟩⟩

/-! ## A uniform vector of a given weight -/

variable (R m) in
/-- The uniform distribution on the vectors of weight `t`, if there are any. -/
def exactWeight [Finite R] (t : ℕ) : Law (m → R) := (unif (m → R)).cond (hammingNorm · = t)

/-- A uniform vector of integers, of which `w` are 1 and the others are 0. -/
def ones (M : Type) [Fintype M] (w : ℕ) : Law (M → ℤ) := (fun v j => ((v j).val : ℤ)) <$> exactWeight (ZMod 2) M w

variable [Fintype R] [Nontrivial R] {t : ℕ}

private theorem sphere_nonempty (h : t ≤ card m) : (Finset.univ.filter fun e : m → R => hammingNorm e = t).Nonempty := by
  rw [← Finset.card_pos, Code.card_hammingNorm_eq]
  exact mul_pos (Nat.choose_pos h) (pow_pos (Nat.sub_pos_of_lt Fintype.one_lt_card) _)

theorem pr_weight_pos (h : t ≤ card m) : 0 < (unif (m → R)).pr (hammingNorm · = t) :=
  pr_unif_pos (by simpa using Finset.filter_nonempty_iff.1 (sphere_nonempty (R := R) h))

/-- Over `q` symbols there are (N choose t) (q - 1) ^ t vectors of length N and weight `t`. -/
theorem exactWeight_mass (h : t ≤ card m) (e : m → R) :
    (exactWeight R m t).mass e = if hammingNorm e = t then (((card m).choose t : ℝ) * (Nat.card R - 1) ^ t)⁻¹ else 0 := by
  rw [exactWeight, unif_cond _ (sphere_nonempty h), mass_unifOn, Code.card_hammingNorm_eq]
  simp [Nat.cast_pred Fintype.card_pos]

end

/-! ## An entry that is usually zero -/

/-- Zero with probability `1 - p`, and otherwise a uniform non-zero element. -/
def sparseEntry (R : Type) [Zero R] [Finite R] (p : ℝ) : Law R := do
  if ← coin p then (unif R).cond (· ≠ 0) else pure 0

variable [Finite R] [Nontrivial R] {p : ℝ}

theorem sparseEntry_mass (p0 : 0 ≤ p) (p1 : p ≤ 1) (x : R) :
    (sparseEntry R p).mass x = if x = 0 then 1 - p else p / (Nat.card R - 1) := by
  have large : (1 : ℝ) < Nat.card R := Nat.one_lt_cast.2 Finite.one_lt_card
  have := (sub_pos.2 large).ne'
  have nonzero : (unif R).pr (· ≠ 0) = 1 - (Nat.card R : ℝ)⁻¹ := by rw [pr_not _ (· = (0 : R)), pr_eq, unif_mass]
  have mixture (f : R → ℝ) : (sparseEntry R p).ex f = p * ((unif R).cond (· ≠ 0)).ex f + (1 - p) * f 0 := by
    simp [sparseEntry, ex_coin p0 p1]
  rw [← pr_eq, Law.pr, mixture, ← Law.pr, pr_eq, Law.mass_cond (pr_unif_pos (exists_ne 0)), nonzero, unif_mass]
  by_cases h : x = 0
  · simp [h]
  · rw [ite_eq_left h, ite_eq_right h, ite_eq_right (Ne.symm h)]; field_simp; ring

theorem pr_sparseEntry (p0 : 0 ≤ p) (p1 : p ≤ 1) : (sparseEntry R p).pr (· ≠ 0) = p := by
  rw [pr_not _ (· = (0 : R)), pr_eq, sparseEntry_mass p0 p1, ite_eq_left rfl]; ring

end DecodingToLWE
