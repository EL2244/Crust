import Shared.Complexity.Bits.Basic
import Shared.Cryptography.Noise.UniformMatrices
import Shared.LinearAlgebra.Numerical
import Shared.Probability.Concentration.HammingBall
import WorstCaseCodes.Converse.Matrices
import WorstCaseCodes.Converse.SelfDualCodes

/-!
# The self-dual code of a symmetric matrix (Lemma 4.1)

A symmetric `ℓ × ℓ` matrix `S` gives a self-dual code of length `2ℓ + 2`. These codes are at least 2/5 of all self-dual
codes, and nearly all of them have linear distance. The paper quotes the distance of a random self-dual code; here it is
proved for a random `S`, from the fact that `S u` is uniform when `u ≠ 0`.
-/

noncomputable section
namespace WorstCaseCodes
open Complexity Cryptography Finset LinearCode Matrix

variable {ℓ : ℕ} {S : Matrix (Fin ℓ) (Fin ℓ) F2}

/-! ## The generator matrix -/

/-- The positions come in two blocks of length `ℓ` and two of length 1. -/
abbrev BlockPosition (ℓ : ℕ) : Type := (Fin ℓ ⊕ Fin ℓ) ⊕ Bool

/-- The word with the given four blocks. -/
def blockWord (x₁ x₂ : Str ℓ) (a b : F2) : BlockPosition ℓ → F2 :=
  Sum.elim (Sum.elim x₁ x₂) fun last => if last then b else a

/-- The matrix `G_S`. With `T = S + L`, its rows are the word of all ones and the rows of `(T, T + I, 1, 0)`. -/
def symmetricGenerator (S : Matrix (Fin ℓ) (Fin ℓ) F2) : Matrix (Option (Fin ℓ)) (BlockPosition ℓ) F2 :=
  of fun row => row.elim (blockWord (fun _ => 1) (fun _ => 1) 1 1) fun i =>
    blockWord ((S + partialSums ℓ) i) (fun j => (S + partialSums ℓ) i j + if j = i then 1 else 0) 1 0

private theorem exists_blockWord (x : BlockPosition ℓ → F2) : ∃ x₁ x₂ a b, blockWord x₁ x₂ a b = x :=
  ⟨fun i => x (.inl (.inl i)), fun i => x (.inl (.inr i)), x (.inr false), x (.inr true),
    by ext ((_ | _) | (_ | _)) <;> rfl⟩

/-- The syndrome of a word depends on `S` only through `T u`, where `u` is the sum of the first two blocks. -/
theorem blockWord_mem_dual {x₁ x₂ : Str ℓ} (u : Str ℓ) (sum : x₁ + x₂ = u) {a b : F2} :
    blockWord x₁ x₂ a b ∈ (ofGenerator (symmetricGenerator S)).dual ↔
      ∑ i, u i + (b + a) = 0 ∧ ∀ i, ((S + partialSums ℓ) *ᵥ u) i + x₂ i + a = 0 := by
  subst sum
  rw [dual_ofGenerator, mem_ofParityCheck, funext_iff, Option.forall]
  unfold symmetricGenerator
  generalize S + partialSums ℓ = T
  simp [mulVec, dotProduct, blockWord, add_mul, mul_add, sum_add_distrib, add_assoc]

private theorem row_mem_dual (S S' : Matrix (Fin ℓ) (Fin ℓ) F2) (i : Fin ℓ) :
    symmetricGenerator S (some i) ∈ (ofGenerator (symmetricGenerator S')).dual ↔ ∀ j, S' j i = S i j := by
  refine (blockWord_mem_dual (fun j => if j = i then 1 else 0)
    (funext fun j => CharTwo.add_cancel_left ((S + partialSums ℓ) i j) _)).trans ?_
  refine (and_iff_right (by simp [CharTwo.add_self_eq_zero])).trans (forall_congr' fun j => ?_)
  simp only [mulVec, dotProduct, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true, Matrix.add_apply, partialSums,
    of_apply]
  generalize S' j i = x, S i j = y
  split_ifs <;> first | omega | (revert x y; decide)

private theorem rows_independent (x : Option (Fin ℓ) → F2) (h : x ᵥ* symmetricGenerator S = 0) : x = 0 := by
  unfold symmetricGenerator at h
  generalize S + partialSums ℓ = T at h
  have last : x none = 0 := by simpa [vecMul, dotProduct, blockWord] using congrFun h (.inr true)
  ext (_ | i)
  · exact last
  have first : ∑ j, x (some j) * T j i = 0 := by simpa [vecMul, dotProduct, blockWord, last] using congrFun h (.inl (.inl i))
  simpa [vecMul, dotProduct, blockWord, last, mul_add, sum_add_distrib, first] using congrFun h (.inl (.inr i))

theorem dual_symmetricGenerator (symmetric : S.IsSymm) :
    (ofGenerator (symmetricGenerator S)).dual = ofGenerator (symmetricGenerator S) := by
  refine (Submodule.eq_of_le_of_finrank_eq (ofGenerator_le.2 ?_) ?_).symm
  · rintro (_ | i)
    · exact (blockWord_mem_dual 0 (LinearBits.add_self _)).2 (by simp [CharTwo.add_self_eq_zero])
    · exact (row_mem_dual S S i).2 (symmetric.apply i)
  · change dim _ = dim _
    rw [dim_dual, dim_ofGenerator rows_independent]
    simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
    omega

/-! ## The code -/

/-- A numbering of the positions. -/
def blockOrder (ℓ : ℕ) : Fin (2 * ℓ + 2) ≃ BlockPosition ℓ := Fintype.equivOfCardEq (by simp [two_mul])

/-- The code that the rows of `G_S` span. -/
def symmetricCode (S : Matrix (Fin ℓ) (Fin ℓ) F2) : BinaryCode (2 * ℓ + 2) :=
  (ofGenerator (symmetricGenerator S)).restrict (blockOrder ℓ)

/-- **Lemma 4.1.** The code is self-dual. -/
theorem symmetricCode_selfDual (S : SymmetricMatrix ℓ) : (symmetricCode S.val).dual = symmetricCode S.val := by
  rw [symmetricCode, dual_restrict_equiv, dual_symmetricGenerator S.2]

/-- **Lemma 4.1.** Different matrices give different codes. -/
theorem symmetricCode_injective : Function.Injective fun S : SymmetricMatrix ℓ => symmetricCode S.val := fun S S' eq => by
  refine Subtype.ext ((Matrix.ext fun i j => ((row_mem_dual S.val S'.val i).1 ?_ j).symm : S.val = S'.valᵀ).trans S'.2)
  rw [dual_symmetricGenerator S'.2, ← restrict_equiv_injective _ eq]
  exact row_mem_ofGenerator _ _

/-- The entries on and below the diagonal can be chosen freely. -/
private theorem le_card_symmetricMatrix (ℓ : ℕ) : ∏ i ∈ range ℓ, 2 ^ (i + 1) ≤ Nat.card (SymmetricMatrix ℓ) := by
  have onto : Function.Surjective fun (S : SymmetricMatrix ℓ) (i : Fin ℓ) (j : Fin (i + 1)) => S.val i (j.castLE i.2) := by
    intro x
    let entry (i j : Fin ℓ) : F2 := if h : j.val < i + 1 then x i ⟨j, h⟩ else 0
    refine ⟨⟨of fun i j => entry (max i j) (min i j), IsSymm.ext fun i j => by simp [max_comm, min_comm]⟩, ?_⟩
    ext i j
    have le : j.castLE i.2 ≤ i := Nat.le_of_lt_succ j.2
    simp only [of_apply, max_eq_left le, min_eq_right le]
    exact dite_eq_left j.2
  refine le_of_eq_of_le ?_ (Nat.card_le_card_of_surjective _ onto)
  simp [Nat.card_eq_fintype_card, Fin.prod_univ_eq_prod_range fun i => 2 ^ (i + 1)]

/-- **Lemma 4.1.** These codes are at least 2/5 of all self-dual codes. -/
theorem card_selfDualCodes_le_symmetric (large : 2 ≤ ℓ) :
    (#(selfDualCodes (2 * ℓ + 2)) : ℝ) ≤ 5 / 2 * Nat.card (SymmetricMatrix ℓ) := by
  have ratio : ∏ i ∈ range ℓ, (1 + (1 / 2 : ℝ) ^ (i + 1)) ≤ 5 / 2 * (1 - (1 / 2) ^ ℓ) := by
    induction ℓ, large using Nat.le_induction with
    | base => norm_num [prod_range_succ]
    | succ ℓ _ ih =>
      rw [prod_range_succ, pow_succ _ ℓ]
      exact (mul_le_mul_of_nonneg_right ih (by positivity)).trans (by linarith [sq_nonneg ((1 / 2 : ℝ) ^ ℓ)])
  calc _ ≤ _ := card_selfDualCodes_le ℓ
    _ = (∏ i ∈ range ℓ, (1 + (1 / 2 : ℝ) ^ (i + 1))) * ∏ i ∈ range ℓ, 2 ^ (i + 1) := by
      rw [← prod_mul_distrib]
      exact prod_congr rfl fun i _ => by rw [add_mul, ← mul_pow]; norm_num
    _ ≤ _ := mul_le_mul (by linarith [pow_pos (one_half_pos (α := ℝ)) ℓ]) (by exact_mod_cast le_card_symmetricMatrix ℓ)
      (prod_nonneg fun _ _ => by positivity) (by norm_num)

/-! ## Minimum distance -/

private theorem law_symmetric_mulVec {u : Str ℓ} (ne : u ≠ 0) : (law fun S : SymmetricMatrix ℓ => S.val *ᵥ u) = unif _ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ne
  refine Noise.law_additive (fun S S' => add_mulVec S.val S'.val u) fun t => ?_
  let δ : Str ℓ := Pi.single i 1
  refine ⟨⟨of fun j k => t j * δ k + δ j * t k + δ j * (t ⬝ᵥ u) * δ k, IsSymm.ext fun j k => ?_⟩, funext fun j => ?_⟩
  · simp only [of_apply]
    ring
  · have one : ∑ k, δ k * u k = 1 := (single_one_dotProduct i u).trans (F2.eq_one_of_ne_zero hi)
    simp only [mulVec, dotProduct, of_apply, add_mul, sum_add_distrib, mul_assoc, ← mul_sum, one, mul_one]
    exact CharTwo.add_cancel_right _ _

/-- A word that is not constant lies in the code with probability at most `2 ^ (-ℓ)`. -/
private theorem pr_mem_symmetric_le {x : BlockPosition ℓ → F2} (varies : ∀ a, x ≠ fun _ => a) :
    ((unif (SymmetricMatrix ℓ)).pr fun S => x ∈ (ofGenerator (symmetricGenerator S.val)).dual) ≤ 1 / 2 ^ ℓ := by
  obtain ⟨x₁, x₂, a, b, rfl⟩ := exists_blockWord x
  by_cases same : x₁ + x₂ = 0
  · refine (Law.pr_eq_zero _ fun S mem => varies a ?_).trans_le (by positivity)
    obtain ⟨rfl, constant⟩ : b = a ∧ ∀ i, x₂ i = a := by
      simpa [LinearBits.add_eq_zero] using (blockWord_mem_dual 0 same).1 mem
    ext ((_ | _) | _) <;> simp [blockWord, LinearBits.add_eq_zero.1 same, constant]
  · refine (Law.pr_mono _ fun S mem => funext fun i => ?_).trans ((pr_eq_of_unif (law_symmetric_mulVec same)
      fun i => -((partialSums ℓ *ᵥ (x₁ + x₂)) i + x₂ i + a)).trans_le (by simp))
    have syndrome := ((blockWord_mem_dual _ rfl).1 mem).2 i
    rw [add_mulVec, Pi.add_apply] at syndrome
    linear_combination syndrome

/-- **Nearly all of these codes have distance at least `n / 10`,** since at most `2 ^ (0.47 n)` words are lighter. -/
theorem pr_symmetricCode_near_le (large : 100 ≤ ℓ) :
    ((unif (SymmetricMatrix ℓ)).pr fun S => ¬(symmetricCode S.val).DistanceAtLeast (1 / 10 * (2 * ℓ + 2 : ℕ))) ≤ 1 / 32 := by
  classical
  have length : (Fintype.card (BlockPosition ℓ) : ℝ) = 2 * ℓ + 2 := by simp [two_mul]
  have large' : (100 : ℝ) ≤ ℓ := by exact_mod_cast large
  let light : Finset (BlockPosition ℓ → F2) := {x | x ≠ 0 ∧ (hammingNorm x : ℝ) ≤ (2 * ℓ + 2) * (1 / 10)}
  have entropy : binaryEntropy (1 / 10) ≤ 47 / 100 := by numerical
  have few : (#light : ℝ) ≤ 2 ^ ((ℓ : ℝ) - (5 : ℕ)) := by
    refine (card_hammingBall_le_two_rpow (p := 1 / 10) (by norm_num) (by norm_num) 0 light fun x hx => ?_).trans
      (Real.rpow_le_rpow_of_exponent_le one_le_two (by rw [length]; nlinarith))
    rw [hammingDist_zero_right, length]
    exact (mem_filter.1 hx).2.2
  have varies : ∀ x ∈ light, ∀ a, x ≠ fun _ => a := by
    rintro _ hx a rfl
    obtain ⟨ne, weight⟩ := (mem_filter.1 hx).2
    have full : hammingNorm (fun _ : BlockPosition ℓ => a) = Fintype.card (BlockPosition ℓ) := by
      simp [hammingNorm, show a ≠ 0 from fun zero => ne (zero ▸ rfl)]
    rw [full, length] at weight
    linarith
  calc _ ≤ (unif (SymmetricMatrix ℓ)).pr fun S => ∃ x ∈ light, x ∈ (ofGenerator (symmetricGenerator S.val)).dual := by
        refine Law.pr_mono _ fun S => not_imp_comm.1 fun none => distance_restrict_equiv _ fun x mem ne => ?_
        refine le_of_not_gt fun lt => none ⟨x, mem_filter.2 ⟨mem_univ _, ne, ?_⟩, (dual_symmetricGenerator S.2).ge mem⟩
        push_cast at lt
        linarith
    _ ≤ #light * (1 / 2 ^ ℓ) := Law.pr_exists_mem_le_card_mul _ _ fun x hx => pr_mem_symmetric_le (varies x hx)
    _ ≤ 2 ^ ((ℓ : ℝ) - (5 : ℕ)) * (1 / 2 ^ ℓ) := mul_le_mul_of_nonneg_right few (by positivity)
    _ = 1 / 32 := by
      rw [Real.rpow_sub two_pos, Real.rpow_natCast, Real.rpow_natCast]
      field_simp
      norm_num

end WorstCaseCodes
