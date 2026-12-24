import OptimalRounds.FourWords.Shears
import Shared.Algebra.Groups.Alternating
import Shared.Algebra.Groups.Primitive

/-!
# One product generates every even permutation (Lemma 9.3(c))

The linear steps, the keys and the single map `x₃ += x₁ x₂` generate all even permutations of the blocks.

The paper passes to the bits of the words. Here the argument stays in the field. A commutator multiplies the added
function by a word, so the group adds to one word any polynomial in two others, and in particular the indicator of a
point. One more commutator gives a map that moves only `2 q` blocks. Two such maps can have just one block in common,
and then their commutator is a 3-cycle. The group is doubly transitive, so Jordan's theorem applies.
-/

noncomputable section
namespace OptimalRounds.FourWords
open AESIndependence Equiv

variable {F : Type} [Field F] [CharP F 2] {H : Subgroup (Perm (Block F))}

/-- A group that contains the linear steps treats all words alike. -/
theorem exchange_words (linear : SL F ≤ H) (j k : Fin 4) {i : Fin 4} {φ : Block F → F} {c : F} (h : shear i φ c ∈ H) :
    shear (swap j k i) (fun x => φ fun l => x (swap j k l)) c ∈ H := by
  have exchange := linear (permuteWords_mem_SL (swap j k))
  rw [← H.mul_mem_cancel_right exchange, ← permuteWords_mul_shear]
  exact mul_mem exchange h

theorem translations_le (linear : SL F ≤ H) (key : Tv 3 (fun _ => 1) ≤ H) : translations (Block F) ≤ H := by
  rintro _ ⟨u, rfl⟩
  have word (i : Fin 4) : shear i (fun _ => 1) (u i) ∈ H := by
    simpa using exchange_words linear 3 i (key (shear_mem (u i)))
  convert mul_mem (mul_mem (word 0) (word 1)) (mul_mem (word 2) (word 3))
  compute_words

/-- The affine maps take any two distinct blocks to `(0, 0, 0, 0)` and `(1, 1, 1, 1)`. -/
theorem exists_affine_to_zero_one (linear : SL F ≤ H) (keys : translations (Block F) ≤ H) {x y : Block F} (ne : x ≠ y) :
    ∃ g ∈ H, g x = 0 ∧ g y = 1 := by
  obtain ⟨k, differ⟩ := Function.ne_iff.1 ne
  obtain ⟨g, hg, gx, gy⟩ : ∃ g ∈ H, g x = 0 ∧ g y 0 ≠ 0 :=
    ⟨permuteWords F (swap 0 k) * addKey (-x), mul_mem (linear (permuteWords_mem_SL _)) (keys (addKey_mem _)),
      by ext; simp, by simp; grind⟩
  have step (i j : Fin 4) (c : F) : shear i (· j) c ∈ H := linear (root_le_SL i j (shear_mem c))
  have fill (i : Fin 4) := step i 0 ((1 - g y i) / g y 0)
  refine ⟨_, mul_mem (step 0 1 (1 - g y 0)) (mul_mem (fill 1) (mul_mem (fill 2) (mul_mem (fill 3) hg))), ?_, ?_⟩ <;>
    ext i <;> fin_cases i <;> simp [shear_apply, gx, gy]

theorem isPreprimitive_of_affine_le (linear : SL F ≤ H) (keys : translations (Block F) ≤ H) :
    MulAction.IsPreprimitive H (Block F) := by
  refine MulAction.isPreprimitive_of_is_two_pretransitive (MulAction.is_two_pretransitive_iff.2 fun ne ne' => ?_)
  obtain ⟨g, hg, gx, gy⟩ := exists_affine_to_zero_one linear keys ne
  obtain ⟨g', hg', gx', gy'⟩ := exists_affine_to_zero_one linear keys ne'
  exact ⟨⟨g'⁻¹ * g, mul_mem (inv_mem hg') hg⟩, g'.symm_apply_eq.2 (gx.trans gx'.symm),
    g'.symm_apply_eq.2 (gy.trans gy'.symm)⟩

/-- The group contains the map `x₃ += φ(x₁, x₂)`. -/
def Adds (H : Subgroup (Perm (Block F))) (φ : F → F → F) : Prop := shear 3 (fun x => φ (x 1) (x 2)) 1 ∈ H

variable {φ : F → F → F}

/-- The commutator of `x₃ += x₁ x₄` and `x₄ += φ` is `x₃ += x₁ φ`. -/
theorem Adds.word_mul (h : Adds H φ) (linear : SL F ≤ H) (product : Adds H (· * ·)) : Adds H fun y z => y * φ y z :=
  mem_of_commutator (a := shear 3 (fun x => x 1 * x 0) 1) (b := shear 0 (fun x => φ (x 1) (x 2)) 1)
    (exchange_words linear 2 0 product) (exchange_words linear 3 0 h) (by compute_words)

variable [Fintype F] [DecidableEq F]

/-- The indicator of `y = 0` is the polynomial `1 + y ^ (q - 1)`. -/
theorem Adds.if_zero (h : Adds H φ) (linear : SL F ≤ H) (product : Adds H (· * ·)) :
    Adds H fun y z => if y = 0 then φ y z else 0 := by
  have power (d : ℕ) : Adds H fun y z => y ^ d * φ y z := by
    induction d with
    | zero => simpa using h
    | succ d ih => simpa only [pow_succ', mul_assoc] using ih.word_mul linear product
  have indicator (y z : F) : (if y = 0 then φ y z else 0) = 1 * φ y z + 1 * (y ^ (Fintype.card F - 1) * φ y z) := by
    split_ifs with hy
    · simp [hy, Nat.sub_ne_zero_of_lt Fintype.one_lt_card]
    · simp [FiniteField.pow_card_sub_one_eq_one y hy, CharTwo.add_self_eq_zero]
  simpa only [Adds, indicator, shear_mul_shear] using H.mul_mem h (power (Fintype.card F - 1))

/-- A map that moves only `2 q` blocks. -/
def nudge (i j k l : Fin 4) : Perm (Block F) :=
  shear i (fun x => if (x j = 0 ∨ x j = 1) ∧ x k = 0 ∧ x l = 0 then 1 else 0) 1

theorem nudge_mem (linear : SL F ≤ H) (constant : Adds H fun _ _ => 1) (product : Adds H (· * ·)) :
    nudge 3 1 2 0 ∈ H := by
  have one_word := constant.if_zero linear product
  have other_word : Adds H fun _ z => if z = 0 then 1 else 0 := exchange_words linear 1 2 one_word
  refine mem_of_commutator (b := shear 1 (fun x => if x 0 = 0 then 1 else 0) 1) (other_word.if_zero linear product)
    (exchange_words linear 3 1 (exchange_words linear 1 0 one_word)) ?_
  unfold nudge
  compute_words

omit [CharP F 2] in
theorem support_nudges : (nudge (F := F) 3 1 2 0).support ∩ (nudge 0 2 1 3).support = {0} := by
  ext x
  simp [Perm.support, nudge, funext_iff, Fin.forall_fin_succ, shear_apply]
  tauto

/-- **Lemma 9.3(c).** -/
theorem alternating_le (linear : SL F ≤ H) (key : Tv 3 (fun _ => 1) ≤ H) (product : Adds H (· * ·)) :
    alternatingGroup (Block F) ≤ H := by
  have first := nudge_mem linear (key (shear_mem 1)) product
  have second : nudge 0 2 1 3 ∈ H := exchange_words linear 1 2 (exchange_words linear 3 0 first)
  exact Perm.alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem
    (isPreprimitive_of_affine_le linear (translations_le linear key))
    (Perm.isThreeCycle_commutatorElement support_nudges)
    (mul_mem (mul_mem (mul_mem first second) (inv_mem first)) (inv_mem second))

end OptimalRounds.FourWords
