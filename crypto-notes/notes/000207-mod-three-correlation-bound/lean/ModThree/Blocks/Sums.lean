import ModThree.Statements
import ModThree.Blocks.OneBlock
import ModThree.Blocks.Chains
import ModThree.Background.Waves

/-! # Sums of functions on separate blocks (Theorem 5.1) -/

noncomputable section

namespace ModThree

open Finset Algebra Kronecker Real
open scoped BigOperators

variable {I J K : Type} [Field K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {d k D : ℕ}

theorem HasLeadingPart.const_mul {ι : Type} {g : (ι → Bool) → K} {N : Matrix I I K} (h : HasLeadingPart g D N) (c : K) :
    HasLeadingPart (c • g) D (c • N) := by
  obtain ⟨b, deg, vars, raises, rfl⟩ := h
  exact ⟨b, deg, vars, by rw [map_smul]; exact ⟨raises.smul c, leadingPart_smul c⟩⟩

/-- **Step 2.** In the basis of products, the leading part of a sum over blocks is the sum of the leading parts. -/
theorem HasLeadingPart.add_blocks {β : Fin (k + 1) → Type} [∀ i, Fintype (β i)] {f : (β 0 → Bool) → K}
    {g : ((Σ i : Fin k, β i.succ) → Bool) → K} {N : Matrix I I K} {M : Matrix J J K}
    (hf : HasLeadingPart f D N) (hg : HasLeadingPart g D M) :
    HasLeadingPart ((fun x => f (splitFirst β x).1) + fun x => g (splitFirst β x).2) D (N ⊗ₖ 1 + 1 ⊗ₖ M) := by
  classical
  obtain ⟨b₁, deg₁, vars₁, raises₁, rfl⟩ := hf
  obtain ⟨b₂, deg₂, vars₂, raises₂, rfl⟩ := hg
  refine ⟨productBasis (splitFirst β) b₁ b₂, sumDeg deg₁ deg₂, fun ⟨i, j⟩ => ?_, ?_⟩
  · cases i using Fin.cases with
    | zero => exact leftMulMatrix_fst (splitFirst β) b₁ b₂ (fun x => bit (x j)) ▸ (vars₁ j).kronecker .one
    | succ i => exact leftMulMatrix_snd (splitFirst β) b₁ b₂ (fun x => bit (x ⟨i, j⟩)) ▸ Raises.one.kronecker (vars₂ ⟨i, j⟩)
  · rw [map_add, leftMulMatrix_fst, leftMulMatrix_snd, leadingPart_add, raises₁.leadingPart_kronecker .one (add_zero _),
      Raises.one.leadingPart_kronecker raises₂ (zero_add _), leadingPart_one, leadingPart_one]
    exact ⟨(raises₁.kronecker .one).add (Raises.one.kronecker raises₂), rfl⟩

variable {p : ℕ} [prime : Fact p.Prime]

/-- **Steps 1 to 3.** The sum `∑ cᵢ fᵢ` has a leading part in which nearly all chains have the full length `p`. -/
theorem all_blocks (pos : 0 < D) {β : Fin k → Type} [∀ i, Fintype (β i)] (f : ∀ i, (β i → Bool) → Bool) {c : Fin k → ZMod p}
    (nonzero : ∀ i, c i ≠ 0) {r : Fin k → ℝ} (hr : ∀ i, r i ≤ gain (ZMod p) D (f i)) :
    0 ≤ ∏ i, decay p (r i) ∧ ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (M : Matrix I I (ZMod p)),
      HasLeadingPart (fun x => ∑ i, c i * bit (f i (block i x))) D M ∧ LongChains M (∏ i, decay p (r i)) := by
  induction k with
  | zero =>
    refine ⟨by simp, _, inferInstance, inferInstance, 0, ⟨Module.finBasis _ _, 0, fun s => s.1.elim0, ?_⟩,
      by simpa using longChains_zero⟩
    have flat (A : Matrix (Fin (Module.finrank (ZMod p) (((Σ i, β i) → Bool) → ZMod p))) _ (ZMod p)) : Raises 0 A 0 := nofun
    exact ⟨(flat _).mono (by omega), (flat _).leadingPart_eq_zero (by omega)⟩
  | succ k ih =>
    obtain ⟨nonneg, J, _, _, M, leading, long⟩ := ih (fun i => f i.succ) (fun i => nonzero i.succ) fun i => hr i.succ
    obtain ⟨I, _, _, N, first, square, rank⟩ := one_block (ZMod p) pos (f 0)
    replace rank := (mul_le_mul_of_nonneg_right (hr 0) (Nat.cast_nonneg _)).trans rank
    have half : r 0 ≤ 1 / 2 := by
      have pairs : (2 * N.rank : ℝ) ≤ Fintype.card I := by
        exact_mod_cast (Nat.le_add_left _ _).trans_eq (unpaired_add square)
      exact le_of_mul_le_mul_right (a := (Fintype.card I : ℝ)) (by linarith) (by simp [first.card_eq])
    simp only [Fin.prod_univ_succ, Fin.sum_univ_succ]
    have sum := (first.const_mul (c 0)).add_blocks (β := β) leading
    exact ⟨mul_nonneg (decay_nonneg prime.out.two_le half) nonneg, I × J, inferInstance, inferInstance, _, sum,
      long.step nonneg (by simp [square]) (by rwa [Matrix.rank_smul (nonzero 0)])⟩

/-- **Step 4: the exponential sum.** If `Z` takes no value with probability above `m`, then `|E ζ^Z| ≤ pm - 1`. -/
theorem norm_character_le {Ω : Type} [Fintype Ω] [Nonempty Ω] (Z : Ω → ZMod p) {m : ℝ} (flat : ∀ a, dens {x | Z x = a} ≤ m) :
    ‖𝔼 x, ZMod.stdAddChar (Z x)‖ ≤ p * m - 1 := by
  have cancel : ∑ a : ZMod p, ZMod.stdAddChar a = 0 := by simpa using AddChar.sum_mulShift 1 (ZMod.isPrimitive_stdAddChar p)
  have by_value : 𝔼 x, ZMod.stdAddChar (Z x) = ∑ a, dens {x | Z x = a} * ZMod.stdAddChar a := by
    simp [Fintype.expect_eq_sum_div_card, ← sum_fiberwise' univ Z ZMod.stdAddChar, nnratCast_dens, sum_div, div_mul_eq_mul_div]
  calc _ = ‖∑ a, (m - dens {x | Z x = a} : ℝ) * ZMod.stdAddChar a‖ := by simp [sub_mul, ← mul_sum, cancel, by_value]
    _ ≤ ∑ a, (m - dens {x | Z x = a}) := norm_sum_le_of_le _ fun a _ => by
        rw [norm_mul, AddChar.norm_apply, mul_one, Complex.norm_of_nonneg (sub_nonneg.2 (flat a))]
    _ = _ := by
        rw [sum_sub_distrib, ← NNRat.cast_sum, ← dens_eq_sum_dens_fiberwise (by simp)]
        simp

/-- Theorem 5.1, with any lower bounds `r i` in place of the quantities `r(fᵢ)`. -/
theorem norm_character_blocks_le {β : Fin k → Type} [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
    (f : ∀ i, (β i → Bool) → Bool) {c : Fin k → ZMod p} (nonzero : ∀ i, c i ≠ 0) {r : Fin k → ℝ}
    (hr : ∀ i, r i ≤ gain (ZMod p) (d + 1) (f i)) {P : ((Σ i, β i) → Bool) → ZMod p} (hP : HasCubeDegreeLE P d) :
    ‖𝔼 x, ZMod.stdAddChar (P x + ∑ i, c i * bit (f i (block i x)))‖ ≤ (p - 1) * ∏ i, decay p (r i) := by
  obtain ⟨-, I, _, _, M, leading, long⟩ := all_blocks d.succ_pos f nonzero hr
  generalize ∏ i, decay p (r i) = ϑ at *
  have p_pos : (0 : ℝ) < p := by exact_mod_cast prime.out.pos
  refine (norm_character_le _ (m := 1 / p + (1 - 1 / p) * ϑ) fun a => ?_).trans_eq (by field_simp; ring)
  -- The rank of the leading part forces `Z - a` to be non-zero at many points.
  have rank := (long 1 prime.out.pos).trans (Nat.cast_le.2 (pow_one M ▸ leading.rank_le (hP.sub (.const a))))
  have one : quantumDim p 1 = 1 := by
    have := one_le_quantumDim one_pos prime.out.one_lt
    simp only [quantumDim, Nat.cast_one, mul_one] at this ⊢
    exact (div_self_le_one _).antisymm this
  have size : Fintype.card I = Fintype.card ((Σ i, β i) → Bool) := by simp [leading.card_eq]
  rw [size, ← le_div_iff₀' (by exact_mod_cast Fintype.card_pos)] at rank
  simp only [one, hammingNorm, Pi.add_apply, sub_add_eq_add_sub, sub_ne_zero, Nat.cast_one] at rank
  rw [dens_agree, hammingDist]
  linarith

/-- **Theorem 5.1.** -/
theorem sums_on_blocks : SumsOnBlocks := fun _ _ _ _ _ f _ _ nonzero hP =>
  norm_character_blocks_le f nonzero (fun _ => le_rfl) hP

end ModThree
