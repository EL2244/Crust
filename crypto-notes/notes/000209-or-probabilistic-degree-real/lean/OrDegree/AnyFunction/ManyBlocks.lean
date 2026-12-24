import OrDegree.AnyFunction.Composition
import OrDegree.AnyFunction.Sensitivity
import OrDegree.Construction
import OrDegree.LowerBound

/-!
# A function with many sensitive blocks is nearly as hard as OR

With one variable for each sensitive block, the function agrees with OR on the inputs of weight `0` and `1`. Random samples
reduce OR to that case. This is where Theorem 1.2 enters Corollary 1.3.
-/

namespace OrDegree

open Finset Real

variable {ι : Type} [Fintype ι] [DecidableEq ι] (F : Type*) [Field F] {f g : (ι → Bool) → Bool} {s t : ℕ}

/-- The function `g` is `0` at the origin and `1` at its neighbors. -/
def LikeORNearOrigin (g : (ι → Bool) → Bool) : Prop := g origin = false ∧ ∀ i, g (· = i) = true

theorem SensitiveBlocks.exists_likeOR {x : ι → Bool} {𝓑 : Finset (Finset ι)} (h : SensitiveBlocks f x 𝓑) :
    ∃ g : (𝓑 → Bool) → Bool, LikeORNearOrigin g ∧ pdeg F (1 / 3) g ≤ pdeg F (1 / 3) f := by
  let flipped (y : 𝓑 → Bool) : Finset ι := {i | ∃ B : 𝓑, y B ∧ i ∈ B.val}
  have linear (i : ι) : HasCubeDegreeLE (fun y => (bit (flipOn x (flipped y) i) : F)) 1 := by
    refine (hasCubeDegreeLE_of_dependsOn {B : 𝓑 | i ∈ B.val} fun y y' agree => ?_).mono (card_le_one.2 ?_)
    · have same : i ∈ flipped y ↔ i ∈ flipped y' := by
        simp only [flipped, mem_filter, mem_univ, true_and] at agree ⊢
        exact exists_congr fun B => and_congr_left fun hB => by rw [agree B hB]
      simp only [flipOn, same]
    · exact fun B hB B' hB' =>
        Subtype.ext (h.disjoint.elim_finset B.2 B'.2 i (mem_filter.1 hB).2 (mem_filter.1 hB').2)
  refine ⟨fun y => xor (f x) (f (flipOn x (flipped y))), ⟨by simp [flipped, origin], fun B => ?_⟩, ?_⟩
  · simpa [flipped] using (h.sensitive B B.2).symm
  · exact (pdeg_xor_le F (by norm_num) _ _).trans ((pdeg_substitute_le F (by norm_num) f _ linear).trans_eq (mul_one _))

/-- Apply `g` to `16 s` samples, which cover the `s` scales, and take the OR of the results. Both that OR and the error
reduction for `g` cost a factor of `O(t)`, where `t` is about `log s`. -/
theorem LikeORNearOrigin.pdeg_OR_le (hg : LikeORNearOrigin g) (hs : Fintype.card ι < 2 ^ s) (ht : 256 * s < 2 ^ t) :
    pdeg F (1 / 3) (OR ι) ≤ 288 * t ^ 2 * pdeg F (1 / 3) g := by
  have inner (A : ι → Bool) : pdeg F (1 / 2 ^ t) (fun x => g fun i => A i && x i) ≤ 18 * t * pdeg F (1 / 3) g :=
    (pdeg_substitute_le F (by positivity) g _ fun i => hasCubeDegreeLE_comp_apply (fun b => bit (A i && b)) i).trans
      ((mul_one _).trans_le (pdeg_amplify_le F g t))
  have outer : pdeg F (1 / 2 ^ 4) (OR (Fin s × Fin (4 * 4))) ≤ t * 16 :=
    pdeg_OR_le_classical F (by simp only [Fintype.card_prod, Fintype.card_fin]; omega) 4
  have close (x : ι → Bool) :
      ((samples ι 1 s 4).pr fun A => OR _ (fun a => g fun i => A a i && x i) ≠ OR ι x) ≤ 1 / 2 ^ 4 := by
    cases value : OR ι x
    · have zero : g (fun _ => false) = false := hg.1
      simp [OR_eq_false.1 value, origin, zero]
    obtain ⟨i, hi⟩ := OR_eq_true.1 value
    refine (Law.pr_mono _ fun A wrong a ⟨j, alone⟩ => wrong (OR_eq_true.2 ⟨a, ?_⟩)).trans
      (pr_none_isolates_le (x := x) one_pos (card_pos.2 ⟨i, by simpa⟩) (by simpa using hs) 4)
    exact (congrArg g (funext fun i => by simp only [← alone, Bool.decide_eq_true])).trans (hg.2 j)
  have composed := pdeg_le_of_random F (by positivity) _ _ (fun A : Fin s × Fin (4 * 4) → ι → Bool =>
    pdeg_comp_le F (ε := 1 / 2 ^ 4) (by positivity) (by positivity) (OR _) _ fun a => inner (A a)) close
  refine (pdeg_anti (by positivity) ?_).trans (composed.trans ((Nat.mul_le_mul_right _ outer).trans_eq (by ring)))
  have : (Fintype.card (Fin s × Fin (4 * 4)) : ℝ) * (1 / 2 ^ t) ≤ 1 / 16 := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num), Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact_mod_cast (by omega : s * (4 * 4) * 16 ≤ 1 * 2 ^ t)
  linarith

/-- The logarithm of the block sensitivity is at most the probabilistic degree, up to a factor `O((log log n)²)`. -/
theorem logb_blockSensitivity_le [CharZero F] (f : (ι → Bool) → Bool) (hs : Fintype.card ι < 2 ^ s)
    (ht : 256 * s < 2 ^ t) : logb 2 (blockSensitivity f) ≤ 3300 * (288 * t ^ 2 * pdeg F (1 / 3) f : ℕ) := by
  obtain few | many := lt_or_ge (blockSensitivity f) 2
  · exact (logb_nonpos one_lt_two (Nat.cast_nonneg _) (mod_cast Nat.le_of_lt_succ few)).trans (by positivity)
  obtain ⟨x, 𝓑, blocks, size⟩ := exists_sensitiveBlocks f
  obtain ⟨g, hg, easier⟩ := blocks.exists_likeOR F
  rw [← Fintype.card_coe] at size
  have hard := logb_le_pdeg_OR F (size ▸ many)
  have reduction := (hg.pdeg_OR_le F (size ▸ (blockSensitivity_le_card f).trans_lt hs) ht).trans
    (Nat.mul_le_mul_left _ easier)
  rw [size]
  linarith [(Nat.cast_le (α := ℝ)).2 reduction]

end OrDegree
