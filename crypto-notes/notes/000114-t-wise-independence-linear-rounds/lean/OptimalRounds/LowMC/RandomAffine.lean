import OptimalRounds.LowMC.AffineFunctions
import Shared.Algebra.Counting.RandomMatrix

/-!
# Conditioning on an invertible matrix

The output bits of a uniform element of `Γ_y` are independent uniform affine functions, conditioned on the matrix being
invertible. The conditioning raises a probability by a factor of at most 3.47, and by much less if the event ignores
some of the bits. This is where the constant `c₀` comes from.
-/

noncomputable section
namespace OptimalRounds.LowMC
open Finset Function

variable {ι : Type} [Fintype ι] [DecidableEq ι] {I Y : Finset ι}

theorem pr_independent_linearParts (J : Finset Y) :
    ((unif (ι → affine Y)).pr fun a => LinearIndependent (ZMod 2) fun j : J => linearPart Y (a j)) =
      independentFraction 2 #Y #J := by
  let rows : (ι → affine Y) →+ J → Y → ZMod 2 := .mk' (fun a j => linearPart Y (a j)) fun a b => by
    funext j k
    simp only [linearPart, Pi.add_apply, Submodule.coe_add]
    ring
  have onto : Surjective rows := fun w => by
    choose φ mem linear using exists_linearPart_eq (Y := Y)
    have injective : Injective fun j : J => j.1.1 := Subtype.val_injective.comp Subtype.val_injective
    exact ⟨fun i => ⟨φ (extend (fun j : J => j.1.1) w 0 i), mem _⟩,
      funext fun j => (linear _).trans (injective.extend_apply w 0 j)⟩
  refine (pr_unif_comp (law_of_surjective rows onto) fun w => LinearIndependent (ZMod 2) w).trans ?_
  simpa using pr_linearIndependent (K := ZMod 2) (ι := J) (V := Y → ZMod 2)

/-- An event that depends only on the output bits in `I` loses only the probability that `#I` rows are independent. -/
theorem pr_affineOn_le (sub : I ⊆ Y) {event : (ι → Point ι → ZMod 2) → Prop}
    (depends : ∀ a a', (∀ i ∈ I, a i = a' i) → event a → event a')
    {c : ℝ} (price : 1 ≤ c * independentFraction 2 #Y #I) :
    ((unif (affineOn Y)).pr fun η => event fun i => pull η.1 (bit i)) ≤
      c * (unif (ι → affine Y)).pr fun a => event fun i => a i := by
  classical
  set p := (unif (affineOn Y)).pr fun η => event fun i => pull η.1 (bit i)
  let J : Finset Y := I.subtype (· ∈ Y)
  have size : #J = #I := by rw [card_subtype, filter_true_of_mem sub]
  -- Uniform affine functions stay uniform when they are read through `η`.
  have invariant (η : affineOn Y) : ((unif (ι → affine Y)).pr fun a => event fun i => pull η.1 (a i)) =
      (unif (ι → affine Y)).pr fun a => event fun i => a i := by
    let through (a : ι → affine Y) (i : ι) : affine Y := ⟨pull η.1 (a i), pull_mem_affine η.2 (a i).2⟩
    have injective : Injective through := fun a b same => funext fun i => Subtype.ext <| by
      simpa [through, pull_pull] using congrArg (fun a : ι → affine Y => pull η.1⁻¹ (a i)) same
    exact pr_unif_comp (law_bijective injective.bijective_of_finite) fun a => event fun i => a i
  -- Independent ones, read through a uniform `η`, are distributed like output bits of `η`.
  have transitive (a : ι → affine Y) (independent : LinearIndependent (ZMod 2) fun j : J => linearPart Y (a j)) :
      p ≤ (unif (affineOn Y)).pr fun η => event fun i => pull η.1 (a i) := by
    obtain ⟨γ, hγ, bits⟩ := exists_mem_affineOn (fun i => (a i).2) independent
    refine (pr_unif_comp (law_mul_left (⟨γ, hγ⟩ : affineOn Y)) _).symm.trans_le (Law.pr_mono _ fun η => depends _ _ ?_)
    exact fun i hi => by rw [← bits ⟨i, sub hi⟩ (mem_subtype.2 hi), pull_pull]; rfl
  have compare : independentFraction 2 #Y #I * p ≤ (unif (ι → affine Y)).pr fun a => event fun i => a i := by
    rw [← size, ← pr_independent_linearParts, Law.pr_eq, ← Law.ex_mul_const,
      ← (unif (affineOn Y)).ex_const (Law.pr _ _), ← Law.ex_congr _ invariant]
    refine le_trans (Law.ex_mono _ fun a => ?_) (Law.ex_comm _ _ _).le
    split_ifs with independent
    · exact (one_mul p).trans_le (transitive a independent)
    · exact (zero_mul p).trans_le (Law.pr_nonneg _ _)
  have fraction := independentFraction_nonneg (n := #Y) (k := #I) le_rfl
  calc p ≤ c * independentFraction 2 #Y #I * p := le_mul_of_one_le_left (Law.pr_nonneg _ _) price
    _ ≤ _ := mul_assoc c _ p ▸ mul_le_mul_of_nonneg_left compare (by nlinarith)

/-- Random rows over two elements are independent with probability above `1 / 3.47`. -/
theorem one_le_mul_independentFraction {m k : ℕ} (large : 10 ≤ m) (h : k ≤ m) :
    1 ≤ 3.47 * independentFraction 2 m k := by
  have square : 1 + 2 * (1 / 2 ^ m) ≤ 3.47 * independentFraction 2 m m := by
    clear h
    induction m, large using Nat.le_induction with
    | base => norm_num [independentFraction, prod_range_succ]
    | succ m large ih =>
      have small : (1 / 2 ^ m : ℝ) ≤ 1 / 2 ^ 1 := by gcongr <;> [norm_num; omega]
      have positive : (0 : ℝ) < 1 / 2 ^ m := by positivity
      rw [independentFraction_succ_succ two_ne_zero, pow_succ, ← div_div]
      generalize (1 / 2 ^ m : ℝ) = x at *
      nlinarith
  have fewer : Antitone (independentFraction 2 m) := antitone_nat_of_succ_le fun k => by
    rw [independentFraction_succ]
    exact mul_le_of_le_one_right (independentFraction_nonneg le_rfl) (sub_le_self _ (by positivity))
  linarith [fewer h, show (0 : ℝ) < 1 / 2 ^ m by positivity]

end OptimalRounds.LowMC
