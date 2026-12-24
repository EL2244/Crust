import ThreeXors.Compression.RunningTime.CircuitForOneEntry
import ThreeXors.Pads.TwoPartDecomposition.MasksAndLookupMatrices
import ThreeXors.PublicKeys.PathHiding.PuncturingNodeKey

/-! # Small subsets and parity checks

A set of at most 2^l · θ elements has at most 2^(θ(l+2)) subsets of size at most θ (`ballSt`, Lemma 12.15(b)). By a
union bound, some linear map with θ(l+2)+1 outputs vanishes on no nonzero string of weight at most θ (`checkSt`,
Lemma 12.16). -/

open scoped Classical

noncomputable section
namespace Pke.LookupMatrices
open Finset

/-- The bound `(1 + 1/P) ^ n ≤ 4 ^ θ` for `n ≤ P θ`, with the denominators cleared. -/
theorem one_add_pow_le {P n θ : ℕ} (hP : 0 < P) (h : n ≤ P * θ) : (1 + P) ^ n ≤ P ^ n * 2 ^ (θ * 2) := by
  have p : (0 : ℝ) < P := Nat.cast_pos.2 hP
  -- Over the reals, 1 + 1/P ≤ exp (1/P) and exp (1/2) ≤ 2.
  have half : Real.exp (1 / 2) ≤ 2 := by
    have a := Real.add_one_le_exp (-(1 / 2))
    have b := Real.exp_add (1 / 2) (-(1 / 2))
    have c := Real.exp_pos (1 / 2)
    rw [add_neg_cancel, Real.exp_zero] at b
    nlinarith
  have a : (1 + P : ℝ) ≤ P * Real.exp (1 / P) := by
    have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1 / P)) p.le
    rw [mul_add, mul_one_div_cancel p.ne', mul_one] at this
    exact this
  have b : Real.exp (1 / P) ^ n ≤ 2 ^ (θ * 2) := by
    have hn : (n : ℝ) ≤ P * θ := by exact_mod_cast h
    calc _ = Real.exp (n * (1 / P)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp ((θ * 2 : ℕ) * (1 / 2)) := by
          rw [Real.exp_le_exp, mul_one_div, div_le_iff₀ p]
          push_cast
          linarith
      _ = Real.exp (1 / 2) ^ (θ * 2) := Real.exp_nat_mul _ _
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le half _
  have c : (1 + P : ℝ) ^ n ≤ P ^ n * 2 ^ (θ * 2) :=
    calc _ ≤ (P * Real.exp (1 / P)) ^ n := pow_le_pow_left₀ (by positivity) a _
      _ = P ^ n * Real.exp (1 / P) ^ n := mul_pow ..
      _ ≤ _ := mul_le_mul_of_nonneg_left b (by positivity)
  exact_mod_cast c

/-- Each small subset contributes a large term to the binomial expansion of `(1 + 2 ^ l) ^ card I`. -/
theorem ballSt : FewSmallSubsets := by
  intro I _ _ l θ h
  have hP := Nat.two_pow_pos l
  have e := Fintype.prod_add (R := ℕ) (fun _ : I => 1) fun _ => 2 ^ l
  simp only [prod_const, one_pow, one_mul, card_univ] at e
  have a : #(univ.filter fun E : Finset I => #E ≤ θ) * (2 ^ l) ^ Fintype.card I ≤
      (1 + 2 ^ l) ^ Fintype.card I * (2 ^ l) ^ θ := by
    rw [e, sum_mul, card_filter, sum_mul]
    refine sum_le_sum fun E _ => ?_
    split_ifs with hE
    · rw [one_mul, ← pow_add]
      exact Nat.pow_le_pow_right hP (by have := card_add_card_compl E; omega)
    · rw [zero_mul]; exact Nat.zero_le _
  refine Nat.le_of_mul_le_mul_right (a.trans ((Nat.mul_le_mul_right _ (one_add_pow_le hP h)).trans (le_of_eq ?_)))
    (Nat.pow_pos (n := Fintype.card I) hP)
  rw [mul_add, pow_add, ← pow_mul 2 l θ, mul_comm l θ]
  ring

/-- A random matrix rarely annihilates a fixed nonzero string, and there are few strings of low weight. -/
theorem checkSt : ParityChecksExist := by
  intro I _ _ l θ h
  classical
  -- A string of low weight is determined by its support.
  let s : Finset (I → F2) := univ.filter fun x => x ≠ 0 ∧ #(univ.filter fun i => x i ≠ 0) ≤ θ
  have hs : #s ≤ 2 ^ (θ * (l + 2)) := by
    refine le_trans (card_le_card_of_injOn (fun x => univ.filter fun i => x i ≠ 0) (fun x hx => ?_) fun x _ y _ e => ?_)
      (ballSt I l θ h)
    · exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, (mem_filter.1 (mem_coe.1 hx)).2.2⟩)
    · funext i
      have : x i ≠ 0 ↔ y i ≠ 0 := by simpa using Finset.ext_iff.1 e i
      revert this
      generalize x i = a
      generalize y i = b
      revert a b
      decide
  -- A union bound over these strings.
  have rare : Rare 1 fun H : Fin (θ * (l + 2) + 1) → I → F2 => ∃ x ∈ s, ∀ y, x ⬝ᵥ H y = 0 :=
    Rare.exists_mem s hs fun x hx => le_of_eq (by rw [pr_orthogonal (mem_filter.1 hx).2.1, Fintype.card_fin, add_comm])
  obtain ⟨H, hH⟩ := exists_not_of_rare rare
  refine ⟨Matrix.mulVecLin (Matrix.of H), fun x hx light => ?_⟩
  by_contra ne
  refine hH ⟨x, mem_filter.2 ⟨mem_univ _, ne, light⟩, fun y => ?_⟩
  rw [dotProduct_comm]
  exact congrFun hx y

end Pke.LookupMatrices
