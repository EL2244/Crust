import Shared.Cryptography.Exponential
import Shared.Cryptography.Noise.FixedWeight
import Shared.Cryptography.Noise.LPN
import Shared.Cryptography.Noise.Local
import Shared.Cryptography.Noise.Sanity
import Shared.Sanity.PrimitiveFunctions

/-! # Noisy equations and local functions

This file tests `lpn`, `lwe`, `fixedWeight`, `decoding`, `syndromeDecoding`, `SearchLPN`, `DecisionLPN`, `localFunction`,
`noisyXor`, `distinctTuples` and `plantedLocal`. It gives ranges in which these problems are hard for circuits of every
size, ranges in which they are easy, and the values that the laws take outside the range of their parameters. More on
`lpn` at one length is in `Cryptography/Noise/Sanity`. -/

noncomputable section
namespace Cryptography.Sanity.PrimitiveNoisyEquations
open Complexity Filter Function Matrix
open PrimitiveFunctions (pr_of_card)

variable {X Y : Type} {S : ℕ} {ε : ℝ}

/-! ## Secrets that the sample does not determine -/

/-- If there are too few possible observations `y` to determine the secret `x`, then it is hidden from circuits of every
size. -/
theorem unpredictable_of_few_observations {G : Type} [Bits G] [Bits X] [Bits Y] [Fintype Y] (γ : Law G) (σ : Law X)
    (ν : G → X → Law Y) {p : ℝ} (rare : ∀ x, σ.mass x ≤ p) :
    Unpredictable (γ.bind fun g => σ.bind fun x => (ν g x).map fun y => ((g, y), x)) S (Fintype.card Y * p) := fun A _ => by
  refine γ.ex_le_const fun g => le_trans ?_ (σ.pr_exists_le_card_mul_const (E := fun y x => x = A (g, y)) fun y => rare _)
  refine σ.ex_mono fun x => ?_
  split_ifs with e
  · exact Law.pr_le_one (ν g x) fun y => A (g, y) = x
  · exact ((ν g x).pr_eq_zero (E := fun y => A (g, y) = x) fun y same => e ⟨y, same.symm⟩).le

/-- The search problem of LPN is hard for every size if there are far fewer equations than unknowns. -/
theorem lpn_search_few_equations (k m : ℕ) (η : ℝ) : (lpn k m η).SearchHard S (2 ^ m / 2 ^ k) := by
  have := unpredictable_of_few_observations (S := S) (unif (Matrix (Fin m) (Fin k) F2)) (unif (Str k))
    (fun A s => (bernoulliBits (Fin m) η).map (A *ᵥ s + ·)) fun s => (mass_unif s).le
  exact Unpredictable.mono this le_rfl (le_of_eq (by simp [div_eq_mul_inv]))

/-- Finding the planted error from a syndrome of `r` bits is hard for every size once there are far more than `2 ^ r` errors
of that weight. -/
theorem syndromeDecoding_many_errors {n w : ℕ} (r : ℕ) (le : w ≤ n) :
    Unpredictable (syndromeDecoding r (fixedWeight n w)) S (2 ^ r / n.choose w) := by
  have := unpredictable_of_few_observations (S := S) (unif (Matrix (Fin r) (Fin n) F2)) (fixedWeight n w)
    (fun H e => .pure (H *ᵥ e)) (p := 1 / n.choose w) fun e => by
      rw [mass_fixedWeight le]
      split_ifs
      exacts [le_rfl, by positivity]
  exact Unpredictable.mono this le_rfl (le_of_eq (by simp [div_eq_mul_inv]))

/-- Finding the key of a local function is hard for every size if there are far fewer outputs than key bits. -/
theorem plantedLocal_few_outputs {n m k : ℕ} (tuples : Law (Tuples n m k)) (P : Str k → Law F2) :
    Unpredictable (plantedLocal tuples P) S (2 ^ m / 2 ^ n) := by
  have := unpredictable_of_few_observations (S := S) tuples (unif (Str n))
    (fun G x => Law.pi fun i => P fun j => x (G i j)) fun s => (mass_unif s).le
  exact Unpredictable.mono this le_rfl (le_of_eq (by simp [div_eq_mul_inv]))

/-- If the parities have even length, then the key and its complement give the same samples. So no circuit finds the key
more than half of the time, and a search assumption with the bound 1/2 has content only if it accepts the complement. -/
theorem plantedLocal_even {n m k : ℕ} (tuples : Law (Tuples (n + 1) m k)) (η : ℝ) (even : Even k) :
    Unpredictable (plantedLocal tuples (noisyXor η)) S (1 / 2) := fun A _ => by
  refine tuples.ex_le_const fun G => ?_
  let ν (x : Str (n + 1)) : Law (Str m) := Law.pi fun i => noisyXor η fun j => x (G i j)
  have same (x : Str (n + 1)) : ν (x + 1) = ν x := congrArg Law.pi (funext fun i => by
    have : (k : F2) = 0 := (ZMod.natCast_eq_zero_iff_even).2 even
    simp [noisyXor, Finset.sum_add_distrib, this])
  have flip := ex_unif_equiv (Equiv.addRight (1 : Str (n + 1))) fun x => (ν x).pr fun y => A (G, y) = x
  have both : ((unif (Str (n + 1))).ex fun x => ((ν x).pr fun y => A (G, y) = x + 1) + (ν x).pr fun y => A (G, y) = x) ≤ 1 :=
    Law.ex_le_const _ fun x => by
      rw [← Law.pr_or_of_disjoint _ fun y e e' => by simpa using congrFun (e.symm.trans e') 0]
      exact Law.pr_le_one _ _
  simp only [Equiv.coe_addRight, same] at flip
  rw [Law.ex_add, flip] at both
  show ((unif (Str (n + 1))).ex fun x => (ν x).pr fun y => A (G, y) = x) ≤ 1 / 2
  linarith

/-! ## LPN, LWE and decoding -/

/-- LWE modulo 2 is LPN. -/
theorem lwe_two (k m : ℕ) (η : ℝ) : lwe 2 k m (bernoulliBit η) = lpn k m η := rfl

/-- With uniform errors decision LWE is hard for every size, so a claim about LWE depends on the width of its errors. -/
theorem lwe_uniform_error (q : ℕ) [NeZero q] (k m : ℕ) : (lwe q k m (unif _)).DecisionHard S 0 := by
  rw [NoisyEquations.DecisionHard, NoisyEquations.sample_eq, Law.prod]
  refine .of_eq (Law.bind_congr _ fun A => (Law.bind_congr _ fun s => ?_).trans (Law.bind_const _ _))
  rw [lwe, ← unif_fun]
  exact law_comp (law_add_left (A *ᵥ s)) (Prod.mk A)

/-- Without errors, and with more equations than unknowns, an instance of LWE is far from uniform. -/
theorem lwe_without_error_far (q : ℕ) [NeZero q] (k m : ℕ) :
    1 - (q : ℝ) ^ k / q ^ m ≤ statDist (lwe q k m (.pure 0)).sample (unif _) := by
  let solvable (p : Matrix (Fin m) (Fin k) (ZMod q) × (Fin m → ZMod q)) := ∃ s, p.2 = p.1 *ᵥ s
  have real : (lwe q k m (.pure 0)).sample.pr solvable = 1 := by
    simp only [NoisyEquations.sample_eq, lwe, Law.iid, Law.pi_pure, Law.pr_bind, Law.map_pure]
    exact (Law.ex_congr _ fun A => (Law.ex_congr _ fun s => Law.pr_eq_one_iff.2 fun p hp => by
      obtain rfl : p = _ := by simpa using hp
      exact ⟨s, add_zero _⟩).trans (Law.ex_const _ 1)).trans (Law.ex_const _ 1)
  have ideal : (unif _).pr solvable ≤ (q : ℝ) ^ k / q ^ m := by
    rw [pr_unif_prod]
    exact Law.ex_le_const _ fun A => (Law.pr_exists_le_card_mul_const _ fun s => (pr_unif_eq (A *ᵥ s)).le).trans_eq
      (by simp [div_eq_mul_inv])
  linarith [(close_statDist (lwe q k m (.pure 0)).sample (unif _)).pr_le solvable]

section
open NoisyEquations
variable {k m n w : ℕ} {η : ℝ}

/-- Without errors and unknowns, a sample modulo 3 is zero, and its lowest bit shows it. -/
theorem not_lwe_without_errors (h : (lwe 3 0 1 (.pure 0)).DecisionHard 0 ε) : 1 / 3 ≤ ε := by
  let low : Idx (ZMod 3) := ⟨0, by decide⟩
  have := h (fun p => bit low (p.2 0)) (IsProj.hasCirc (.bit low ((IsProj.apply 0).comp IsProj.id.snd)))
  have ideal : ((lwe 3 0 1 (.pure 0)).matrix.prod (unif (Fin 1 → ZMod 3))).pr (fun p => bit low (p.2 0) = 1) = 1 / 3 := by
    rw [← Law.pr_map _ Prod.snd fun b : Fin 1 → ZMod 3 => bit low (b 0) = 1, Law.prod_map_snd,
      pr_of_card (a := 1) (b := 3) _ (by decide) (by decide)]
    norm_num
  have real : (lwe 3 0 1 (.pure 0)).sample.pr (fun p => bit low (p.2 0) = 1) = 0 := by
    simp only [sample_eq, lwe, Law.iid, Law.pi_pure, Law.map_pure, Law.pr_bind]
    refine (Law.ex_congr _ fun A => (Law.ex_congr _ fun s => ?_).trans (Law.ex_const _ 0)).trans (Law.ex_const _ 0)
    rw [Law.pr_pure, ite_eq_right]
    simp only [Matrix.mulVec, dotProduct, Finset.univ_eq_empty, Finset.sum_empty, Pi.add_apply, add_zero]
    decide
  rw [real, ideal] at this
  norm_num at this
  linarith

/-- A negative noise rate means no noise, and a rate above 1 means that every bit is flipped. -/
theorem lpn_outside_range : (η ≤ 0 → lpn k m η = lpn k m 0) ∧ (1 ≤ η → lpn k m η = lpn k m 1) :=
  ⟨fun h => by simp only [lpn, bernoulliBits, bernoulliBit]; rw [coin_eq_clamp, max_eq_left ((min_le_right _ _).trans h)],
    fun h => by simp only [lpn, bernoulliBits, bernoulliBit]; rw [coin_eq_clamp, min_eq_left h, max_eq_right zero_le_one]⟩

/-- Decoding no errors is LPN without noise. -/
theorem decoding_no_errors : decoding n k 0 = lpn k n 0 := by
  have none : bernoulliBits (Fin n) 0 = .pure 0 := by
    rw [bernoulliBits, bernoulliBit, coin_zero]
    exact Law.pi_pure _
  have zero : fixedWeight n 0 = .pure 0 := Law.ext_mass fun e => by
    simp [mass_fixedWeight n.zero_le, Law.mass_pure, eq_comm (a := (0 : Str n))]
  rw [decoding, lpn, none, zero]

/-- At the rate 1/2 both forms of the LPN assumption hold outright. -/
theorem lpn_assumption_half : DecisionLPN Polynomially (fun _ => 1 / 2) ∧ SearchLPN Polynomially fun _ => 1 / 2 := by
  refine ⟨fun c => .of_forall fun k m _ => lpn_half.mono le_rfl (by positivity), fun c => ?_⟩
  have small : ∀ᶠ k : ℕ in atTop, (1 : ℝ) / 2 ^ k ≤ 1 / (k ^ c : ℕ) :=
    Level.of_le_inv_two_pow (L := Polynomially) (δ := fun k => 1 / 2 ^ k) (.of_forall fun _ => le_rfl) c
  refine small.mono fun k le m _ A _ => le_trans ?_ le
  simp only [planted, lpn, bernoulli_half, Law.pr_bind, Law.pr_map]
  refine Law.ex_le_const _ fun M => ?_
  have shift (s : Str k) : ((unif (Str m)).pr fun e => A (M, Matrix.mulVec M s + e) = s) =
      (unif (Str m)).pr fun b => A (M, b) = s := pr_unif_comp (law_add_left _) fun b => A (M, b) = s
  simp only [shift]
  refine (Law.ex_comm _ _ _).le.trans (Law.ex_le_const _ fun b => ?_)
  exact ((Law.pr_congr _ fun s => eq_comm).trans (pr_unif_eq (A (M, b)))).le.trans (by simp)

end

/-- Without noise the search form of the LPN assumption is false. -/
theorem not_searchLPN_zero : ¬SearchLPN Polynomially fun _ => 0 := fun h => by
  obtain ⟨k, h, large⟩ := ((h 7).and (eventually_ge_atTop 30)).exists
  have five : k ^ 2 ≤ k ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
  have size : 21 * (2 * k) ^ 5 + 2 * k * (2 * k) ≤ k ^ 7 := by
    calc 21 * (2 * k) ^ 5 + 2 * k * (2 * k) = 672 * k ^ 5 + 4 * k ^ 2 := by ring
      _ ≤ 30 ^ 2 * k ^ 5 := by omega
      _ ≤ k ^ 2 * k ^ 5 := by gcongr
      _ = k ^ 7 := by ring
  have few : 2 * k ≤ k ^ 7 := le_trans (by nlinarith) size
  have := lpn_without_noise (Unpredictable.mono (h _ few) size le_rfl) (by omega)
  have half : (2 : ℝ) ^ k / 2 ^ (2 * k) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), ← pow_succ, one_mul]
    exact pow_le_pow_right₀ one_le_two (by omega)
  have small : (1 : ℝ) / (k ^ 7 : ℕ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 3 ≤ k ^ 7))
  linarith

/-- Without noise the decision form of the LPN assumption is false. -/
theorem not_decisionLPN_zero : ¬DecisionLPN Polynomially fun _ => 0 := fun h =>
  not_searchLPN_zero (h.search (c := 1) ((eventually_ge_atTop 2).mono fun k large => ⟨le_rfl, by
    have : (2 : ℝ) ≤ k := by exact_mod_cast large
    rw [pow_one, sub_nonneg]
    exact one_div_le_one_div_of_le two_pos this⟩))

/-- A weight above the length gives a uniform string. -/
theorem fixedWeight_of_lt {n w : ℕ} (lt : n < w) : fixedWeight n w = unif _ :=
  Law.cond_of_pr_eq_zero (Law.pr_eq_zero _ fun e h => by have := hammingNorm_le_card_fintype (x := e); simp at this; omega)

/-- For a weight above the length, decision decoding is hard for every size, so a claim about decoding needs `w ≤ n`. -/
theorem decoding_of_lt {n k w : ℕ} (lt : n < w) : (decoding n k w).DecisionHard S 0 := by
  have : decoding n k w = lpn k n (1 / 2) := by rw [decoding, lpn, fixedWeight_of_lt lt, bernoulli_half]
  exact this ▸ lpn_half

/-! ## Local functions -/

/-- Goldreich's function on a small example: the outputs are `x₂ + x₀ x₁` and `x₀ + x₁ x₁`. -/
theorem localFunction_example (x : Str 3) :
    localFunction (fun z : Str 3 => z 0 + z 1 * z 2) ![![2, 0, 1], ![0, 1, 1]] x = ![x 2 + x 0 * x 1, x 0 + x 1 * x 1] := by
  ext i
  fin_cases i <;> rfl

/-- The noise is added once, after the sum, and it is 1 with the given probability. -/
theorem noisyXor_mass {k : ℕ} {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) (z : Str k) : (noisyXor η z).mass (∑ j, z j + 1) = η := by
  rw [noisyXor, Law.mass_map_of_injective _ (add_right_injective _), mass_bernoulliBit h0 h1, ite_eq_left rfl]

/-- More positions than key bits cannot be distinct, and then the tuples are uniform. -/
theorem distinctTuples_of_lt {n m k : ℕ} [NeZero n] (lt : n < k) : distinctTuples n m k = unif _ := by
  rw [distinctTuples, Law.cond_of_pr_eq_zero (Law.pr_eq_zero _ fun t h => by
    have := Fintype.card_le_of_injective t h; simp at this; omega), ← unif_fun]

/-- The tuples are ordered: of two positions among two key bits, each of the two orders has probability 1/2. -/
theorem distinctTuples_example : (distinctTuples 2 1 2).mass ![![1, 0]] = 1 / 2 := by
  have half : (unif (Fin 2 → Fin 2)).pr Function.Injective = 2 / 4 := pr_of_card _ (by decide) (by decide)
  rw [distinctTuples, Law.iid, Law.mass_pi, Fin.prod_univ_one, Law.mass_cond (by rw [half]; norm_num), half, mass_unif]
  simp [show Function.Injective ![(1 : Fin 2), 0] by decide]
  norm_num

/-- Two equal tuples give equal outputs, and one gate detects that. -/
theorem not_pseudorandom_repeated_tuple {n k : ℕ} (P : Str k → F2) (t : Fin k → Fin n)
    (h : PseudorandomGiven ((plantedLocal (.pure fun _ : Fin 2 => t) fun z => .pure (P z)).map Prod.fst) 1 ε) : 1 / 2 ≤ ε := by
  have := pseudorandomGiven_plantedLocal.1 h (fun p => p.2 0 + p.2 1)
    (IsProj.op (· + ·) ((IsProj.apply 0).comp IsProj.id.snd) ((IsProj.apply 1).comp IsProj.id.snd))
  rw [plantedLocal_pure, Law.pure_bind, law_map, pr_law, Law.pr_eq_zero _ (by simp [localFunction, CharTwo.add_self_eq_zero]),
    ← Law.pr_map _ Prod.snd fun y : Str 2 => y 0 + y 1 = 1, Law.prod_map_snd,
    pr_of_card (a := 2) (b := 4) _ (by decide) (by decide)] at this
  norm_num at this
  linarith

end Cryptography.Sanity.PrimitiveNoisyEquations
