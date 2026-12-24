import OneHardCode.Definitions
import OneHardCode.Blocks.Reductions
import OneHardCode.Rules.Circuits
import Shared.Cryptography.Noise.LPN
import Shared.Cryptography.Noise.FixedWeight
import Shared.Probability.RandomLinear
import Shared.Probability.Concentration.Binomial
import Shared.LinearAlgebra.GrowthTactic

/-!
# From LPN to decoding

The syndrome of the noise of LPN is pseudorandom, so the noise is hard to find. It has its expected weight with probability at least
`1 / (n + 1)`, and given its weight it is uniform.

The paper starts from one noise rate, in linear dimension, and adds errors by Lemma 7.7(b). Here LPN is given at all rates, and more
noise is added before passing to syndromes.
-/

namespace OneHardCode
open Complexity Cryptography Matrix Filter

variable {n r t S T : ℕ} {ε : ℝ}

/-- A decoder would predict one more bit of the syndrome. -/
theorem hard_to_decode {χ : Law (Str n)} (h : (syndromeDecoding (r + 1) χ).map Prod.fst ≈[T, ε] unif _)
    (size : (2 * (n * n + S) + 1) * ((r + 1) * n + (r + 1) + (n * n + S) + 1) ≤ T) :
    Unpredictable (syndromeDecoding r χ) S (2 * ε) := by
  intro A circuit
  let guess (x : Mat (r + 1) n × Str (r + 1)) := x.1 0 ⬝ᵥ A (x.1.submatrix Fin.succ id, fun i => x.2 i.succ)
  have test : Ands (fun x : Mat (r + 1) n × Str (r + 1) => x.2 0 + guess x) _ :=
    (Ands.affine fun x : Mat (r + 1) n × Str (r + 1) => x.2 0).add
      ((Ands.affine fun x : Mat (r + 1) n × Str (r + 1) => x.1 0).map₂ ((Ands.of_hasCirc circuit).pre
        fun x : Mat (r + 1) n × Str (r + 1) => (x.1.submatrix Fin.succ id, fun i => x.2 i.succ)) (· ⬝ᵥ ·))
  have advantage := h _ (test.hasCirc.mono (by simpa using size))
  have ideal : ((unif _).pr fun x : Mat (r + 1) n × Str (r + 1) => x.2 0 + guess x = 1) = 1 / 2 := by
    have : (law fun x : Mat (r + 1) n × Str (r + 1) => x.2 0 + guess x) = unif F2 := law_prod_const fun H =>
      (law_finCons _).trans ((Law.bind_comm (unif F2) (unif (Str r))
        fun b y => .pure (b + H 0 ⬝ᵥ A (H.submatrix Fin.succ id, y))).trans
        ((Law.bind_congr _ fun _ => law_add_right _).trans (Law.bind_const _ _)))
    simpa using pr_eq_of_unif this 1
  have real : (((syndromeDecoding (r + 1) χ).map Prod.fst).pr fun x => x.2 0 + guess x = 1) =
      (syndromeDecoding r χ).ex fun p => if A p.1 = p.2 then 0 else 1 / 2 := by
    have rows : (law fun p : Mat r n × Str n => Matrix.of (Fin.cons p.2 p.1 : Fin (r + 1) → Str n)) = unif _ :=
      law_bijective (((Equiv.prodComm _ _).trans (Fin.consEquiv fun _ => Str n)).trans Matrix.of).bijective
    simp only [syndromeDecoding, Law.pr_map, Law.pr_bind, Law.ex_bind, Law.ex_map]
    rw [← ex_unif_comp rows, ex_unif_pair]
    refine Law.ex_congr _ fun H => ((Law.pr_prod (unif (Str n)) χ fun p => p.1 ⬝ᵥ p.2 + p.1 ⬝ᵥ A (H, H *ᵥ p.2) = 1).symm.trans
      (Law.pr_prod' _ _ _)).trans (χ.ex_congr fun e => ?_)
    split_ifs with right
    · simp [right, F2.module_add_self]
    · have differ : e + A (H, H *ᵥ e) ≠ 0 := mt LinearBits.add_eq_zero.1 (Ne.symm right)
      simpa [dotProduct_add] using pr_eq_of_unif (_root_.law_dotProduct_left differ) 1
  rw [ideal, real, Law.ex_ite] at advantage
  linarith [(abs_le.1 advantage).1]

/-- Independent errors have exactly their mean weight with probability at least `1 / (n + 1)`. -/
theorem randomCodeIsHard_of_bernoulli (h : Unpredictable (syndromeDecoding r (bernoulliBits (Fin n) (t / n))) S ε) (le : t ≤ n) :
    RandomCodeIsHard n r t S ((n + 1) * ε) := by
  have p0 : (0 : ℝ) ≤ t / n := by positivity
  have p1 : (t / n : ℝ) ≤ 1 := div_le_one_of_le₀ (Nat.cast_le.2 le) n.cast_nonneg
  have likely := Noise.le_mass_binomial le
  have pos := lt_of_lt_of_le (by positivity) likely
  rw [RandomCodeIsHard, ← bernoulli_cond_weight p0 p1 pos]
  rw [← Fintype.card_fin n, ← bernoulli_map_hammingNorm (by simpa) (by simpa), Fintype.card_fin, Law.mass_map] at likely pos
  refine fun A circuit => le_trans ?_ (mul_le_mul_of_nonneg_left (h A circuit) (by positivity))
  simp only [syndromeDecoding, Law.pr_bind, Law.pr_map, ← Law.ex_const_mul]
  refine Law.ex_mono _ fun H => (Law.pr_cond_le pos _).trans ?_
  exact (div_le_div_of_nonneg_left (Law.pr_nonneg _ _) (by positivity) likely).trans_eq (by rw [div_div_eq_mul_div]; ring)

/-- **Corollary 7.8,** for all numbers of rows and of errors at once. It uses LPN in dimension `n ^ φ`, with `φ` close to 1. -/
theorem decoding_of_all_rates (lpn : ∀ φ : ℝ, 0 < φ → φ < 1 → DecisionLPN Polynomially fun k => (k : ℝ) ^ (-φ)) {ρ δ : ℝ}
    (rate : ρ < 1) (pos : 0 < δ) :
    Polynomially fun n S ε => ∀ r t : ℕ, r ≤ ρ * n → (n : ℝ) ^ δ ≤ t → t ≤ n / 2 → RandomCodeIsHard n r t S ε := fun c => by
  obtain ⟨φ, half, less, close⟩ : ∃ φ : ℝ, 1 / 2 < φ ∧ φ < 1 ∧ 1 - δ / 2 ≤ φ :=
    ⟨max (3 / 4) (1 - δ / 2), lt_max_of_lt_left (by norm_num), max_lt (by norm_num) (by linarith), le_max_right _ _⟩
  have φ0 : 0 < φ := by linarith
  have gap : 0 < 1 - ρ := by linarith
  have top : Tendsto (fun n : ℕ => ⌈(n : ℝ) ^ φ⌉₊) atTop atTop := by growth
  have large : ∀ᶠ n : ℕ in atTop, 16 ≤ n ∧ (3 * ⌈(n : ℝ) ^ φ⌉₊ + 1 : ℝ) ≤ (1 - ρ) * n ∧ n ≤ ⌈(n : ℝ) ^ φ⌉₊ ^ 2 ∧
    n ^ (2 * c + 6) ≤ 2 ^ ⌈(n : ℝ) ^ φ⌉₊ := by growth
  filter_upwards [top.eventually (lpn φ φ0 less (2 * (2 * c + 9))), large]
    with n hard ⟨big, room, samples, rare⟩ r t checks errors few
  have dimension := Nat.le_ceil ((n : ℝ) ^ φ)
  generalize ⌈(n : ℝ) ^ φ⌉₊ = k at *
  have scale := Scale.of_large big
  have n1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 scale.pos
  have enough : k + (r + 1) + 2 * k ≤ n := (Nat.cast_le (α := ℝ)).1 (by push_cast; linarith)
  -- The rate `t / n` is above the noise rate of LPN in dimension `k`.
  have noise : (k : ℝ) ^ (-φ) ≤ t / n := calc
    _ ≤ (((n : ℝ) ^ φ) ^ φ)⁻¹ := by rw [Real.rpow_neg k.cast_nonneg]; gcongr
    _ ≤ (n : ℝ) ^ (δ - 1) := by
      rw [← Real.rpow_mul n.cast_nonneg, ← Real.rpow_neg n.cast_nonneg]
      exact Real.rpow_le_rpow_of_exponent_le n1 (by linarith [mul_self_nonneg (1 - φ)])
    _ ≤ _ := by rw [Real.rpow_sub (by linarith), Real.rpow_one]; gcongr
  have strong : n ^ (2 * c + 9) ≤ k ^ (2 * (2 * c + 9)) := (Nat.pow_le_pow_left samples _).trans (pow_mul _ _ _).ge
  have : r + 1 ≤ n := by omega
  have : k ≤ n := by omega
  have : 32 ≤ n ^ 2 := le_trans (by norm_num) (Nat.pow_le_pow_left big 2)
  have : n * n + n ^ c ≤ n ^ (c + 3) := by powers scale
  -- Add noise, pass to syndromes and then to the search problem, and condition on the weight.
  have syndromes := syndrome_pseudorandom (S := n ^ (2 * c + 7))
    (lpn_decision_mono (S := n ^ (2 * c + 8)) (hard n (le_trans (by powers scale) strong)) le_rfl le_rfl noise
      ((div_le_div_iff₀ (by linarith) two_pos).2 (by norm_cast; omega)) (le_trans (by powers scale) strong))
    enough (by powers scale)
  refine Unpredictable.mono (randomCodeIsHard_of_bernoulli (hard_to_decode (S := n ^ c) syndromes (by powers scale)) (by omega))
    le_rfl ?_
  have first := one_div_natCast_le (pow_pos scale.pos (2 * c + 6)) (scale.le.trans strong)
  have second := one_div_natCast_le (pow_pos scale.pos _) rare
  calc _ ≤ (n + 1 : ℝ) * (8 * (1 / (n ^ (2 * c + 6) : ℕ))) :=
        mul_le_mul_of_nonneg_left (by push_cast at first second ⊢; rw [← mul_one_div 3]; linarith) (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc, mul_one_div, div_le_div_iff₀ (by push_cast; positivity) (by push_cast; positivity), one_mul]
      exact_mod_cast (by powers scale : (n + 1) * 8 * n ^ c ≤ n ^ (2 * c + 6))

/-- LPN at every rate gives the whole conclusion of Theorem 1.1. -/
theorem randomCodesAreHard_of_lpn (lpn : ∀ φ : ℝ, 0 < φ → φ < 1 → DecisionLPN Polynomially fun k => (k : ℝ) ^ (-φ)) :
    RandomCodesAreHard := by
  refine ⟨fun ρ δ ρ0 ρ1 δ0 δ1 c => ?_, lpn⟩
  have few : ∀ᶠ n : ℕ in atTop, ⌈(n : ℝ) ^ δ⌉₊ ≤ n / 2 := by growth
  filter_upwards [decoding_of_all_rates lpn ρ1 δ0 c, few] with n hard few
  exact hard _ _ (Nat.floor_le (by positivity)) (Nat.le_ceil _) few

end OneHardCode
