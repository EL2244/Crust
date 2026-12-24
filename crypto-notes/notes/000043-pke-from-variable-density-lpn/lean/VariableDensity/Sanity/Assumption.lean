import Shared.Cryptography.Noise.Basic
import Shared.LinearAlgebra.GrowthTactic
import Shared.LinearAlgebra.Logb
import Shared.Probability.Fourier.Bias
import Shared.Probability.LeftoverHash
import Shared.Probability.Triangular
import VariableDensity.Statements

/-!
# Tests of the hypotheses

The assumption cannot be proved, but a part of it that needs no bound on the attacker can: few samples of `F` are
statistically uniform. So Definition 3.1 holds at small exponents, and Definition 3.2 holds at the noise rate 1/2. And the
ranges in Proposition 3.6 and in the exact bound are not empty.
-/

noncomputable section
namespace VariableDensity
open Complexity Cryptography Filter Finset Function

variable {w D q : ℕ}

/-! ## Few samples are statistically uniform -/

/-- Two keys that differ in a string of two bits give the same output on exactly half of all inputs. -/
theorem agree_on_half (two : 2 ≤ D) {k k' : Strings w D} {j : Fin w} (differ : k j ⟨1, two⟩ ≠ k' j ⟨1, two⟩) :
    ((unif _).pr fun x => F k x = F k' x) = 1 / 2 := by
  let either {n : ℕ} (a b x : Str n) : F2 := (if x = a then 1 else 0) + if x = b then 1 else 0
  have balanced {a b : Str 2} (ne : a ≠ b) : ((unif _).ex fun x => bitSign (either a b x)) = 0 := by
    have odd (x : Str 2) : either a b x = 1 ↔ x ∈ ({a, b} : Finset _) := by
      by_cases x = a <;> by_cases x = b <;> simp_all [either]
    rw [Law.ex_bitSign, Law.pr_congr _ odd, pr_unif_mem, card_pair ne]
    norm_num
  have unbiased : ((unif (Strings w D)).ex fun x => bitSign (∑ j, ∑ i, either (k j i) (k' j i) (x j i))) = 0 := by
    rw [unif_pi, piling_up _ _ fun j (x : (i : Fin D) → Str (i + 1)) => ∑ i, either (k j i) (k' j i) (x i)]
    refine prod_eq_zero (mem_univ j) ?_
    rw [unif_pi, piling_up _ _ fun i => either (k j i) (k' j i)]
    exact prod_eq_zero (mem_univ ⟨1, two⟩) (balanced differ)
  simp only [either, sum_add_distrib, bitSign_add] at unbiased
  linarith [unbiased.symm.trans ((unif _).ex_bitSign_mul (F k) (F k'))]

/-- Up to nearly `2 w` samples are close to uniform, whatever the size of the attacker. This is the leftover hash lemma for
the strings of two bits. -/
theorem few_samples_are_uniform {e : ℕ} (two : 2 ≤ D) (few : q + 2 * e ≤ 2 * w) :
    Close (1 / 2 ^ e) (samples w D q) (unif _) := by
  let set (k : Strings w D) (a : Fin w → Str 2) : Strings w D := fun j => update (k j) ⟨1, two⟩ (a j)
  have part : IsPart (A := Fin w → Str 2) (fun k j => k j ⟨1, two⟩) set :=
    ⟨fun _ _ => funext fun _ => update_self .., fun _ => funext fun _ => update_eq_self ..,
      fun _ _ _ => funext fun _ => update_idem ..⟩
  rw [samples, ← law_id, part.law_eq, Law.bind_bind, ← (unif (Strings w D)).bind_const (unif (Fin q → _))]
  refine .bind _ fun k => ?_
  have universal : (law fun (x : Fin q → Strings w D) a i => F (set k a) (x i)).IsUniversalHash := fun a a' ne => by
    obtain ⟨j, differ⟩ := ne_iff.1 ne
    rw [← part.get_set k a, ← part.get_set k a'] at differ
    simp only [pr_law, funext_iff]
    rw [pr_unif_forall fun x => F (set k a) x = F (set k a') x, agree_on_half two differ]
    simp
  have close := (leftover_hash universal ((unif _).collision_le fun a => (mass_unif a).le)).map fun z i => (z.1 i, z.2 i)
  rw [unif_prod_unif, unif_map, law_pi_pair_unif (X := fun _ z => z) fun _ => law_id] at close
  refine ((congrArg (Close _ · _) ((unif (Fin q → Strings w D)).bind_comm (unif (Fin w → Str 2)) _)).mp close).mono ?_
  refine (half_le_self (Real.sqrt_nonneg _)).trans (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩)
  have room : (2 : ℝ) ^ q * (2 ^ e) ^ 2 ≤ (2 ^ 2) ^ w := by
    rw [← pow_mul', ← pow_add, ← pow_mul]
    exact pow_le_pow_right₀ one_le_two few
  rw [one_div_pow, mul_one_div, div_le_div_iff₀ (Nat.cast_pos.2 Fintype.card_pos) (by positivity)]
  simpa only [Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow, Nat.cast_ofNat, one_mul] using room

/-- So the function is `2 ^ L`-pseudorandom for `L` up to about `log w`. -/
theorem pseudorandom_at_small_exponents {L : ℝ} (two : 2 ≤ D) (few : size L + 2 * ⌈L⌉₊ ≤ 2 * w) : IsPseudorandom w D L := by
  refine (few_samples_are_uniform two few).indist.mono le_rfl ?_
  rw [Real.rpow_neg zero_le_two, one_div, ← Real.rpow_natCast]
  exact inv_anti₀ (by positivity) (Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.le_ceil L))

/-- At the noise rate 1/2, the labels of LPN are uniform. -/
theorem lpn_is_hard_at_half (N h : ℕ) (L : ℝ) : LPNIsHard N h (1 / 2) L := by
  rw [LPNIsHard, NoisyEquations.DecisionHard, NoisyEquations.sample_eq, Law.prod]
  refine Indist.mono (.of_eq (Law.bind_congr _ fun A => (Law.bind_congr _ fun s => ?_).trans (Law.bind_const _ _))) le_rfl
    (by positivity)
  rw [sparseSecretLPN, bernoulli_half]
  exact law_comp (law_add_left (A.mulVec s)) (Prod.mk A)

/-! ## Admissible parameters exist -/

/-- For all large `N`, some function `F_{w,w}` with the exponent `L = w` is admissible, and for it the exact bound exceeds
`N ^ 3`. -/
theorem eventually_admissible {γ : ℝ} (pos : 0 < γ) :
    ∀ᶠ N : ℕ in atTop, ∃ w : ℕ, Admissible γ (lg N) w w w ∧ 3 * lg N < w - 5 * lg N := by
  have large : ∀ᶠ N : ℕ in atTop, 0 < lg N ∧ ⌈9 * lg N⌉₊ ≤ γ ^ 2 * lg N ^ 2 / (200 * lg (lg N) ^ 3) ∧
      ⌈9 * lg N⌉₊ ≤ lg N ^ 2 := by growth
  filter_upwards [large] with N ⟨s_pos, narrow, moderate⟩
  have wide := Nat.le_ceil (9 * lg N)
  exact ⟨_, ⟨⟨by linarith, narrow⟩, by linarith, by linarith, moderate⟩, by linarith⟩

/-- For the scheme this is so from `log N = 2 ^ 31` on, which is twice the bound in `OnlyAtImmenseSizes`. -/
theorem admissible_at_immense_sizes {N : ℕ} (large : 2 ^ 31 ≤ lg N) :
    ∃ w : ℕ, Admissible (1 / 5) (lg N) w w w ∧ 3 * lg N < w - 5 * lg N := by
  generalize lg N = s at large ⊢
  have pos : 0 < s := lt_of_lt_of_le (by norm_num) large
  obtain ⟨x, nonneg, t_eq⟩ : ∃ x, 0 ≤ x ∧ lg s = 31 + x := ⟨lg s - 31, sub_nonneg.2 <| by
    exact_mod_cast (Real.le_logb_iff_pow_le (k := 31) one_lt_two pos).2 large, by ring⟩
  have slowly : (31 + x) ^ 3 ≤ 31 ^ 3 * (2 : ℝ) ^ x :=
    calc _ = 31 ^ 3 * (x / 31 + 1) ^ 3 := by ring
      _ ≤ 31 ^ 3 * Real.exp (x / 31) ^ 3 := by gcongr; exact Real.add_one_le_exp _
      _ ≤ _ := by
        rw [← Real.exp_nat_mul, Real.rpow_def_of_pos two_pos]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
        push_cast
        linarith only [nonneg, mul_le_mul_of_nonneg_right Real.half_lt_log_two.le nonneg]
  have s_eq : s = 2 ^ 31 * (2 : ℝ) ^ x := by
    rw [← Real.rpow_natCast, ← Real.rpow_add two_pos, Nat.cast_ofNat, ← t_eq, Real.two_rpow_logb pos]
  have room : 50000 * lg s ^ 3 ≤ s := by linarith only [t_eq ▸ slowly, s_eq, Real.rpow_pos_of_pos two_pos x]
  have wide := Nat.le_ceil (9 * s)
  have narrow : ⌈9 * s⌉₊ ≤ 10 * s := by linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ 9 * s), large]
  have cube : 0 < lg s ^ 3 := by rw [t_eq]; positivity
  refine ⟨⌈9 * s⌉₊, ⟨⟨by linarith, narrow.trans ?_⟩, by linarith, by linarith, narrow.trans ?_⟩, by linarith⟩
  · rw [le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left room pos.le]
  · nlinarith only [large, pos]

/-- For all large `N`, there are weights and noise rates to which Proposition 3.6 applies. -/
theorem eventually_in_range {γ : ℝ} (pos : 0 < γ) (half : γ < 1 / 2) : ∀ᶠ N : ℕ in atTop, ∃ (h : ℕ) (η : ℝ),
    (N : ℝ) ^ γ ≤ h ∧ 2 * h ≤ N ∧ (N : ℝ) ^ (γ - 1 / 2) ≤ η ∧ η ≤ 1 / 2 := by
  have large : ∀ᶠ N : ℕ in atTop, 2 * ⌈(N : ℝ) ^ γ⌉₊ ≤ N ∧ (N : ℝ) ^ (γ - 1 / 2) ≤ 1 / 2 := by growth
  filter_upwards [large] with N ⟨sparse, low⟩ using ⟨_, _, Nat.le_ceil _, sparse, le_rfl, low⟩

end VariableDensity
