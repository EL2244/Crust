import LpnToLwe.Errors.Hypothesis
import LpnToLwe.Errors.Rows
import LpnToLwe.Errors.Tails
import Shared.LinearAlgebra.Growth
import Shared.LinearAlgebra.GrowthTactic

/-!
# Making the errors independent

The errors of the pads are correlated across equations. But in a few random equations out of very many, they are nearly
independent samples of their *empirical distribution* (`random_equations`). That distribution is itself random, so we
guess it (`NoiseLevel.exists_guess`) and condition on the guess (`HardLWE.of_guess`).

The paper conditions the search problem and then reduces search to decision. We stay with the decision problem, and pay
for the conditioning with twice as many equations.
-/

noncomputable section
namespace LpnToLwe
open Filter Real Fintype

section OneLength
variable {Q S L j k m N Y : ℕ} [NeZero Q] {ι : Type} [Fintype ι] {ε η : ℝ}

/-- Given `e'` and a new uniform secret, a few random equations are independent. Each error is a random entry of `e'`
plus a sample of `χ`. -/
theorem random_equations [Nonempty ι] {κ : Type} [Fintype κ] {ρ : Law ((κ → ZMod Q) × (ι → ZMod Q))}
    {e' : Law (ι → ZMod Q)} {χ : Law (ZMod Q)} (hard : system ρ ≋[S, ε] unif _)
    (errors : ρ.map Prod.snd = e' + χ.iid ι) (ι' : Type) [Fintype ι'] :
    ((e'.prod (unif (κ → ZMod Q))).bind fun θ => (equation θ.2 (law θ.1 + χ)).iid ι')
      ≋[S, ε + 2 * (card ι' ^ 2 / card ι)] unif _ := by
  have uniform : ((ρ.map Prod.snd).bind fun e =>
      (unif (κ → ZMod Q)).bind fun x => Law.pi fun i => equation x (.pure (e i))) ≋[S, ε] unif _ :=
    (system_map_rows ρ ▸ hard.map_equiv rows).uniform_secret le_rfl
  refine AffIndist.subsample (ν := fun (θ : (ι → ZMod Q) × (κ → ZMod Q)) i =>
    χ.bind fun v => equation θ.2 (.pure (θ.1 i + v))) (uniform.congr ?_ rfl) ι'
  simp only [errors, Law.pi_bind]
  exact Law.bind_congr e' fun _ => Law.bind_comm (χ.iid ι) (unif (κ → ZMod Q)) _

/-- With noticeable probability over `e'`, the law of these errors is close to a fixed one that is rare and small. -/
theorem NoiseLevel.exists_guess [Nonempty ι] {e' : Law (ι → ZMod Q)} {χ : Law (ZMod Q)} (level : NoiseLevel η e')
    (small : SmallError j η χ) (η0 : 0 < η) (η1 : η ≤ 1) (hN : 0 < N) (hY : 3 * η ^ Y ≤ 1 / N) :
    ∃ guess : Law (ZMod Q), RareError ((j + 4) * Y) (34 * 2 ^ j * η) guess ∧
      1 / (2 * (N + 1 : ℝ) ^ (3 * Y)) ≤ e'.pr fun e => Close ((3 * Y + 9) / N) (law e + χ) guess := by
  -- Guess the empirical distribution `law e`.
  have average : SmallError 2 η (e'.bind fun e => law e) :=
    (congrArg _ (Law.bind_comm (unif ι) e' _)).mp (SmallError.bind (unif ι) level)
  obtain ⟨χ₀, rare₀, tail₀, likely⟩ := exists_likely_law e' (fun e => law e) (T := 3 * Y) hN (by positivity)
    (by positivity) (average.rare η0.le) ((average.tail η0 η1 Y).trans hY)
  -- Add `χ`, and cut off the tail of the sum.
  have rare : (χ₀ + χ).pr (· ≠ 0) ≤ 34 * 2 ^ j * η :=
    (pr_add_law_le χ₀ χ (F := (· ≠ 0)) (F' := (· ≠ 0)) fun a b h => by by_contra! both; simp [both] at h).trans
      (by nlinarith [small.rare η0.le, one_le_pow₀ (n := j) (one_le_two (α := ℝ))])
  have tail : (χ₀ + χ).pr ((j + 4) * Y ≤ ·.val) ≤ 4 * (1 / N) + 1 / N :=
    (pr_add_law_le χ₀ χ fun a b h => by by_contra! both; linarith [ZMod.val_add_le a b, both.1, both.2]).trans
      (add_le_add tail₀ ((small.tail η0 η1 Y).trans hY))
  obtain ⟨guess, rareError, cut⟩ := exists_rareError rare tail
  exact ⟨guess, rareError, likely.trans <| e'.pr_mono fun e close =>
    ((close.bind_left _).trans cut).mono (le_of_eq (by push_cast; ring))⟩

/-- Suppose that the secret and the law of the errors depend on a hidden parameter, and that with probability `p` this
law is close to a guess. If `2 m` equations are pseudorandom, then LWE with `m` equations is hard for the guess. -/
theorem HardLWE.of_guess {Θ κ : Type} [Fintype κ] {hidden : Law Θ} {x : Θ → κ → ZMod Q} {χ : Θ → Law (ZMod Q)}
    {guess : Law (ZMod Q)} {p τ δ : ℝ}
    (hard : (hidden.bind fun θ => (equation (x θ) (χ θ)).iid (Fin m ⊕ Fin m)) ≋[2 * S + 1, ε] unif _)
    (likely : p ≤ hidden.pr fun θ => Close τ (χ θ) guess) (hk : card κ ≤ k) (hp : 0 < p) (hδ : 0 ≤ δ)
    (loss : 3 * ε ≤ δ ^ 2 * p) : HardLWE S (m * τ + δ) k m guess := by
  have possible := hp.trans_le likely
  have conditioned := hard.cond_half possible hδ (loss.trans (mul_le_mul_of_nonneg_left likely (sq_nonneg _)))
  have uniform := conditioned.uniform_secret (κ' := Fin k) (by simpa using hk)
  exact ((Close.affIndist (Close.symm (Close.bind_support _ fun θ hθ => Close.bind _ fun x =>
    close_equations ((Law.mem_support_cond possible).1 hθ).2 x m))).trans uniform).congr (Law.bind_const _ _) rfl

/-- **Lemma 11.2** at one length. The number `N` sets the precision. -/
theorem HasSmallErrors.independent (h : HasSmallErrors Q ι (2 * S + 1) (1 / card ι) L j η) (η0 : 0 < η) (η1 : η ≤ 1)
    (hk : L ≤ k) (hm : m < N) (hY : 3 * η ^ Y ≤ 1 / N) (many : 54 * N ^ 4 * (N + 1) ^ (3 * Y) ≤ card ι) :
    ∃ χ : Law (ZMod Q), RareError ((j + 4) * Y) (34 * 2 ^ j * η) χ ∧ HardLWE S ((m * (3 * Y + 9) + 1) / N) k m χ := by
  obtain ⟨κ, _, ρ, e', χ, length, hard, errors, level, small⟩ := h
  have hN : 0 < N := by omega
  have : Nonempty ι := card_pos_iff.1 (lt_of_lt_of_le (by positivity) many)
  obtain ⟨guess, rare, likely⟩ := level.exists_guess small η0 η1 hN hY
  rw [← e'.prod_map_fst (unif (κ → ZMod Q)), Law.pr_map] at likely
  refine ⟨guess, rare, AffIndist.le (HardLWE.of_guess (δ := 1 / N) (random_equations hard errors (Fin m ⊕ Fin m)) likely
    (length.trans hk) (by positivity) (by positivity) ?_) (le_of_eq (by ring))⟩
  have one : (1 : ℝ) ≤ N ^ 2 := one_le_pow₀ (Nat.one_le_cast.2 hN)
  calc _ = (3 * 1 + 24 * m ^ 2 : ℝ) / card ι := by rw [card_sum, card_fin]; push_cast; ring
    _ ≤ (3 * N ^ 2 + 24 * N ^ 2 : ℝ) / (54 * N ^ 4 * (N + 1) ^ (3 * Y) : ℕ) := by gcongr
    _ = _ := by push_cast; field_simp; norm_num

end OneLength

/-- LWE with `n - 1` or more unknowns is hard for some independent errors that are non-zero with probability
`n ^ (-α)` and have size `R = o(√(log n))`. -/
def RareErrorsAreHard (Q : ℕ → ℕ) [∀ n, NeZero (Q n)] : Prop :=
  ∃ α : ℝ, 0 < α ∧ ∀ K c : ℕ, ∀ᶠ n : ℕ in atTop, ∃ R : ℕ, K * R ^ 2 ≤ log n ∧ ∀ k ≥ n - 1, ∀ m ≤ n ^ c,
    ∃ χ : Law (ZMod (Q n)), RareError R ((n : ℝ) ^ (-α)) χ ∧ HardLWE (n ^ c) (1 / (n : ℝ) ^ c) k m χ

/-- A constant power of `n ^ (-α)` is below any given inverse polynomial. -/
theorem exists_pow_le_inv {α : ℝ} (hα : 0 < α) {C : ℝ} (hC : 0 ≤ C) (c : ℕ) :
    ∃ t : ℕ, ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ^ (-α) ≤ 1 / 2 ∧ (C * (n : ℝ) ^ (-α)) ^ t ≤ 1 / (n : ℝ) ^ c := by
  obtain ⟨t, ht⟩ := exists_nat_ge (c / (α / 2))
  rw [div_le_iff₀ (by positivity)] at ht
  have large : ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ^ (-α) ≤ (n : ℝ) ^ (-α / 2) ∧ (n : ℝ) ^ (-α / 2) ≤ 1 / 2 := by growth
  refine ⟨t, ?_⟩
  filter_upwards [large, eventually_ge_atTop 1] with n large hn
  refine ⟨large.1.trans large.2, (pow_le_pow_left₀ (by positivity) large.1 t).trans ?_⟩
  rw [← rpow_natCast, ← rpow_mul n.cast_nonneg, one_div, ← rpow_natCast, ← rpow_neg n.cast_nonneg]
  exact rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 hn) (by linarith)

/-- If `j` is a small enough multiple of `√(log n)`, then the errors that Lemma 11.2 gives are small, and they are still
rare after the factor `2 ^ j`. -/
theorem exists_small_order {α : ℝ} (hα : 0 < α) (K Y : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, j ≤ δ * √(logb 2 n) →
      K * (((j + 4) * Y : ℕ) : ℝ) ^ 2 ≤ log n ∧ 34 * 2 ^ j * (n : ℝ) ^ (-α) ≤ (n : ℝ) ^ (-(α / 2)) := by
  obtain ⟨A, A0, AK, Aα⟩ : ∃ A : ℝ, 0 < A ∧ K * Y ^ 2 ≤ A ∧ α⁻¹ ≤ A :=
    ⟨_, lt_max_of_lt_right (inv_pos.2 hα), le_max_left _ _, le_max_right _ _⟩
  have two := log_pos one_lt_two
  have large : ∀ᶠ n : ℕ in atTop,
      64 * A ≤ log n ∧ 34 * (n : ℝ) ^ (α / 4) * (n : ℝ) ^ (-α) ≤ (n : ℝ) ^ (-(α / 2)) := by growth
  refine ⟨√(log 2 / (4 * A)), by positivity, ?_⟩
  filter_upwards [large, eventually_gt_atTop 0] with n large hn j hj
  have n0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have square : 4 * A * j ^ 2 ≤ log n := by
    rwa [← sqrt_mul (by positivity), show log 2 / (4 * A) * logb 2 n = log n / (4 * A) by rw [logb]; field_simp,
      le_sqrt j.cast_nonneg (by positivity), le_div_iff₀' (by positivity)] at hj
  have factor : (2 : ℝ) ^ j ≤ (n : ℝ) ^ (α / 4) := by
    refine (pow_le_pow_left₀ zero_le_two exp_one_gt_two.le j).trans ?_
    have : (j : ℝ) ≤ j ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero j
    rw [← exp_nat_mul, rpow_def_of_pos n0, exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_right ((inv_le_iff_one_le_mul₀ hα).1 Aα) (sq_nonneg (j : ℝ))]
  refine ⟨?_, le_trans (by gcongr) large.2⟩
  push_cast
  linarith [mul_le_mul_of_nonneg_right AK (sq_nonneg (j + 4 : ℝ)), mul_nonneg A0.le (sq_nonneg (j - 4 : ℝ)), large.1]

/-- **Lemma 11.2.** -/
theorem SmallErrorsAreHard.independent {Q : ℕ → ℕ} [∀ n, NeZero (Q n)] (h : SmallErrorsAreHard Q) :
    RareErrorsAreHard Q := by
  obtain ⟨α, hα, h⟩ := h
  refine ⟨α / 2, by positivity, fun K c => ?_⟩
  -- The precision is `N = n ^ (2 c + 1)`, and the given system has `n ^ C` equations.
  obtain ⟨Y, hY⟩ := exists_pow_le_inv hα zero_le_one (2 * c + 2)
  obtain ⟨C, hC⟩ := Shared.polyBounded_iff_eventually.1 (show Shared.PolyBounded fun n =>
    54 * (n ^ (2 * c + 1)) ^ 4 * (n ^ (2 * c + 1) + 1) ^ (3 * Y) + (2 * n ^ c + 1) by fun_prop)
  obtain ⟨δ, hδ, order⟩ := exists_small_order hα K Y
  filter_upwards [h δ hδ C, order, hY, hC, eventually_ge_atTop (3 * Y + 10)] with n ⟨j, hj, system⟩ order hY hC hn
  obtain ⟨small, stillRare⟩ := order j hj
  refine ⟨(j + 4) * Y, small, fun k hk m hm => ?_⟩
  have n0 : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  rw [one_mul] at hY
  have precise : 3 * ((n : ℝ) ^ (-α)) ^ Y ≤ 1 / (n ^ (2 * c + 1) : ℕ) :=
    calc _ ≤ n * (1 / (n : ℝ) ^ (2 * c + 2)) := by gcongr; exacts [by norm_cast; omega, hY.2]
      _ = _ := by push_cast; field_simp; ring
  have advantage : (m * (3 * Y + 9) + 1 : ℝ) / (n ^ (2 * c + 1) : ℕ) ≤ 1 / (n : ℝ) ^ c := by
    have count : m * (3 * Y + 9) + 1 ≤ n ^ c * n :=
      (add_le_add (Nat.mul_le_mul_right _ hm) (Nat.pow_pos (by omega))).trans (Nat.mul_le_mul_left (n ^ c) hn)
    calc _ ≤ (n ^ c * n : ℝ) / (n ^ (2 * c + 1) : ℕ) := by gcongr; exact_mod_cast count
      _ = _ := by push_cast; field_simp; ring
  obtain ⟨χ, rare, lwe⟩ := HasSmallErrors.independent (S := n ^ c) (N := n ^ (2 * c + 1))
    (system.mono (by omega) (by simp)) (by positivity) (hY.1.trans (by norm_num)) hk
    (hm.trans_lt (Nat.pow_lt_pow_right (by omega) (by omega))) precise (by rw [card_fin]; omega)
  exact ⟨χ, ⟨rare.small, rare.rare.trans stillRare⟩, AffIndist.le lwe advantage⟩

end LpnToLwe
