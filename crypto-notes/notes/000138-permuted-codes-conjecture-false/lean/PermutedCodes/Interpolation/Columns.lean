import PermutedCodes.Definitions
import Shared.Probability.Basic
import Shared.Probability.Concentration.Chebyshev
import Shared.LinearAlgebra.Logb
import Shared.Complexity.PolyTime.Calculus.Matrix

/-!
# Conventions for the tests (Section 6.5)

A test reads the first `T` rows of its input by columns, where `T` is a multiple of `log N`. This file has the distribution
of those columns in the uniform and in the structured case, and the two tail bounds that show that most columns have few
errors.
-/

noncomputable section

namespace PermutedCodes

open Complexity Finset Filter

variable {K : Type} [Field K] {N Q T : ℕ} {η : ℝ}

/-! ## How many rows -/

/-- The number `⌈k log₂ N⌉` of rows that a test reads. -/
def height (k N : ℕ) : ℕ := Nat.clog 2 (N ^ k)

theorem height_eq (k N : ℕ) : height k N = ⌈k * Real.logb 2 N⌉₊ := by
  rw [height, ← Real.natCeil_logb_natCast, Nat.cast_pow, Real.logb_pow, Nat.cast_ofNat]

theorem height_le {k : ℕ} (h : k * Real.logb 2 N ≤ Q) : height k N ≤ Q := height_eq k N ▸ Nat.ceil_le.2 h

theorem pow_le_two_pow_height (k N : ℕ) : N ^ k ≤ 2 ^ height k N := Nat.le_pow_clog one_lt_two _

theorem le_two_pow_height {k : ℕ} (hk : 0 < k) (N : ℕ) : N ≤ 2 ^ height k N :=
  (Nat.le_self_pow hk.ne' N).trans (pow_le_two_pow_height k N)

theorem height_pos {k : ℕ} (hk : 0 < k) (hN : 2 ≤ N) : 0 < height k N :=
  Nat.pos_of_ne_zero fun zero => by have := zero ▸ le_two_pow_height hk N; omega

theorem tendsto_height {k : ℕ} (hk : 0 < k) : Tendsto (height k) atTop atTop :=
  tendsto_atTop_atTop.2 fun T =>
    ⟨2 ^ T, fun N hN => (Nat.pow_le_pow_iff_right one_lt_two).1 (hN.trans (le_two_pow_height hk N))⟩

theorem pbound_two_pow_height {α : Type} {e : α → Tree} {N : α → ℕ} (hN : PBound e N) (k : ℕ) :
    PBound e fun x => 2 ^ height k (N x) :=
  (((PBound.const 2).mul (hN.pow k)).add (.const 1)).of_le fun x => by
    obtain zero | pos := (N x ^ k).eq_zero_or_pos
    · simp [height, zero]
    · exact (Nat.pow_clog_lt_mul one_lt_two pos).le.trans (Nat.le_succ _)

/-! ## The columns -/

/-- The columns of the first `T` rows. -/
def columns (T : ℕ) (Y : Fin Q → Fin N → K) : Fin N → Fin T → K := fun i t => if h : t.1 < Q then Y ⟨t, h⟩ i else 0

/-- If the entries are independent, so are the columns. -/
theorem map_columns (h : T ≤ Q) (μ : Fin Q → Fin N → Law K) :
    (Law.pi fun t => Law.pi (μ t)).map (columns T) = Law.pi fun i => Law.pi fun t => μ (t.castLE h) i := by
  rw [Law.eq_map_of_mass_equiv (μ := Law.pi fun t : Fin T => Law.pi (μ (t.castLE h)))
    (ν := Law.pi fun i => Law.pi fun t : Fin T => μ (t.castLE h) i) (Equiv.piComm _)
    fun Y => by simp only [Law.mass_pi]; exact prod_comm,
    ← Law.pi_map_comp (fun t => Law.pi (μ t)) (Fin.castLE_injective h), Law.map_map]
  exact congrArg _ (funext fun Y => funext fun i => funext fun t => dite_eq_left _)

variable [Fintype K]

theorem map_columns_unif (h : T ≤ Q) : (unif (Fin Q → Fin N → K)).map (columns T) = unif (Fin N → Fin T → K) := by
  simp only [unif_fun, Law.iid, map_columns h]

theorem pr_resample_ne (hη : 0 ≤ η) (a : K) : (resample η a).pr (· ≠ a) ≤ η := by
  obtain big | le := le_total 1 η
  · exact (Law.pr_le_one _ _).trans big
  rw [resample, Law.pr_bind, ex_coin hη le]
  simpa [Law.pr] using mul_le_of_le_one_right hη ((unif K).pr_le_one (· ≠ a))

/-! ## Advantages -/

theorem le_adv_bind {A : Test K} {Ω : Type} {μ : Law Ω} {ν : Ω → Law (Fin Q → Fin N → K)} {a : ℝ}
    (h : ∀ ω, a ≤ Adv A (ν ω)) : a ≤ Adv A (μ.bind ν) :=
  le_sub_iff_add_le.2 (μ.const_le_ex fun ω => le_sub_iff_add_le.1 (h ω))

/-- A bound for every key and all codewords holds on average. -/
theorem le_adv_permutedCode {A : Test K} {C : LinearCode K (Fin N)} {a : ℝ}
    (h : ∀ σ π (c : Fin Q → Fin N → K), (∀ t, c t ∈ C) → a ≤ Adv A (disguise η σ π c)) :
    a ≤ Adv A (permutedCode C η Q) :=
  le_adv_bind fun σ => le_adv_bind fun π => le_adv_bind fun (c : Fin Q → C) => h σ π (fun t => c t) fun t => (c t).2

theorem adv_le_one (A : Test K) (μ : Law (Fin Q → Fin N → K)) : Adv A μ ≤ 1 :=
  (sub_le_self _ (Law.pr_nonneg _ _)).trans (μ.pr_le_one _)

theorem neg_one_le_adv (A : Test K) (μ : Law (Fin Q → Fin N → K)) : -1 ≤ Adv A μ :=
  zero_sub (1 : ℝ) ▸ sub_le_sub (μ.pr_nonneg _) (Law.pr_le_one _ _)

/-- The advantage of a test that looks only at the columns of the first `T` rows. -/
theorem adv_disguise {A : Test K} {accepts : (Fin N → Fin T → K) → Prop} (hA : ∀ Y, A ⟨Q, N, Y⟩ ↔ accepts (columns T Y))
    (h : T ≤ Q) (σ π) (c : Fin Q → Fin N → K) : Adv A (disguise η σ π c) =
      (Law.pi fun i => Law.pi fun t : Fin T => resample η (π i (c (t.castLE h) (σ i)))).pr accepts -
        (unif _).pr accepts := by
  simp only [Adv, hA]
  rw [← map_columns h fun t i => resample η (π i (c t (σ i))), ← map_columns_unif h]
  rfl

theorem tendsto_adv {A : Test K} {Q N : ℕ → ℕ} {μ : ∀ n, Law (Fin (Q n) → Fin (N n) → K)} {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (nhds 0)) (h : ∀ᶠ n in atTop, 1 - ε n ≤ Adv A (μ n)) :
    Tendsto (fun n => Adv A (μ n)) atTop (nhds 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hε) tendsto_const_nhds h
    (.of_forall fun _ => adv_le_one ..)

/-- An advantage that tends to 1 is not negligible. -/
theorem not_negligible {ε : ℕ → ℝ} (h : Tendsto ε atTop (nhds 1)) : ¬ Cryptography.Negligible ε := fun small =>
  one_ne_zero (tendsto_nhds_unique h (by simpa using small 0))

/-! ## Tail bounds -/

/-- Chebyshev's inequality for the number of independent events that happen. -/
theorem pr_many_independent_le {ι A : Type} [Fintype ι] (μ : ι → Law A) (E : ι → A → Prop) [∀ i, DecidablePred (E i)]
    {p δ : ℝ} (h : ∀ i, (μ i).pr (E i) ≤ p) (hδ : 0 < δ) :
    (Law.pi μ).pr (fun x => (p + δ) * Fintype.card ι < #{i | E i (x i)}) ≤ 1 / (4 * δ ^ 2 * Fintype.card ι) := by
  cases isEmpty_or_nonempty ι
  · simp
  have pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have mean : (Law.pi μ).ex (fun x => #{i | E i (x i)}) ≤ Fintype.card ι * p := by
    rw [Law.ex_card_filter]
    exact (sum_le_sum fun i _ => (Law.pr_pi_apply μ i _).trans_le (h i)).trans (by simp)
  have variance : (Law.pi μ).variance (fun x => #{i | E i (x i)}) ≤ Fintype.card ι * (1 / 4) := by
    simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [Law.variance_pi_sum μ univ fun i a => if E i a then 1 else 0]
    refine (sum_le_sum (g := fun _ => 1 / 4) fun i _ => ?_).trans (by simp)
    rw [Law.variance_indicator]
    linarith [sq_nonneg ((μ i).pr (E i) - 1 / 2)]
  refine (Law.pr_mono _ fun x hx => by linarith).trans <|
    ((Law.pi μ).chebyshev_upper (fun x => #{i | E i (x i)}) (mul_pos hδ pos)).trans <|
      (div_le_div_of_nonneg_right variance (sq_nonneg _)).trans_eq (by field_simp)

/-- Markov's inequality for the number of events that happen. -/
theorem pr_many_le {ι A : Type} [Fintype ι] (μ : Law A) (E : ι → A → Prop) [∀ i, DecidablePred (E i)] {p δ : ℝ}
    (hp : 0 ≤ p) (h : ∀ i, μ.pr (E i) ≤ p) (hδ : 0 < δ) : μ.pr (fun x => δ * Fintype.card ι < #{i | E i x}) ≤ p / δ := by
  cases isEmpty_or_nonempty ι
  · simpa using div_nonneg hp hδ.le
  have pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have mean : μ.ex (fun x => #{i | E i x}) ≤ p * Fintype.card ι := by
    rw [Law.ex_card_filter]
    exact (sum_le_sum fun i _ => h i).trans (by simp [mul_comm])
  exact (μ.pr_gt_le (fun _ => Nat.cast_nonneg _) (mul_pos hδ pos)).trans <|
    (div_le_div_of_nonneg_right mean (mul_pos hδ pos).le).trans_eq (mul_div_mul_right _ _ pos.ne')

end PermutedCodes
