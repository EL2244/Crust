import OneWayHelp.Separation.Attack
import OneWayHelp.World.Sampler
import Shared.LinearAlgebra.Growth

/-!
# A stable attack on every small puzzle

Proposition 11.1 and Lemma 13.1 together, with their parameters chosen: every puzzle that is made with few queries to
the helper has a random attack that almost certainly solves it, and each answer of this attack is stable.
-/

noncomputable section
namespace OneWayHelp
open Cryptography Shared

variable {α β Y K : Type} {s : ℕ}

/-- `μ Z` can be drawn with at most `s` queries to `Z`, all with security parameter at most `s`. -/
def HasSize (s : ℕ) (μ : (∀ κ, Helper κ) → Law α) : Prop :=
  ∃ A : Law (QueryAlg (Query (∀ κ, Helper κ)) (Answer (∀ κ, Helper κ)) α),
    (∀ Z, μ Z = A.map fun a => a.run (ask Z)) ∧
    ∀ a ∈ A.support, ∀ Z : ∀ κ, Helper κ, (a.asked (ask Z)).length ≤ s ∧ ∀ x ∈ a.asked (ask Z), x.1.val ≤ s

theorem HasSize.const (s : ℕ) (a : α) : HasSize s fun _ => Law.pure a :=
  ⟨.pure (.ret a), fun _ => rfl, fun _ h _ => by
    obtain rfl := Finset.mem_singleton.1 (Law.support_pure _ ▸ h)
    simp⟩

theorem HasSize.mono {μ : (∀ κ, Helper κ) → Law α} {s' : ℕ} (h : HasSize s μ) (le : s ≤ s') : HasSize s' μ :=
  let ⟨A, draws, small⟩ := h
  ⟨A, draws, fun a ha Z => ⟨(small a ha Z).1.trans le, fun x hx => ((small a ha Z).2 x hx).trans le⟩⟩

theorem HasSize.map {μ : (∀ κ, Helper κ) → Law α} (h : HasSize s μ) (f : α → β) : HasSize s fun Z => (μ Z).map f := by
  obtain ⟨A, draws, small⟩ := h
  refine ⟨A.map (QueryAlg.map f), fun Z => by simp only [draws, Law.map_map, QueryAlg.run_map], fun _ mem Z => ?_⟩
  obtain ⟨a, ha, rfl⟩ := Law.mem_support_map.1 mem
  simpa only [QueryAlg.asked_map] using small a ha Z

/-- The larger security parameters do not matter. -/
theorem HasSize.congr {μ : (∀ κ, Helper κ) → Law α} (h : HasSize s μ) {Z Z' : ∀ κ, Helper κ}
    (same : ∀ κ : Param, κ.val ≤ s → Z' κ = Z κ) : μ Z' = μ Z := by
  obtain ⟨A, draws, small⟩ := h
  rw [draws, draws]
  exact A.map_congr_support fun a ha => QueryAlg.run_congr fun x hx =>
    congrArg (fun H : Helper x.1 => (⟨x.1, ask H x.2⟩ : Σ κ, Answer (Helper κ))) (same x.1 ((small a ha Z).2 x hx))

/-- Proposition 11.1 with error `2 / U`. The parameters at which the inverter never refuses are so small that the bound
on stability says nothing there, so we need not mention them again. -/
theorem exists_stable_sampler {μ : (∀ κ, Helper κ) → Law (Y × K)} (h : HasSize s μ) {U : ℕ} (pos : 0 < U) :
    ∃ samp : World → Y → Law K,
      (∀ (κ : Param) y, StableAt κ ((6 * (s : ℝ) ^ 3 + 601) * U / 2 ^ κ.val) fun Z => samp Z y) ∧
      ∀ N ≥ s, ((randomWorld N).ex fun Z => statDist (μ Z.toHelper) (resampled (μ Z.toHelper) (samp Z))) ≤ 2 / U := by
  obtain ⟨A, draws, small⟩ := h
  have hU : (0 : ℝ) < U := Nat.cast_pos.2 pos
  have cube : (0 : ℝ) ≤ (s : ℝ) ^ 3 * U := by positivity
  obtain ⟨samp, -, stable, close⟩ := exists_sampler A s (Nat.clog 2 ((6 * s ^ 3 + 1) * U)) (3 * U)
    (fun a ha _ => (small a ha _).1) fun a ha _ => (small a ha _).2
  refine ⟨samp, fun κ y => ?_, fun N hN => ?_⟩
  · rcases le_or_gt (Nat.clog 2 ((6 * s ^ 3 + 1) * U)) κ.val with large | small
    · refine (stable κ large y).mono ?_
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by push_cast; linarith) (by positivity)
    · have : (2 : ℝ) ^ κ.val < (6 * (s : ℝ) ^ 3 + 1) * U := mod_cast Nat.pow_lt_of_lt_clog small
      exact fun _ _ _ _ _ => Law.ex_le_const _ fun _ =>
        (statDist_le_one _ _).trans ((one_le_div (by positivity)).2 (by linarith))
  · have refuses : (3 / 4 : ℝ) ^ (3 * U) ≤ 1 / U :=
      calc _ ≤ (1 / 2 : ℝ) ^ U := by rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) U
        _ ≤ _ := by rw [one_div_pow]; exact one_div_le_one_div_of_le hU (mod_cast Nat.lt_two_pow_self.le)
    have errs : (6 * (s : ℝ) ^ 3 + 1) / 2 ^ Nat.clog 2 ((6 * s ^ 3 + 1) * U) ≤ 1 / U := by
      rw [div_le_div_iff₀ (by positivity) hU, one_mul]
      exact_mod_cast Nat.le_pow_clog one_lt_two _
    simp only [draws]
    exact (close _ fun κ hκ => randomWorld_uniformAt (hκ.trans hN)).trans ((add_le_add errs refuses).trans_eq (by ring))

/-- The attack on a puzzle of size `s`. Its answers to different `y` are drawn independently, from `ν Z y`. -/
theorem exists_stable_attack : ∃ b : ℕ → ℕ, PolyBounded b ∧ Monotone b ∧
    ∀ (s : ℕ) (μ : (∀ κ, Helper κ) → Law (Str s × Str s)), HasSize s μ → ∃ ν : World → Str s → Law (Str s),
      (∀ (κ : Param) y, StableAt κ (b s / 2 ^ κ.val) fun Z => ν Z y) ∧
      ∀ N ≥ s, ((randomWorld N).ex fun Z => (Law.pi (ν Z)).pr fun g => ¬Solves (1 / (s + 2)) (μ Z.toHelper) g) ≤
        1 / (4 * ((s : ℝ) + 2) ^ 3) := by
  let T (s : ℕ) := 16 * (s + 2) ^ 4
  let m (s : ℕ) := 2 * (s + 2) * (s + T s)
  let U (s : ℕ) := 2 * (m s + 3) * T s
  have loss : PolyBounded fun s => (m s + 1) * ((6 * s ^ 3 + 601) * U s) := by simp only [U, m, T]; fun_prop
  obtain ⟨b, poly, mono, le⟩ := loss.exists_monotone
  refine ⟨b, poly, mono, fun s μ h => ?_⟩
  obtain ⟨samp, stable, close⟩ := exists_stable_sampler h (U := U s) (by positivity)
  refine ⟨fun Z y => plurality (m s) (samp Z y), fun κ y => (((stable κ y).iid (m s + 1)).map mode).mono ?_,
    fun N hN => ?_⟩
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mod_cast le s) (by positivity)
  · have hs : (0 : ℝ) < s + 2 := by positivity
    have hT : (0 : ℝ) < T s := by positivity
    set γ : ℝ := 1 / (2 * (s + 2)) with hγ
    have pos : 0 < γ := by positivity
    have unlikely : Fintype.card (Str s) * Real.exp (-γ) ^ (m s + 1) ≤ 1 / T s := by
      have step : Real.exp (-γ) ^ (2 * (s + 2)) ≤ 1 / 2 := by
        rw [← Real.exp_nat_mul, show ((2 * (s + 2) : ℕ) : ℝ) * -γ = -1 by rw [hγ]; push_cast; field_simp, Real.exp_neg,
          ← one_div]
        exact one_div_le_one_div_of_le two_pos (by linarith [Real.add_one_le_exp 1])
      calc _ ≤ (2 : ℝ) ^ s * (Real.exp (-γ) ^ (2 * (s + 2))) ^ (s + T s) := by
            rw [card_str, ← pow_mul, Nat.cast_pow, Nat.cast_ofNat]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (Real.exp_nonneg _)
              (Real.exp_le_one_iff.2 (by linarith)) (Nat.le_succ _)) (by positivity)
        _ ≤ 2 ^ s * (1 / 2) ^ (s + T s) := by gcongr
        _ = 1 / 2 ^ T s := by rw [one_div_pow, pow_add]; field_simp
        _ ≤ _ := one_div_le_one_div_of_le hT (mod_cast Nat.lt_two_pow_self.le)
    rw [show 1 / ((s : ℝ) + 2) = 2 * γ by rw [hγ]; field_simp]
    calc _ ≤ _ := Law.ex_mono _ fun Z : World => pr_not_solves_le (μ Z.toHelper) (samp Z) (m s) pos
      _ ≤ ((m s + 3) * (2 / U s) + 1 / T s) / γ := by
        rw [Law.ex_div_const, Law.ex_add, Law.ex_const, Law.ex_const_mul]
        exact div_le_div_of_nonneg_right
          (add_le_add (mul_le_mul_of_nonneg_left (close N hN) (by positivity)) unlikely) pos.le
      _ = _ := by
        have : (0 : ℝ) < m s + 3 := by positivity
        have eU : (U s : ℝ) = 2 * (m s + 3) * (16 * (s + 2) ^ 4) := by simp [U, T]
        have eT : (T s : ℝ) = 16 * (s + 2) ^ 4 := by simp [T]
        rw [eU, eT, hγ]
        field_simp
        ring

end OneWayHelp
