import CipherToDecoding.Rates.Shapes
import Shared.Cryptography.Noise.FixedWeight
import Shared.Cryptography.Noise.LPN
import Shared.LinearAlgebra.Limits

/-!
# From some hard noise to uniform noise

The argument of Lemma 13.2(b), applied to the noise. Flipping the first `i` equations moves the number of wrong ones in
unit steps, so for some `i` it has any desired value. Permuting the equations and shifting the secret then makes both
uniform. Finally the scale is chosen to suit a given dimension.
-/

noncomputable section
namespace CipherToDecoding.Rates
open Complexity Cryptography Filter Function Matrix
open Fintype (card)

/-- Ones at the first `i` positions. -/
def firstOnes {m : ℕ} (i : ℕ) : Str m := fun j => if j.val < i then 1 else 0

/-- Flipping a prefix of a light vector gives it any weight up to half its length. -/
theorem exists_firstOnes {m w : ℕ} (ν : Str m) (light : hammingNorm ν ≤ w) (half : 2 * w ≤ m) :
    ∃ i ≤ m, hammingNorm (ν + firstOnes i) = w := by
  have step (i : ℕ) : hammingNorm (ν + firstOnes (i + 1)) ≤ hammingNorm (ν + firstOnes i) + 1 := by
    rw [show ν + firstOnes (i + 1) = ν + firstOnes i + (firstOnes (i + 1) - firstOnes i) by abel]
    refine (hammingNorm_add_le _ _).trans (Nat.add_le_add_left (Finset.card_le_one.2 fun a ha b hb => ?_) _)
    have only (j : Fin m) (h : firstOnes (i + 1) j - firstOnes i j ≠ 0) : j.val = i := by
      by_contra ne
      exact h (sub_eq_zero.2 (if_congr (by omega) rfl rfl))
    exact Fin.ext ((only a (Finset.mem_filter.1 ha).2).trans (only b (Finset.mem_filter.1 hb).2).symm)
  have reach (k : ℕ) (h : w ≤ hammingNorm (ν + firstOnes k)) : ∃ i ≤ k, hammingNorm (ν + firstOnes i) = w := by
    induction k with
    | zero => exact ⟨0, le_rfl, le_antisymm (by rwa [show (firstOnes 0 : Str m) = 0 from rfl, add_zero]) h⟩
    | succ k ih =>
      by_cases earlier : w ≤ hammingNorm (ν + firstOnes k)
      · exact (ih earlier).imp fun i hi => ⟨hi.1.trans k.le_succ, hi.2⟩
      · exact ⟨k + 1, le_rfl, by have := step k; omega⟩
  have all : hammingNorm (firstOnes m : Str m) = m := by simp [hammingNorm, firstOnes]
  have := hammingNorm_sub_le (ν + firstOnes m) ν
  rw [add_sub_cancel_left, all] at this
  exact reach m (by omega)

/-- The number of wrong equations can be made exactly `w`. We guess how many to flip. -/
theorem Shape.Noisy.exact_weight {S : Shape} {n : ℕ} (h : S.Noisy n) {m w : ℕ → ℕ} [Few fun s => Fin (m s)]
    (rate : ∀ᶠ s in atTop, m s ≤ 2 ^ (n * s) * w s) (half : ∀ s, 2 * w s ≤ m s) :
    ∃ μ : ∀ s, Law ((S.Col s → F2) × Str (m s)),
      (∀ᶠ s in atTop, ∀ p ∈ (μ s).support, hammingNorm p.2 = w s) ∧ Hard fun s => noisy (μ s) := by
  obtain ⟨μ, sparse, hard⟩ := h fun s => Fin (m s)
  simp only [Fintype.card_fin] at sparse
  have flipped : Hard fun s => noisy ((unif (Fin (m s + 1))).bind fun i =>
      (μ s).map fun p => (p.1, p.2 + firstOnes i.val)) := by
    simp only [noisy_bind]
    refine hard_bind _ fun i _ => ?_
    simpa only [AddMonoidHom.id_apply, add_zero] using hard_transport hard (fun _ => .id _) (fun _ => .id _)
      (fun _ => 0) (fun s => firstOnes (i s).val) (.of_forall fun _ => injective_id) (.of_forall fun _ => surjective_id)
  refine exists_hard_of_likely _ flipped (Few.card fun s => Fin (m s)).succ ?_
  filter_upwards [sparse, rate] with s sparse rate
  simp only [Law.pr_bind, Law.pr_map]
  rw [← div_le_iff₀' (by positivity), ex_pr_comm]
  refine Law.const_le_ex_support (μ s) fun p hp => ?_
  obtain ⟨i, le, hi⟩ := exists_firstOnes p.2
    (Nat.le_of_mul_le_mul_left ((sparse p hp).2.trans rate) (Nat.two_pow_pos _)) (half s)
  refine le_of_eq_of_le ?_ ((unif (Fin (m s + 1))).mass_le_pr (a := ⟨i, Nat.lt_succ_of_le le⟩) hi)
  rw [mass_unif, Fintype.card_fin, Fintype.card_fin]

/-- Adding a uniform vector to the secret and permuting the equations at random gives the standard problem. -/
theorem shuffle_eq_decoding {X : Type} {m k w : ℕ} (pad : X → Str k) {ν : Law (X × Str m)}
    (exactly : ∀ p ∈ ν.support, hammingNorm p.2 = w) :
    ((unif (Str k)).bind fun e₀ => (unif (Equiv.Perm (Fin m))).bind fun σ =>
      noisy (ν.map fun p => (pad p.1 + e₀, p.2 ∘ σ))) = (decoding m k w).planted := by
  unfold noisy decoding NoisyEquations.planted
  same_law φ
  simp only [Law.ex_comm _ ν]
  refine (Law.ex_congr_support _ fun p hp => ?_).trans (Law.ex_const ν _)
  rw [← exactly p hp, ← law_perm_eq_fixedWeight]
  draw A from unif (Matrix (Fin m) (Fin k) F2)
  refine Eq.trans ?_ (ex_shift (pad p.1) _).symm
  simp only [ex_law, add_comm (pad p.1)]

/-- **Lemma 13.2(b),** for the noise. Random codes of length `m` and dimension `k` are hard to decode from exactly `w`
errors. -/
theorem Shape.Noisy.hard_decoding {S : Shape} {n : ℕ} (h : S.Noisy n) {k m w : ℕ → ℕ} [Few fun s => Fin (k s)]
    [Few fun s => Fin (m s)] (wide : ∀ᶠ s in atTop, card (S.Col s) ≤ k s)
    (rate : ∀ᶠ s in atTop, m s ≤ 2 ^ (n * s) * w s) (half : ∀ s, 2 * w s ≤ m s) :
    Hard fun s => (decoding (m s) (k s) (w s)).planted := by
  obtain ⟨ν, exactly, hard⟩ := h.exact_weight rate half
  obtain ⟨f, inj⟩ := exists_injective (A := S.Col) (B := fun s => Fin (k s))
    (by simpa only [Fintype.card_fin] using wide)
  have := S.few.nonempty
  have shuffled : Hard fun s => (unif (Str (k s))).bind fun e₀ => (unif (Equiv.Perm (Fin (m s)))).bind fun σ =>
      noisy ((ν s).map fun p => (p.1 ∘ invFun (f s) + e₀, p.2 ∘ σ)) := by
    refine hard_bind _ fun e₀ _ => hard_bind _ fun σ _ => ?_
    have moved := hard_transport (C' := fun s => Fin (k s)) (Q' := fun s => Fin (m s)) hard
      (fun s => .mk' (· ∘ invFun (f s)) fun _ _ => rfl) (fun s => .mk' (· ∘ σ s) fun _ _ => rfl) e₀ (fun _ => 0)
      (inj.mono fun s inj => (invFun_surjective inj).injective_comp_right)
      (.of_forall fun s => (σ s).injective.surjective_comp_right)
    simpa only [add_zero, AddMonoidHom.mk'_apply] using moved
  exact shuffled.of_alike (.of_eventually_eq (exactly.mono fun s => shuffle_eq_decoding (· ∘ invFun (f s))))

/-- Random codes of dimension `k` and any polynomial length are hard to decode from a fraction `k ^ (-φ)` of errors, or
from any larger fraction up to one half. -/
def ErrorRateHard (φ : ℝ) : Prop :=
  Polynomially fun k S ε => ∀ m w : ℕ, 0 < m → m ≤ S → m ≤ (k : ℝ) ^ φ * w → 2 * w ≤ m → (decoding m k w).SearchHard S ε

/-- At a large scale this holds for all dimensions and lengths up to a feasible bound `B` at once. -/
theorem Shape.Noisy.eventually_searchHard {S : Shape} {n d : ℕ} (h : S.Noisy n) (pos : 0 < n)
    (length : UpTo d fun s => card (S.Col s)) {B : ℕ → ℕ} (hB : Feasible B) (large : ∀ s, 2 ^ (d * s) < B s) :
    ∀ᶠ s in atTop, ∀ k m w, 2 ^ (d * s) ≤ k → k ≤ B s → 0 < m → m ≤ B s → m ≤ 2 ^ (n * s) * w → 2 * w ≤ m →
      (decoding m k w).SearchHard (B s) (1 / B s) := by
  have two (s) : 2 ≤ B s := Nat.one_le_two_pow.trans_lt (large s)
  have all := eventually_forall_of_choices (A := fun _ => ℕ × ℕ × ℕ)
    (Q := fun s (k, m, w) => 2 ^ (d * s) ≤ k ∧ k ≤ B s ∧ 0 < m ∧ m ≤ B s ∧ (1 ≤ s → m ≤ 2 ^ (n * s) * w) ∧ 2 * w ≤ m)
    (P := fun s (k, m, w) => (decoding m k w).SearchHard (B s) (1 / B s))
    (fun s => ⟨(2 ^ (d * s), 2, 1), le_rfl, (large s).le, two_pos, two s,
      fun hs => by rw [mul_one]; exact Nat.one_lt_two_pow (Nat.mul_pos pos hs).ne', le_rfl⟩)
    fun a ha => by
      choose wide k_le m_pos m_le rate half using ha
      have := Few.fin (hB.mono k_le) fun s => (Nat.two_pow_pos _).trans_le (wide s)
      have := Few.fin (hB.mono m_le) m_pos
      exact (h.hard_decoding (k := fun s => (a s).1) (Eventually.mono length fun s h => h.trans (wide s))
        ((eventually_ge_atTop 1).mono rate) half).unpredictable hB (.of_forall fun s => two_pos.trans_le (two s))
  exact all.mono fun s all k m w wide k_le m_pos m_le rate half =>
    all (k, m, w) ⟨wide, k_le, m_pos, m_le, fun _ => rate, half⟩

/-- A secret of length `λ ^ d` that is hard at the noise rate `λ ^ (-n)` makes every rate `k ^ (-φ)` with `φ < n / d`
hard. For the dimension `k` we use the largest scale at which the secret has at most `k` coordinates. -/
theorem Shape.Noisy.errorRateHard {S : Shape} {n d : ℕ} (h : S.Noisy n) (length : UpTo d fun s => card (S.Col s))
    (pos : 0 < d) {φ : ℝ} (nonneg : 0 ≤ φ) (below : φ * d < n) : ErrorRateHard φ := by
  intro c
  let B (s : ℕ) := (2 ^ (d * s) * 2 ^ d) ^ c + 2 ^ (d * s) * 2 ^ d
  have base : 1 < 2 ^ d := Nat.one_lt_two_pow pos.ne'
  have n_pos : 0 < n := Nat.cast_pos.1 ((mul_nonneg nonneg (Nat.cast_nonneg d)).trans_lt below)
  have all := h.eventually_searchHard n_pos length (B := B) (by unfold B; feasible) fun s =>
    Nat.lt_add_left _ (lt_mul_of_one_lt_right (Nat.two_pow_pos _) base)
  have room : ∀ᶠ s : ℕ in atTop, d * (s + 1) * φ ≤ n * s := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (φ * d / (n - φ * d))] with s hs
    rw [div_le_iff₀ (sub_pos.2 below)] at hs
    linarith
  filter_upwards [(Nat.tendsto_log_atTop base).eventually (all.and room), eventually_gt_atTop 0]
    with k ⟨all, room⟩ k_pos m w m_pos m_le rate half
  have lower := Nat.pow_log_le_self (2 ^ d) k_pos.ne'
  have upper := (Nat.lt_pow_succ_log_self base k).le
  generalize Nat.log (2 ^ d) k = s at *
  have real : (k : ℝ) ^ φ ≤ 2 ^ (n * s) :=
    calc (k : ℝ) ^ φ ≤ (2 ^ (d * (s + 1))) ^ φ :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) (by rw [pow_mul]; exact_mod_cast upper) nonneg
      _ ≤ 2 ^ (n * s) := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
        exact Real.rpow_le_rpow_of_exponent_le one_le_two (by push_cast; exact room)
  rw [Nat.pow_succ, ← pow_mul] at upper
  have size : k ^ c ≤ B s := Nat.le_add_right_of_le (Nat.pow_le_pow_left upper c)
  refine NoisyEquations.SearchHard.mono (all k m w (by rwa [pow_mul]) (Nat.le_add_left_of_le upper) m_pos
    (m_le.trans size) ?_ half) size (one_div_natCast_le (Nat.pow_pos k_pos) size)
  exact_mod_cast rate.trans (mul_le_mul_of_nonneg_right real (Nat.cast_nonneg w))

end CipherToDecoding.Rates
