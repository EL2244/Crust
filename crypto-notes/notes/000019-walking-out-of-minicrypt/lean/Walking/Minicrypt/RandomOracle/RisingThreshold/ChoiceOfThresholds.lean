import Walking.Minicrypt.HeavyQueries.ProtocolAsGame
import Walking.Minicrypt.RandomOracle.RisingThreshold.Eavesdropper
import Walking.Minicrypt.RandomOracle.RisingThreshold.ShortSchedules
/-! Converts a numerical schedule into attack parameters against parties making nA and nB queries. Proves that a loss
bound of δ is reached within 17·nA·nB/δ² steps, and within 42β·nA·nB/δ steps for schedules scaled by a factor β≥1. -/
namespace HeavyQueries
open QueryModel

def top {nA nB : Nat} (c : Thresholds nA nB) (k : Nat) : Rat :=
  c.cA k * nB + c.cB k * nA + c.dA k * nA + c.dB k * nB

def Scaled {nA nB : Nat} (c : Thresholds nA nB) (β : Rat) : Prop :=
  1 ≤ c.u 0 ∧ ∀ k, β * c.lam k ≤ c.dA k * c.θA (k + 1) ∧ β * c.lam k ≤ c.dB k * c.θB (k + 1)

theorem sched_of {nA nB : Nat} (hA : 0 < nA) (hB : 0 < nB) {β : Rat} (hβ : 1 ≤ β) {N : Nat}
    {s : Scheduling.Numbers} (h : Scheduling.Schedule (β * nA * nB) N s) :
    ∃ c : Thresholds nA nB, Scaled c β ∧ c.u N + top c N = s.W 0 ∧ c.v N + top c N = s.V N := by
  have le := @Rat.le_of_lt
  have pA : (0 : Rat) < nA := by exact_mod_cast hA
  have pB : (0 : Rat) < nB := by exact_mod_cast hB
  obtain ⟨a, iA, eA⟩ := exists_inv pA
  obtain ⟨b, iB, eB⟩ := exists_inv pB
  have m0 : 0 < β * nA * nB := Rat.mul_pos (Rat.mul_pos (by grind) pA) pB
  have i0 := Rat.inv_pos.2 m0
  have ei : β * (β * nA * nB)⁻¹ = a * b := by
    have := Rat.mul_inv_cancel (β * nA * nB) (by grind)
    generalize (β * nA * nB)⁻¹ = i at this
    grind
  have r := fun k => h.range (N - k) (Nat.sub_le _ _)
  have g := fun k => h.guess (N - k) (Nat.sub_le _ _)
  have t := fun k => h.time (N - k) (Nat.sub_le _ _)
  have l0 := fun k => Rat.mul_nonneg (Rat.mul_nonneg (r k).2.2.2.1 (le (r (k + 1)).1)) (le i0)
  have mq : ∀ k, (s.c (N - (k + 1)) ≤ s.c (N - k) ∧ s.d (N - (k + 1)) ≤ s.d (N - k)) ∧
      s.W (N - k) - s.W (N - (k + 1)) ≤ s.d (N - k) * s.ε (N - (k + 1)) * (β * nA * nB)⁻¹ := by
    intro k
    by_cases hk : k < N
    · rw [show N - k = N - (k + 1) + 1 by omega, ← Rat.div_def]
      exact ⟨h.mono _ (by omega), h.query _ (by omega)⟩
    · have := l0 k
      rw [show N - k = N - (k + 1) by omega] at this ⊢
      exact ⟨⟨Rat.le_refl, Rat.le_refl⟩, by rw [Rat.sub_self]; exact this⟩
  have tp : ∀ k, 2 * s.c (N - k) + 2 * s.d (N - k) ≤ s.V N := by
    intro k
    induction k with
    | zero => exact Rat.le_refl
    | succ k ih => have := (mq k).1; grind
  have hl : 1 ≤ s.lam (N - 0) := h.last
  have w0 : s.W 0 = s.W (N - N) := by rw [Nat.sub_self]
  rw [w0]
  unfold Scheduling.Numbers.W at t mq ⊢
  clear w0 h m0
  generalize (β * nA * nB)⁻¹ = i at *
  generalize s.V N = V at *
  obtain ⟨E, hE⟩ : ∃ E : Nat → Rat, ∀ k, s.ε (N - k) = E k := ⟨_, fun _ => rfl⟩
  obtain ⟨C, hC⟩ : ∃ E : Nat → Rat, ∀ k, s.c (N - k) = E k := ⟨_, fun _ => rfl⟩
  obtain ⟨D, hD⟩ : ∃ E : Nat → Rat, ∀ k, s.d (N - k) = E k := ⟨_, fun _ => rfl⟩
  obtain ⟨U, hU⟩ : ∃ E : Nat → Rat, ∀ k, s.lam (N - k) = E k := ⟨_, fun _ => rfl⟩
  simp only [hE, hC, hD, hU] at r g t l0 mq tp ⊢
  rw [hU] at hl
  clear hE hC hD hU
  obtain ⟨J, j0, j1, j2⟩ : ∃ J : Nat → Rat, (∀ k, 0 ≤ J k) ∧
      (∀ k, 1 + (V - 2 * C k - 2 * D k) - U k ≤ J k) ∧ ∀ k, E k * J k ≤ C k * (1 - 2 * E k) := by
    clear ei eA eB
    refine ⟨fun k => if 0 ≤ 1 + V - (U k + 2 * C k + 2 * D k) then 1 + V - (U k + 2 * C k + 2 * D k)
      else 0, fun k => by grind, fun k => by grind, fun k => ?_⟩
    dsimp only
    split
    · exact t k
    · rw [Rat.mul_zero]
      exact Rat.mul_nonneg (r k).2.2.1 (by have := (r k).2.1; grind)
  have sc : ∀ k, β * (D k * E (k + 1) * i) = D k * a * (E (k + 1) * b) := fun k => by grind
  have sc' : ∀ k, β * (D k * E (k + 1) * i) = D k * b * (E (k + 1) * a) := fun k => by grind
  have up : ∀ k, D k * E (k + 1) * i ≤ β * (D k * E (k + 1) * i) := fun k => by
    have := Rat.mul_le_mul_of_nonneg_right hβ (l0 k)
    rwa [Rat.one_mul] at this
  clear ei
  have dl : ∀ k, (C k * b - C (k + 1) * b) * nB + (C k * a - C (k + 1) * a) * nA
      + (D k * a - D (k + 1) * a) * nA + (D k * b - D (k + 1) * b) * nB
      = 2 * C k + 2 * D k - 2 * C (k + 1) - 2 * D (k + 1) := fun k => by grind
  have tt : C N * b * nB + C N * a * nA + D N * a * nA + D N * b * nB = 2 * C N + 2 * D N := by
    grind
  have ta : ∀ k, nA * (E k * a) = E k := fun k => by grind
  have tb : ∀ k, nB * (E k * b) = E k := fun k => by grind
  clear eA eB
  refine ⟨{
    ε := E, θA := fun k => E k * b, θB := fun k => E k * a
    cA := fun k => C k * b, cB := fun k => C k * a
    dA := fun k => D k * a, dB := fun k => D k * b
    lam := fun k => D k * E (k + 1) * i
    u := U, v := fun k => V - 2 * C k - 2 * D k, J := J
    ε0 := fun k => le (r k).1
    ε1 := fun k => by have := (r k).2.1; grind
    θA0 := fun k => le (Rat.mul_pos (r k).1 iB), θB0 := fun k => le (Rat.mul_pos (r k).1 iA)
    hA := fun k => rle_of_eq (tb k), hB := fun k => rle_of_eq (ta k)
    cA0 := fun k => Rat.mul_nonneg (r k).2.2.1 (le iB)
    cB0 := fun k => Rat.mul_nonneg (r k).2.2.1 (le iA)
    J0 := j0, hJ := j1
    hcA := fun k => by have := Rat.mul_le_mul_of_nonneg_right (j2 k) (le iB); grind
    hcB := fun k => by have := Rat.mul_le_mul_of_nonneg_right (j2 k) (le iA); grind
    dA0 := fun k => Rat.mul_nonneg (r k).2.2.2.1 (le iA)
    dB0 := fun k => Rat.mul_nonneg (r k).2.2.2.1 (le iB)
    lam0 := l0
    hdA := fun k => sc k ▸ up k, hdB := fun k => sc' k ▸ up k
    mcA := fun k => Rat.mul_le_mul_of_nonneg_right (mq k).1.1 (le iB)
    mcB := fun k => Rat.mul_le_mul_of_nonneg_right (mq k).1.1 (le iA)
    mdA := fun k => Rat.mul_le_mul_of_nonneg_right (mq k).1.2 (le iA)
    mdB := fun k => Rat.mul_le_mul_of_nonneg_right (mq k).1.2 (le iB)
    v0 := fun k => by have := tp k; grind
    hv := fun k => by rw [dl]; grind
    hu := fun k => by have := (mq k).2; rw [dl]; grind
    hue := g
    hu0 := Or.inl hl }, ⟨hl, fun k => ⟨rle_of_eq (sc k), rle_of_eq (sc' k)⟩⟩, ?_, ?_⟩
  · simp only [top]; rw [tt]; grind
  · simp only [top]; rw [tt]; grind

theorem one_le_mu {nA nB : Nat} (hA : 0 < nA) (hB : 0 < nB) {β : Rat} (hβ : 1 ≤ β) :
    1 ≤ β * nA * nB := by
  have h : (1 : Rat) ≤ (nA : Rat) * nB := by exact_mod_cast Nat.mul_pos hA hB
  have := Rat.mul_le_mul_of_nonneg_left h (show 0 ≤ β by grind)
  grind

theorem thresholds_quadratic {nA nB : Nat} (hA : 0 < nA) (hB : 0 < nB) {δ : Rat} (h0 : 0 < δ) (h1 : δ ≤ 1) :
    ∃ (c : Thresholds nA nB) (N : Nat), N * (δ * δ) ≤ 17 * nA * nB ∧ c.u N + top c N ≤ δ := by
  have m := one_le_mu hA hB (β := 1) Rat.le_refl
  obtain ⟨N, s, a, b, c, _⟩ := short_sq m h0 h1
  obtain ⟨k, _, e, _⟩ := sched_of hA hB Rat.le_refl b
  exact ⟨k, N, by grind, e ▸ c⟩

theorem thresholds_linear {nA nB : Nat} (hA : 0 < nA) (hB : 0 < nB) {β δ : Rat} (hβ : 1 ≤ β) (h0 : 0 < δ)
    (h1 : δ ≤ 1) : ∃ (c : Thresholds nA nB) (N : Nat), Scaled c β ∧ N * δ ≤ 42 * β * nA * nB ∧
      c.u N + top c N ≤ δ ∧ (c.v N + top c N ≤ 3 / 10 ∨ c.v N + top c N ≤ 3 * δ / 4) := by
  obtain ⟨N, s, a, b, c, d⟩ := short_lin (one_le_mu hA hB hβ) h0 h1
  obtain ⟨k, f, e, e'⟩ := sched_of hA hB hβ b
  exact ⟨k, N, f, by grind, e ▸ c, by rw [e']; grind⟩

end HeavyQueries
