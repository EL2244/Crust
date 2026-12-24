import NearLinearGoldreich.Walk.Chain

/-! # A walk with few states (Lemma 8.1(b))

Every step is a power of two. So the distance from the nearer end is always a floating-point number, with a mantissa of at
most 2M and an exponent of at most n. -/
noncomputable section
namespace NearLinearGoldreich
open Pke

/-- μ is a · 2^k for some a ≤ 2M and k ≤ n. -/
def IsFloat (M n μ : ℕ) : Prop := ∃ k ≤ n, 2 ^ k ∣ μ ∧ μ ≤ 2 * (M * 2 ^ k)

variable {M n μ : ℕ}

/-- A number of at least M can be written with a mantissa in [M, 2M). -/
theorem IsFloat.normalize (h : IsFloat M n μ) (hM : 0 < M) (low : M ≤ μ) : ∃ k, 2 ^ k ∣ μ ∧ M * 2 ^ k ≤ μ ∧ μ < 2 * (M * 2 ^ k) := by
  obtain ⟨k, -, dvd, high⟩ := h
  induction k with
  | zero =>
    rcases Nat.lt_or_ge μ (2 * M) with lt | ge
    · exact ⟨0, dvd, by omega, by omega⟩
    · exact ⟨1, by omega, by omega, by omega⟩
  | succ k ih =>
    have double (i : ℕ) : M * 2 ^ (i + 1) = 2 * (M * 2 ^ i) := by ring
    rcases Nat.lt_or_ge (M * 2 ^ (k + 1)) μ with big | small
    · rcases Nat.lt_or_ge μ (2 * (M * 2 ^ (k + 1))) with lt | ge
      · exact ⟨k + 1, dvd, big.le, lt⟩
      · have e : μ = M * 2 ^ (k + 1 + 1) := by rw [double]; omega
        exact ⟨k + 1 + 1, e ▸ Nat.dvd_mul_left .., e.ge, by omega⟩
    · exact ih (Nat.dvd_trans (Nat.pow_dvd_pow 2 k.le_succ) dvd) (double k ▸ small)

/-- Changing the last digit of the mantissa is a step of the right size. -/
theorem IsFloat.exists_step (h : IsFloat M n μ) (hM : 0 < M) (le : μ ≤ M * 2 ^ n) : ∃ s, M * s ≤ μ ∧
    (μ ≤ 2 * (M * s) ∨ s = 0 ∧ μ ≤ M) ∧ IsFloat M n (μ - s) ∧ (μ = M * 2 ^ n ∨ μ + s ≤ M * 2 ^ n ∧ IsFloat M n (μ + s)) := by
  rcases le_total μ M with near | far
  · exact ⟨0, Nat.zero_le _, .inr ⟨rfl, near⟩, h, .inr ⟨le, h⟩⟩
  obtain ⟨k, dvd, low, high⟩ := h.normalize hM far
  have hk : k ≤ n := (Nat.pow_le_pow_iff_right one_lt_two).1 (Nat.le_of_mul_le_mul_left (low.trans le) hM)
  have next {b : ℕ} (hb : 2 ^ k ∣ b) (lt : μ < b) : μ + 2 ^ k ≤ b := by
    have := Nat.le_of_dvd (by omega) (Nat.dvd_sub hb dvd)
    omega
  refine ⟨2 ^ k, low, .inl high.le, ⟨k, hk, Nat.dvd_sub dvd (Nat.dvd_refl _), (Nat.sub_le ..).trans high.le⟩, le.eq_or_lt.imp_right fun lt => ?_⟩
  exact ⟨next (Nat.dvd_trans (Nat.pow_dvd_pow 2 hk) (Nat.dvd_mul_left ..)) lt, k, hk, Nat.dvd_add dvd (Nat.dvd_refl _),
    next ⟨2 * M, by ring⟩ high⟩

theorem exists_chain (hM : 0 < M) (n : ℕ) : ∃ C : Chain M (M * 2 ^ n), Fintype.card C.State ≤ (n + 1) * ((2 * M + 1) * 2) := by
  classical
  obtain ⟨D, hD⟩ : ∃ D, M * 2 ^ n = D := ⟨_, rfl⟩
  let State := {P : Fin (2 * D + 1) // IsFloat M n (distance D P)}
  have start : IsFloat M n (distance D D) := by
    rw [show distance D D = D by unfold distance; omega]
    exact ⟨n, le_rfl, hD ▸ Nat.dvd_mul_left .., by omega⟩
  have moves (x : State) : ∃ (s : ℕ) (up down : State), up.1.1 = x.1.1 + s ∧ down.1.1 + s = x.1.1 ∧
      (M * s ≤ x.1.1 ∧ x.1.1 + M * s ≤ 2 * D) ∧ (distance D x.1 ≤ 2 * (M * s) ∨ s = 0 ∧ distance D x.1 ≤ M) := by
    obtain ⟨⟨P, hP⟩, float : IsFloat M n (distance D P)⟩ := x
    obtain ⟨s, small, large, toward, away⟩ := float.exists_step hM (by unfold distance; omega)
    have := Nat.le_mul_of_pos_left s hM
    have state (P' : ℕ) (e : P' = P + s ∨ P' + s = P) : ∃ y : State, y.1.1 = P' := by
      unfold distance at small toward away
      refine ⟨⟨⟨P', by omega⟩, ?_⟩, rfl⟩
      show IsFloat M n (min P' (2 * D - P'))
      by_cases nearer : min P' (2 * D - P') = min P (2 * D - P) - s
      · rwa [nearer]
      · obtain ⟨_, away⟩ := away.resolve_left (by omega)
        rwa [show min P' (2 * D - P') = min P (2 * D - P) + s by omega]
    unfold distance at small
    obtain ⟨up, hu⟩ := state (P + s) (.inl rfl)
    obtain ⟨down, hd⟩ := state (P - s) (.inr (by omega))
    exact ⟨s, up, down, hu, show _ = P by omega, show _ ≤ P ∧ P + _ ≤ _ by omega, large⟩
  choose step up down hu hd small large using moves
  rw [hD]
  refine ⟨⟨State, ⟨⟨D, by omega⟩, start⟩, fun x c => if c = 0 then up x else down x, fun x => x.1, step, rfl,
    fun x => by simpa using hu x, fun x => by simpa using hd x, small, large⟩, ?_⟩
  have digits (x : State) : ∃ (k : Fin (n + 1)) (a : Fin (2 * M + 1)), distance D x.1 = 2 ^ k.1 * a.1 := by
    obtain ⟨k, hk, ⟨a, e⟩, le⟩ := x.2
    exact ⟨⟨k, by omega⟩, ⟨a, Nat.lt_succ_of_le (Nat.le_of_mul_le_mul_left ((e.ge.trans le).trans_eq (by ring)) k.two_pow_pos)⟩, e⟩
  choose k a e using digits
  refine (Fintype.card_le_of_injective (fun x : State => (k x, a x, decide (x.1.1 ≤ D))) fun x y same => ?_).trans_eq (by simp)
  simp only [Prod.mk.injEq, decide_eq_decide] at same
  have equal : distance D x.1 = distance D y.1 := by rw [e, e, same.1, same.2.1]
  have side := same.2.2
  have := x.1.2
  have := y.1.2
  unfold distance at equal
  exact Subtype.ext (Fin.ext (by omega))

end NearLinearGoldreich
