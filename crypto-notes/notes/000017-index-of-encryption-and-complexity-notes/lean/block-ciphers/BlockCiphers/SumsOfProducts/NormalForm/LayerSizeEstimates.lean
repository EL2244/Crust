import BlockCiphers.SumsOfProducts.NormalForm.GreedyCodes
import Foundations.Math.Roots

/-! These are the size estimates for the induction over the layers of a circuit. They show that windows are short
(`pow_mul_le_of_window`), bound the numbers of windows and questions, choose the number of players as a small root
of `u` (`exists_players`), and provide the teams (`exists_teams_div`). -/

open scoped Classical

noncomputable section

namespace Pke.NormalForm

open Finset

/-- In a family of product shape the windows are short. -/
theorem pow_mul_le_of_window {d w a k l z S c u N : ℕ} (hw : 2 ≤ w) (hk : 8 * (k + 1) ≤ a) (hz : 4 * z ≤ l)
    (hS : S ^ (8 * c) ≤ u) (hu : u ≤ (w ^ a) ^ (l * c)) (hc : 2 ^ (8 * c) ≤ u)
    (hd : d * (w ^ a) ^ l ≤ S * 2 ^ l * (w ^ a) ^ z * (w ^ k) ^ l * (2 * N)) : d ^ (8 * c) * u ≤ N ^ (8 * c) := by
  have hw₀ : 0 < w := by omega
  -- subsets of places and spaces contribute `W ^ (l / 8)`; exceptional places contribute `W ^ (l / 4)`
  have h₁ : (2 ^ l * (w ^ k) ^ l) ^ 8 ≤ (w ^ a) ^ l := by
    calc (2 ^ l * (w ^ k) ^ l) ^ 8 ≤ (w ^ l * (w ^ k) ^ l) ^ 8 := by gcongr
      _ = (w ^ (8 * (k + 1))) ^ l := by ring
      _ ≤ (w ^ a) ^ l := by gcongr
  have h₂ : ((w ^ a) ^ z) ^ 8 ≤ ((w ^ a) ^ l) ^ 2 := by
    rw [← pow_mul (w ^ a), ← pow_mul (w ^ a)]
    exact Nat.pow_le_pow_right (by positivity) (by omega)
  rw [pow_mul] at hu
  have hT : 0 < (w ^ a) ^ l := by positivity
  generalize (w ^ a) ^ l = T at hu hd h₁ h₂ hT
  have h₃ : d ^ 8 * T ^ 5 ≤ S ^ 8 * 2 ^ 8 * N ^ 8 := by
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.pow_pos hT (n := 3))
    calc d ^ 8 * T ^ 5 * T ^ 3 = (d * T) ^ 8 := by ring
      _ ≤ (S * 2 ^ l * (w ^ a) ^ z * (w ^ k) ^ l * (2 * N)) ^ 8 := Nat.pow_le_pow_left hd 8
      _ = S ^ 8 * 2 ^ 8 * N ^ 8 * (((w ^ a) ^ z) ^ 8 * (2 ^ l * (w ^ k) ^ l) ^ 8) := by ring
      _ ≤ S ^ 8 * 2 ^ 8 * N ^ 8 * (T ^ 2 * T) := by gcongr
  have hU : 1 ≤ T ^ c := Nat.pow_pos hT
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.mul_pos hU hU)
  calc d ^ (8 * c) * u * (T ^ c * T ^ c) ≤ d ^ (8 * c) * T ^ c * (T ^ c * T ^ c) * (T ^ c * T ^ c) :=
      le_mul_of_le_of_one_le (by gcongr) (Nat.mul_pos hU hU)
    _ = (d ^ 8 * T ^ 5) ^ c := by ring
    _ ≤ (S ^ 8 * 2 ^ 8 * N ^ 8) ^ c := Nat.pow_le_pow_left h₃ c
    _ = N ^ (8 * c) * (S ^ (8 * c) * 2 ^ (8 * c)) := by
      simp only [mul_pow, pow_mul]
      ac_rfl
    _ ≤ N ^ (8 * c) * (T ^ c * T ^ c) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (hS.trans hu) (hc.trans hu))

theorem pow_mul_le_mono {d ε ε' u N : ℕ} (h : d ^ ε * u ≤ N ^ ε) (hd : d ≤ N) (hε : ε ≤ ε') :
    d ^ ε' * u ≤ N ^ ε' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hε
  rw [pow_add, pow_add, mul_right_comm]
  exact Nat.mul_le_mul h (Nat.pow_le_pow_left hd k)

/-- Bound on the number of questions when a layer is added. -/
theorem questions_succ_le {m u ρ k i : ℕ} (hu : 3 ≤ u) :
    m * u ^ (ρ + k) + 2 * (m * u ^ k * u ^ (ρ + i)) ≤ m * u ^ (ρ + (k + (i + 1))) := by
  have h : m * u ^ (ρ + k) ≤ m * u ^ k * u ^ (ρ + i) := by
    rw [mul_assoc, ← pow_add]
    exact Nat.mul_le_mul_left m (Nat.pow_le_pow_right (by omega) (by omega))
  calc _ ≤ 3 * (m * u ^ k * u ^ (ρ + i)) := by omega
    _ ≤ u * (m * u ^ k * u ^ (ρ + i)) := by gcongr
    _ = _ := by ring

/-- Bounds on the number of windows once the places are shared among teams of length `l'`. -/
theorem pow_le_le_pow_of_teams {W l l' Λ Λ' c u : ℕ} (hW : 1 ≤ W) (hlo : W ^ (l * max Λ 1) ≤ u) (hhi : u ≤ W ^ (l * c))
    (h₁ : max Λ' 1 * l' ≤ l) (h₂ : l ≤ 2 * max Λ' 1 * l') : W ^ (l' * Λ') ≤ u ∧ u ≤ W ^ (l' * (2 * max Λ' 1 * c)) := by
  refine ⟨le_trans (Nat.pow_le_pow_right hW ?_) hlo, hhi.trans (Nat.pow_le_pow_right hW ?_)⟩
  · calc l' * Λ' ≤ max Λ' 1 * l' := by rw [mul_comm]; gcongr; omega
      _ ≤ l * max Λ 1 := h₁.trans (Nat.le_mul_of_pos_right _ (by omega))
  · calc l * c ≤ 2 * max Λ' 1 * l' * c := by gcongr
      _ = _ := by ring

/-- Bound on the number of questions when a coordinate is added. -/
theorem count_succ_le {m u : ℕ} (hu : 2 ≤ u) (H : ℕ) :
    m * u ^ 4 + m * u ^ 4 * u ^ (5 * H + 1) ≤ m * u ^ (5 * (H + 1) + 1) :=
  calc m * u ^ 4 + m * u ^ 4 * u ^ (5 * H + 1) ≤ m * u ^ 4 * u ^ (5 * H + 1) * 2 := by
        have := Nat.le_mul_of_pos_right (m * u ^ 4) (Nat.pow_pos (n := 5 * H + 1) (Nat.zero_lt_of_lt hu))
        omega
    _ ≤ m * u ^ 4 * u ^ (5 * H + 1) * u := Nat.mul_le_mul_left _ hu
    _ = m * u ^ (5 * (H + 1) + 1) := by ring

/-- The number `t` of players is chosen as a small root of `u`. -/
theorem exists_players (G E σ H : ℕ) : ∃ k, ∀ t₀, ∃ u₀, ∀ u ≥ u₀, ∃ t ≥ t₀, 1 ≤ t ∧ u ≤ t ^ k ∧ t ≤ u ∧ H * t ≤ u ∧
    (H * t) ^ (2 * σ) ≤ u ∧ ∀ l, u ≤ 2 ^ (l * E) → t ^ G ≤ 2 ^ l := by
  refine ⟨2 * (G * (E + 1) + 2 * (2 * σ) + 2), fun t₀ => ?_⟩
  obtain ⟨u₀, h⟩ := exists_root (k := G * (E + 1) + 2 * (2 * σ) + 2) (Nat.succ_pos _) (max t₀ (max H 1))
  refine ⟨u₀, fun u hu => ?_⟩
  obtain ⟨t, ht, h₁, h₂⟩ := h u hu
  have ht₁ : 1 ≤ t := by omega
  have hpow (i : ℕ) (hi : i ≤ G * (E + 1) + 2 * (2 * σ) + 2) : t ^ i ≤ u := (Nat.pow_le_pow_right ht₁ hi).trans h₁
  have hH : H * t ≤ t ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right t (by omega)
  refine ⟨t, by omega, ht₁, h₂, by simpa using hpow 1 (by omega), hH.trans (hpow 2 (by omega)),
    (Nat.pow_le_pow_left hH _).trans (by rw [← pow_mul]; exact hpow _ (by omega)), fun l hl => ?_⟩
  rw [← Nat.pow_le_pow_iff_left (n := E + 1) (by omega), ← pow_mul, ← pow_mul]
  exact (hpow _ (by omega)).trans (hl.trans (Nat.pow_le_pow_right (by norm_num) (by gcongr; omega)))

/-- Teams in the form needed for families: the share is `1 / (18 * b ^ 2)` before and `1 / b` after. -/
theorem exists_teams_div {g b l l' K : ℕ} (hg : 0 < g) (hb : 0 < b) (h₁ : g * l' ≤ l) (h₂ : l ≤ 2 * g * l')
    (hK : K ^ g ≤ 2 ^ l') : ∃ I : Fin K → (Fin l' ↪ Fin l), ∀ Z : Finset (Fin l), 36 * b ^ 2 * #Z ≤ 2 * l →
      #{k | l' / b < #{p | I k p ∈ Z}} ≤ g := by
  obtain ⟨I, hI⟩ := exists_teams hg hK (Fin l) (by simpa using h₁)
  refine ⟨I, fun Z hZ => le_trans (card_le_card fun k hk => ?_) (hI (3 * b) Z (by nlinarith))⟩
  simp only [mem_filter, mem_univ, true_and, Nat.div_lt_iff_lt_mul hb] at hk ⊢
  nlinarith

/-- The length of the teams suffices for the number of players. -/
theorem le_two_pow_div {w a g c l u : ℕ} (hw : 1 ≤ w) (hg : 0 < g) (hlo : (w ^ a) ^ (g * c) < u)
    (hhi : u ≤ (w ^ a) ^ (l * c)) : l ≤ 2 * g * (l / g) ∧ u ≤ 2 ^ (l / g * (w * (a * (2 * g * c)))) := by
  have hW : 1 ≤ w ^ a := Nat.one_le_pow _ _ hw
  have hgl : g ≤ l := by
    by_contra! hlt
    have : (w ^ a) ^ (l * c) ≤ (w ^ a) ^ (g * c) := by gcongr
    omega
  have hl := (lt_two_mul_mul_div (Nat.div_pos hgl hg)).le
  refine ⟨hl, ?_⟩
  calc u ≤ (w ^ a) ^ (2 * g * (l / g) * c) := hhi.trans (by gcongr)
    _ = w ^ (a * (2 * g * (l / g) * c)) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ (w * (a * (2 * g * (l / g) * c))) := pow_le_two_pow_mul _ _
    _ = _ := by congr 1; ring

/-- Bound on the number of windows on which questions are asked for a single layer. -/
theorem windows_le {u ρ H : ℕ} (hρ : 1 ≤ ρ) : (H + 1) * u + H * u ^ ρ ≤ (2 * H + 1) * u ^ ρ :=
  calc _ ≤ (H + 1) * u ^ ρ + H * u ^ ρ := by gcongr; exact Nat.le_self_pow (by omega) u
    _ = _ := by ring

/-- Bound on the number of questions asked for a single layer. -/
theorem questions_le {m u t ρ H : ℕ} (hu : 1 ≤ u) (ht : H * t ≤ u) :
    m * u ^ (5 * H + 1) + H * u ^ ρ * (m * u ^ (5 * H) * t) ≤ 2 * (m * u ^ (ρ + (5 * H + 1))) := by
  have h₁ : m * u ^ (5 * H + 1) ≤ m * u ^ (ρ + (5 * H + 1)) :=
    Nat.mul_le_mul_left m (Nat.pow_le_pow_right hu (by omega))
  have h₂ : H * u ^ ρ * (m * u ^ (5 * H) * t) ≤ m * u ^ (ρ + (5 * H + 1)) :=
    calc _ = m * (u ^ ρ * u ^ (5 * H)) * (H * t) := by ring
      _ ≤ m * (u ^ ρ * u ^ (5 * H)) * u := by gcongr
      _ = _ := by ring
  omega

end Pke.NormalForm
