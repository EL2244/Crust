import BlockCiphers.SumsOfProducts.NumberOnTheForehead.GeometricDecayOfDegrees
import BlockCiphers.SumsOfProducts.NumberOnTheForehead.MergingParameters
import Foundations.Math.Growth

/-! The parameters for merging `m` functions are chosen in terms of a scale `ℓ` (`params`). For all large `ℓ` and `2
≤ m ≤ 2 ^ ℓ` they satisfy the required inequalities (`params_valid`), and `params_cost` bounds the resulting numbers
of summands and operations. -/

open scoped Classical

noncomputable section

namespace Pke.Keys.Forehead

open Filter

/-- The values of the parameters for scale `ℓ`. -/
def params (ℓ m : ℕ) : Params where
  lam := 12 * ℓ
  L := 7 * ℓ
  m := m
  q := ℓ ^ 4
  g := ℓ ^ 5
  u := 2 ^ ℓ
  Vmax := 2 ^ ℓ
  γ := ℓ ^ 11
  a := 10 * ℓ
  a' := 6 * ℓ
  N := 2 ^ (4 * ℓ)
  Λ := 84 * ℓ ^ 2
  D n := (fun D => max (lower (7 * ℓ) D) (2 ^ (8 * ℓ)))^[n] (2 ^ (11 * ℓ))

theorem params_valid : ∀ᶠ ℓ : ℕ in atTop, ∀ m, 2 ≤ m → m ≤ 2 ^ ℓ → (params ℓ m).Valid := by
  have hR : UpExp (fun ℓ => steps (7 * ℓ)) 2 := by unfold steps phase; growth
  have hN : ∀ᶠ ℓ : ℕ in atTop, ℓ ^ 5 * (7 * ℓ * (1 + steps (7 * ℓ) * 2) + 1) ≤ 2 ^ ℓ := by growth
  have hD : ∀ᶠ ℓ : ℕ in atTop, 6 * (7 * ℓ) * (7 * ℓ + 1) ≤ 2 ^ ℓ := by growth
  have hE : ∀ᶠ ℓ : ℕ in atTop, ℓ ^ 4 * (2 * ℓ ^ 5) * steps (7 * ℓ) ≤ 2 ^ ℓ := by growth
  have hΛ : ∀ᶠ ℓ : ℕ in atTop, ℓ ^ 5 * (84 * ℓ ^ 2) + 1 ≤ 2 ^ ℓ := by growth
  have hq : ∀ᶠ ℓ : ℕ in atTop, 2 * (84 * ℓ ^ 2) * ℓ ≤ ℓ ^ 4 := by growth
  have hγ : ∀ᶠ ℓ : ℕ in atTop,
      12 * ℓ * (1 + 2 * ℓ ^ 4 * (7 * ℓ) * steps (7 * ℓ) * (steps (7 * ℓ) + 1)) ≤ ℓ ^ 11 := by growth
  filter_upwards [hN, hD, hE, hΛ, hq, hγ, eventually_ge_atTop 1] with ℓ hN hD hE hΛ hq hγ hℓ m hm hm'
  have one : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow
  have le {a b : ℕ} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right two_pos h
  have lt {a b : ℕ} (h : a < b) : 2 ^ a < 2 ^ b := Nat.pow_lt_pow_right one_lt_two h
  have field {x : ℕ} (h : x ≤ 2 ^ (11 * ℓ)) : x + 1 < 2 ^ (12 * ℓ) := by
    have := lt (show 1 < 11 * ℓ by omega)
    have := le (show 11 * ℓ + 1 ≤ 12 * ℓ by omega)
    omega
  have floor : 6 * (7 * ℓ) * (7 * ℓ + 1) * 2 ^ (7 * ℓ) ≤ 2 ^ (8 * ℓ) :=
    (mul_le_pow_add hD le_rfl).trans (le (by omega))
  have step (n : ℕ) : (params ℓ m).D (n + 1) = max (lower (7 * ℓ) ((params ℓ m).D n)) (2 ^ (8 * ℓ)) :=
    Function.iterate_succ_apply' ..
  have last : (params ℓ m).D (84 * ℓ ^ 2) ≤ 2 ^ (8 * ℓ) := by
    have := iterate_lower_le (L := 7 * ℓ) (F := 2 ^ (8 * ℓ)) (r := 3 * ℓ) (q := 84 * ℓ ^ 2) (by omega)
      (Nat.lt_two_pow_self.le.trans (le (by omega))) (le_of_eq (by ring))
    rwa [← pow_add, show 3 * ℓ + 8 * ℓ = 11 * ℓ by ring] at this
  have hΛ' : 1 ≤ 84 * ℓ ^ 2 := Nat.succ_le_of_lt (by positivity)
  exact {
    one_le_L := (by omega : 1 ≤ 7 * ℓ)
    two_le_m := hm
    one_le_q := Nat.one_le_pow _ _ hℓ
    le_N := calc
      ℓ ^ 5 * (7 * ℓ * width (2 ^ ℓ) (steps (7 * ℓ)) + 1)
        ≤ ℓ ^ 5 * (7 * ℓ * (2 ^ ℓ + steps (7 * ℓ) * (2 ^ ℓ + 2 ^ ℓ)) + 2 ^ ℓ) := by rw [width_eq]; gcongr
      _ = ℓ ^ 5 * (7 * ℓ * (1 + steps (7 * ℓ) * 2) + 1) * 2 ^ ℓ := by ring
      _ ≤ 2 ^ (4 * ℓ) := (mul_le_pow_add hN le_rfl).trans (le (by omega))
    load_lt := (pow_add 2 ℓ (4 * ℓ)).ge.trans_lt (lt (by omega : _ < 6 * ℓ))
    load_le := (pow_add 2 (6 * ℓ) ℓ).ge.trans (le (by omega : _ ≤ 7 * ℓ))
    load_field := field (le (by omega : 7 * ℓ ≤ _))
    le_D
      | 0 => floor.trans (le (by omega : _ ≤ 11 * ℓ))
      | n + 1 => floor.trans ((le_max_right ..).trans (step n).ge)
    lower_le n := (le_max_left ..).trans (step n).ge
    store_lt := (mul_le_pow_add hm' last).trans_lt (lt (by omega : _ < 10 * ℓ))
    store_le := (pow_add 2 (10 * ℓ) ℓ).ge.trans (le (by omega : _ ≤ 11 * ℓ))
    store_field := field le_rfl
    mask_field := field <| calc
      m * (ℓ ^ 4 * (2 ^ (7 * ℓ + 1) * ℓ ^ 5)) * steps (7 * ℓ)
        = m * (ℓ ^ 4 * (2 * ℓ ^ 5) * steps (7 * ℓ)) * 2 ^ (7 * ℓ) := by ring
      _ ≤ _ := (mul_le_pow_add (mul_le_pow_add hm' hE) le_rfl).trans (le (by omega))
    rounds := (Nat.mul_lt_mul_of_pos_right hΛ (Nat.pow_pos (by omega : 0 < 2 * (84 * ℓ ^ 2) - 1))).trans_le
      (two_pow_mul_sub_one_pow_le (by omega) hq)
    growth := hγ }

theorem params_cost : ∀ᶠ ℓ : ℕ in atTop, ∀ m h V, 2 ≤ m → m ≤ 2 ^ ℓ → m ^ h ≤ 2 ^ ℓ →
    let p := params ℓ m
    h * p.q ≤ p.g ∧
      2 * p.m ^ h * p.c₁ + (h * (p.m * p.q) + 1) * (p.lam * (p.γ ^ h * V)) ≤
        2 * m ^ h * ℓ ^ 10 + m * ℓ ^ (11 * h + 7) * V ∧
      2 * p.m ^ h * p.σ₁ + h * (2 * (p.m * p.q) + 1) + 1 ≤ 4 ^ ℓ := by
  have hc : ∀ᶠ ℓ : ℕ in atTop, ℓ ^ 5 * (12 * ℓ) + ℓ ^ 4 * (2 * (12 * ℓ) + ℓ ^ 5 + 1) ≤ ℓ ^ 10 := by growth
  have hV : ∀ᶠ ℓ : ℕ in atTop, (ℓ * ℓ ^ 4 + 1) * (12 * ℓ) ≤ ℓ ^ 7 := by growth
  have hσ : ∀ᶠ ℓ : ℕ in atTop, 2 * (2 * ℓ ^ 5 + 5 * ℓ ^ 4 + 1) + ℓ * (2 * ℓ ^ 4 + 1) + 1 ≤ 2 ^ ℓ := by growth
  filter_upwards [hc, hV, hσ] with ℓ hc hV hσ m h V hm hm' hh
  have one : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow
  have pos : 1 ≤ m := one_le_two.trans hm
  have le : h ≤ ℓ := (Nat.pow_le_pow_iff_right one_lt_two).1 ((Nat.pow_le_pow_left hm h).trans hh)
  refine ⟨(Nat.mul_le_mul_right _ le).trans_eq (pow_succ' ℓ 4).symm, add_le_add (Nat.mul_le_mul_left _ hc) ?_, ?_⟩
  · calc (h * (m * ℓ ^ 4) + 1) * (12 * ℓ * ((ℓ ^ 11) ^ h * V))
        ≤ (ℓ * (m * ℓ ^ 4) + m) * (12 * ℓ * ((ℓ ^ 11) ^ h * V)) := by gcongr
      _ = m * ((ℓ ^ 11) ^ h * ((ℓ * ℓ ^ 4 + 1) * (12 * ℓ))) * V := by ring
      _ ≤ m * ((ℓ ^ 11) ^ h * ℓ ^ 7) * V := by gcongr
      _ = _ := by rw [pow_add, pow_mul]
  · calc 2 * m ^ h * (2 * ℓ ^ 5 + 5 * ℓ ^ 4 + 1) + h * (2 * (m * ℓ ^ 4) + 1) + 1
        ≤ 2 * 2 ^ ℓ * (2 * ℓ ^ 5 + 5 * ℓ ^ 4 + 1) + ℓ * (2 * (2 ^ ℓ * ℓ ^ 4) + 2 ^ ℓ) + 2 ^ ℓ := by gcongr
      _ = 2 ^ ℓ * (2 * (2 * ℓ ^ 5 + 5 * ℓ ^ 4 + 1) + ℓ * (2 * ℓ ^ 4 + 1) + 1) := by ring
      _ ≤ 2 ^ ℓ * 2 ^ ℓ := Nat.mul_le_mul_left _ hσ
      _ = 4 ^ ℓ := (mul_pow ..).symm

end Pke.Keys.Forehead
