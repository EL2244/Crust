import PlainMinRank.Decomposition.NarrowPads
import PlainMinRank.Decomposition.Independent
import PlainMinRank.Decomposition.Exponents

/-!
# The paper's parameters for Steps 1 and 2 of Proposition 10.1

The constructions are in `NarrowPads` and `Independent`. This file only checks that the printed constants leave room for them.
-/

noncomputable section
namespace PlainMinRank.Tests.CanDecompose

variable {𝒟 : Tests} {ε : ℝ} {ρ lam c M F ν z : ℕ} (can : 𝒟.CanDecompose ε ρ lam c M F ν z)
include can

/-- The gain `z` is small beside the two ends. -/
theorem z_le : 2 ^ 23 * z ≤ ν := by
  obtain ⟨hρ, hl, hc, -, hF⟩ := can.valid
  calc 2 ^ 23 * z = 2 ^ 23 * 1 * 1 ^ 2 * 1 ^ 2 * 1 ^ 2 * z := by ring
    _ ≤ 2 ^ 23 * c * F ^ 2 * lam ^ 2 * ρ ^ 2 * z := by gcongr <;> omega
    _ ≤ ν := can.small

/-- But it is large beside the square root of the number of bits, which is what a blow-up loses. -/
theorem width_le : 50 * (F * ν) ≤ z ^ 2 := by
  obtain ⟨-, hl, -, -, hF⟩ := can.valid
  have : 1 ≤ Nat.clog 2 (100 * lam * F) := Nat.clog_pos one_lt_two (by linarith [Nat.mul_le_mul hl hF])
  calc 50 * (F * ν) = 25 * 1 * 2 * (F * ν) * 1 := by ring
    _ ≤ 25 * lam * F * (F * ν) * Nat.clog 2 (100 * lam * F) := by gcongr
    _ ≤ z ^ 2 := can.large

theorem z_large : 1000 ≤ z := by
  obtain ⟨-, -, -, hM, hF⟩ := can.valid
  have pos : 0 < z := Nat.pos_of_ne_zero fun h => by have := can.fewInputs; rw [h] at this; omega
  have := Nat.mul_le_mul_right ν hF
  exact Nat.le_of_mul_le_mul_right (by linarith [can.z_le, can.width_le]) pos

/-- The number of cuts is negligible beside `2 ^ z`. -/
theorem width_small : (16 * (F * ν)) ^ 2 ≤ 2 ^ z := by
  have := can.z_large
  have : z ≤ 2 ^ (z / 8 + 3) := by have := @Nat.lt_two_pow_self (z / 8); rw [pow_add]; omega
  have width : 16 * (F * ν) ≤ z ^ 2 := by have := can.width_le; omega
  exact Exponents.pow_le (width.trans (Exponents.pow_le this le_rfl)) (by omega)

theorem nonneg : 0 ≤ ε := by
  obtain ⟨_, _, near⟩ := can.hints (2 ^ 1) le_rfl (Nat.pow_le_pow_right two_pos (by have := can.z_le; have := can.z_large; omega))
  exact near.nonneg

/-- **Step 1.** A secret of length `2 ^ (χ' a)`, with `χ' = 200 λ F ρ`, serves for narrow noise of rank `2 ^ (ν - a)`. -/
theorem narrow_pad {n a : ℕ} (middle : n + 2 * ν ≤ F * ν) (low : 4 * z ≤ a) (high : 200 * lam * F * ρ * a ≤ ν) :
    𝒟.Pad (V := Fin (2 ^ n) → Mat (2 ^ ν) (2 ^ ν)) (2 * ((2 ^ (200 * lam * F * ρ * a) : ℕ) * ε)) (2 ^ (200 * lam * F * ρ * a))
      (narrow Fin.val n (2 ^ (ν - a))) := by
  obtain ⟨hρ, hl, -, -, hF⟩ := can.valid
  have hz := can.z_large
  -- There are `k` sites of `h` bits.
  obtain ⟨h, h_le, h_gt⟩ : ∃ h, 24 * lam * h ≤ ν ∧ ν < 24 * lam * (h + 1) :=
    ⟨_, Nat.mul_div_le _ _, Nat.lt_mul_div_succ _ (by omega)⟩
  have ρa : a ≤ ρ * a := Nat.le_mul_of_pos_left a hρ
  have lh : h ≤ lam * h := Nat.le_mul_of_pos_left h hl
  have site : 4 * (ρ * a) ≤ h := Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left (a := 24 * lam)
    (lt_of_le_of_lt (by linarith [Nat.mul_le_mul_right (lam * ρ * a) hF]) h_gt))
  obtain ⟨k, k_ge, k_le⟩ : ∃ k, n ≤ h * k ∧ h * k ≤ n + h :=
    ⟨n / h + 1, (Nat.lt_mul_div_succ _ (by omega)).le, Nat.add_le_add_right (Nat.mul_div_le n h) h⟩
  have sites : k + 1 ≤ 25 * lam * F := Nat.le_of_mul_le_mul_right (c := h) (by
    have : ν ≤ 25 * lam * h := by linarith [Nat.mul_le_mul_left lam (show 24 ≤ h by omega)]
    linarith [Nat.mul_le_mul_left F this]) (by omega)
  have bond : ν + k * h + 1 ≤ F * ν := by linarith
  obtain ⟨rounds, deep, shallow⟩ : ∃ t, k * (ν + k * h) < 2 * a * t ∧ 2 * a * t ≤ k * (ν + k * h) + 2 * a :=
    ⟨_, Nat.lt_mul_div_succ _ (by omega), Nat.add_le_add_right (Nat.mul_div_le _ _) _⟩
  -- At most `2 ^ z` terms arise in all. They are the nodes of the paper's tree.
  have nodes : (2 * k + 3) ^ rounds ≤ 2 ^ z := by
    have branch : 2 * k + 3 ≤ 2 ^ Nat.clog 2 (100 * lam * F) := le_trans (by linarith) (Nat.le_pow_clog one_lt_two _)
    have depth : z * rounds ≤ 25 * lam * F * (F * ν) := by
      linarith [Nat.mul_le_mul sites bond, Nat.mul_le_mul_right rounds (show z ≤ 2 * a by omega), Nat.zero_le (k * h)]
    refine Exponents.pow_le branch ?_
    exact Nat.le_of_mul_le_mul_right (c := z)
      (by linarith [can.large, Nat.mul_le_mul_right (Nat.clog 2 (100 * lam * F)) depth]) (by omega)
  have perSite : (ν + k * h + 1) * (2 ^ (2 * ρ * (2 * a)) + 1) ≤ 2 ^ (6 * (ρ * a)) :=
    Exponents.mul_le (a := z) (by have := (Nat.le_self_pow two_ne_zero _).trans can.width_small; omega)
      (Nat.pow_lt_pow_right one_lt_two (Nat.lt_add_one _)) (by linarith)
  refine PlainMinRank.narrow_pad (q := 2) (N := 1) (g := 2 * a) (h := h) (k := k) (rounds := rounds) (K := 2 ^ (2 * ρ * (2 * a)))
    rfl (by omega) (by linarith) (Nat.two_pow_pos _) (by omega) (by linarith) ?_ ?_ fun e lo hi =>
    can.pads e (3 * h) (2 * a) ⟨a, two_mul a⟩ (by omega) (by linarith) (by linarith) (by linarith) (by omega)
  · exact Exponents.mul_le nodes (Exponents.pow_le perSite le_rfl)
      (by linarith [Nat.mul_le_mul_left (ρ * a) sites, Nat.zero_le (ρ * a * k)])
  · have : 2 * a ≤ ν := by linarith
    exact Exponents.mul_le nodes le_rfl (by omega)

open Exponents in
/-- **Step 2.** The inputs get the pad with `a = 4z`, and the gates the one with `a = 8cχz`. -/
theorem productPad {n χ : ℕ} (pos : 0 < χ) (small : 200 * (χ * (c * (χ * z))) ≤ ν)
    (pads : ∀ a, 4 * z ≤ a → χ * a ≤ ν → 𝒟.Pad (V := Fin (2 ^ n) → Mat (2 ^ ν) (2 ^ ν)) (2 * ((2 ^ (χ * a) : ℕ) * ε))
      (2 ^ (χ * a)) (narrow Fin.val n (2 ^ (ν - a)))) :
    ∃ K ≤ 2 ^ ν,
      𝒟.ProductPad (V := Fin (2 ^ n) → Mat (2 ^ ν) (2 ^ ν)) ((2 ^ ν : ℕ) * ε) K (narrow Fin.val n (2 ^ (ν - 2 * z))) := by
  obtain ⟨-, -, hc, hM, -⟩ := can.valid
  have hε := can.nonneg
  have hz := can.z_large
  have h₁ : z ≤ χ * z := Nat.le_mul_of_pos_left _ pos
  have h₂ : χ * z ≤ c * (χ * z) := Nat.le_mul_of_pos_left _ (by omega)
  have h₃ : c * (χ * z) ≤ χ * (c * (χ * z)) := Nat.le_mul_of_pos_left _ pos
  have input := pads (4 * z) le_rfl (by linarith)
  have gate := pads (8 * (c * (χ * z))) (by omega) (by linarith)
  rw [mul_left_comm χ] at input gate
  -- The labels have `2 ^ (4x)` bits, there are `2 ^ (5y)` gates, and the secret of each gate has `2 ^ (8u)` bits.
  generalize χ * (c * (χ * z)) = u at *
  generalize χ * z = x at *
  generalize hy : c * x = y at *
  have inputs : M ≤ 2 ^ z := by have := can.fewInputs; omega
  have wires : M ≤ 2 ^ (5 * y) := inputs.trans (le (by omega))
  have labels : 2 ^ 1 ≤ 2 ^ (4 * x) := le (by omega)
  obtain ⟨P, hides, near⟩ := can.hints (2 ^ (4 * x)) labels (le (by omega))
  have larger : ε ≤ (2 ^ (8 * u) : ℕ) * ε := loss_le hε Nat.one_le_two_pow (by simp)
  refine Hint.narrow_productPad (ε := 2 * ((2 ^ (8 * u) : ℕ) * ε)) (G := 2 ^ (5 * y)) ⟨P, hides, near.mono (by linarith)⟩ ?gates
    (input.mono (mul_le_mul_of_nonneg_left (loss_le hε (le (by omega)) rfl) zero_le_two) le_rfl subset_rfl) gate ?length ?rank
    ?loss
  case gates =>
    have four : 2 * 2 ≤ M * 2 ^ (4 * x) := Nat.mul_le_mul hM labels
    have lower : 4 * (M * 2 ^ (4 * x)) ≤ (M * 2 ^ (4 * x)) ^ c :=
      le_trans (by rw [sq]; exact Nat.mul_le_mul_right _ four) (Nat.pow_le_pow_right (by omega) hc)
    have upper : (M * 2 ^ (4 * x)) ^ c ≤ 2 ^ (5 * y) :=
      pow_le (mul_le (c := 5 * x) inputs le_rfl (by omega)) (le_of_eq (by rw [← hy]; ring))
    rw [mul_assoc]
    omega
  case length =>
    rw [← pow_add]
    have := le (Nat.le_add_right (5 * y) (8 * u))
    exact le_trans (by rw [pow_add 2 _ 2]; omega) (le (show 5 * y + 8 * u + 2 ≤ ν by omega))
  case rank =>
    have first : M * 2 ^ (ν - 4 * z) ≤ 2 ^ (ν - 3 * z) := mul_le inputs le_rfl (by omega)
    have second : 2 ^ (5 * y) * 2 ^ (ν - 8 * y) ≤ 2 ^ (ν - 3 * z) := mul_le le_rfl le_rfl (by omega)
    exact le_trans (by omega) (le (show ν - 3 * z + 1 ≤ ν - 2 * z by omega))
  case loss =>
    have hybrids : (2 * (M + 2 ^ (5 * y)) + 1) * 2 ≤ 2 ^ (5 * y + 4) := by rw [pow_add]; omega
    exact loss_le hε (mul_le (b := 8 * u) hybrids le_rfl (by omega)) (by simp only [Nat.cast_mul, Nat.cast_ofNat, mul_assoc])

end PlainMinRank.Tests.CanDecompose
