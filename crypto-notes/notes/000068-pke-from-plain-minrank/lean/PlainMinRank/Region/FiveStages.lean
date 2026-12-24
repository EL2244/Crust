import PlainMinRank.Region.Chains
import PlainMinRank.Region.Round

/-!
# Fewer public matrices than the line allows (Lemma 16.6)

The paper's `q` is `q ^ δ` here, and its `q ^ ε₁` is `q ^ η`. The result is the blow-up of a pad on `q ^ 2δ × q ^ (4δ + η)`
matrices with rank `q ^ (2δ - 2η)` and only `q ^ (4δ - 8η)` public matrices. On the line it would have more than `q ^ 4δ`.
-/

noncomputable section
namespace PlainMinRank

/-- The families of `q ^ K` square matrices with side at most `q ^ H`. -/
def squares (H K : ℕ) : Finset (ℕ × ℕ × ℕ) := (Finset.range (H + 1)).image fun h => (h, K, h)

theorem mem_squares {H K : ℕ} {t : ℕ × ℕ × ℕ} : t ∈ squares H K ↔ ∃ h ≤ H, (h, K, h) = t := by
  simp only [squares, Finset.mem_image, Finset.mem_range, Nat.lt_succ_iff]

/-- There is a pad of rank `q ^ w` on a grid of `q ^ H × q ^ H` blocks of size `q ^ p × q ^ m`. Its secret consists of `n`
families of `q ^ K` matrices. -/
def HasGrid (l : Filter Scale) (H K p m w n : ℕ) : Prop := ∀ᶠ s in l,
  s.tests.HasGridPad s.ε (Fin (s.q ^ H)) (Fin (s.q ^ p)) (Fin (s.q ^ m)) (s.q ^ w) n (shapesIn s.q (squares H K))

variable {l : Filter Scale} [Regime l] {y ε ζ : ℝ} {H K p m k w n r δ η : ℕ}

namespace HasGrid

/-- After the last stage, the entries of a block are few enough to be the secret. -/
theorem of_entries (few : p + m ≤ K) : HasGrid l H K p m w 1 := by
  filter_upwards [Regime.pos l, Regime.large (l := l) 8] with s pos hq
  have pad : s.tests.HasGridPad 0 (Fin (s.q ^ H)) (Fin (s.q ^ p)) (Fin (s.q ^ m)) (s.q ^ w) 1 (shapesIn s.q (squares H K)) :=
    .of_entries ⟨_, mem_squares.2 ⟨H, le_rfl, rfl⟩, Fintype.card_fin _, by power_bound hq, Fintype.card_fin _⟩
  exact pad.mono pos.le rfl le_rfl le_rfl le_rfl

/-- One stage uses a wide pad and a thin one. It makes both the rank and the width of the blocks `q ^ b` times larger. -/
theorem stage {B b w' W m' : ℕ} (later : HasGrid l H K (k + w) m w' n) (wide : HasLeftPad l (B + p + b) (B + m) K (B + w))
    (thin : HasMatrixPad l p p k r) (sizes : B ≤ H ∧ w + b ≤ p ∧ H + r + 3 ≤ W ∧ w' + b < W ∧ m' ≤ m + b) :
    HasGrid l H K p m' W (n + 1) := by
  obtain ⟨H₀, rfl⟩ := Nat.exists_eq_add_of_le' sizes.1
  refine Regime.absorb (2 * (H₀ + B) + 4) ?_
  filter_upwards [later, wide, thin, Regime.hasTiling l B, Regime.hasTiling l H₀, Regime.pos l, Regime.large (l := l) 8] with
    s later wide thin ⟨tiling⟩ ⟨tiling'⟩ pos hq
  have pad := Tests.HasGridPad.stage (K' := s.q ^ k) (w := Fin (s.q ^ w)) (b := Fin (s.q ^ b)) (p := Fin (s.q ^ p))
    (m := Fin (s.q ^ m)) (B := Fin (s.q ^ B)) (H₀ := Fin (s.q ^ H₀))
    (later.mono le_rfl (by simp [pow_add]) (by simp [pow_add]) le_rfl le_rfl)
    ((wide _ (by simp [pow_add])).mono le_rfl (by simp [pow_add]) (by simp [pow_add]) le_rfl)
    (thin.mono le_rfl le_rfl (by power_bound hq) le_rfl le_rfl) tiling tiling' ⟨_, mem_squares.2 ⟨H₀, by omega, rfl⟩, by simp⟩
  simp only [Fintype.card_fin] at pad
  exact pad.mono (loss_le pos (1 + s.q ^ H₀ * s.q ^ H₀ * (s.q ^ B * s.q ^ B + 1)) (by power_bound hq)) (by simp [pow_add]) le_rfl
    (by simp only [Fintype.card_prod, Fintype.card_fin, ← pow_add]; power_bound hq) (by power_bound hq)

end HasGrid

/-! ## The exponents -/

/-- At the stage that is `i` steps from the last, the number of rows exceeds the rank by a factor `q ^ (δ / excessDivisor i)`. -/
def excessDivisor : ℕ → ℕ
  | 0 => 32
  | i + 1 => 2 ^ 15 * excessDivisor i ^ 2

theorem excessDivisor_mono : Monotone excessDivisor := monotone_nat_of_le_succ fun i => by rw [excessDivisor]; nlinarith

theorem le_excessDivisor (i : ℕ) : 32 ≤ excessDivisor i := excessDivisor_mono i.zero_le

/-- The excess `a` of one stage is so much smaller than that of the next that a thin pad with `q ^ k` matrices achieves it. -/
theorem exists_excesses {i : ℕ} (η_ge : 1000 ≤ η) (η_small : 8 * η * excessDivisor (i + 1) ≤ δ) :
    ∃ a k, δ / excessDivisor (i + 1) = a ∧ δ / excessDivisor i = k + 8 * η ∧ 4000 * (3 * δ) * (a + 3) ≤ k ^ 2 ∧
      8 * η ≤ a ∧ 1000 * a ≤ δ ∧ 0 < k ∧ k ≤ δ := by
  have A_ge := le_excessDivisor i
  have le_a := (Nat.le_div_iff_mul_le (by have := le_excessDivisor (i + 1); omega)).2 η_small
  have a_le := Nat.div_mul_le_self δ (excessDivisor (i + 1))
  have a'_le := Nat.div_mul_le_self δ (excessDivisor i)
  have le_a' := Nat.lt_mul_div_succ δ (b := excessDivisor i) (by omega)
  clear η_small
  generalize δ / excessDivisor (i + 1) = a, δ / excessDivisor i = a' at *
  rw [excessDivisor] at a_le
  generalize excessDivisor i = A at *
  have a'_small : 32 * a' ≤ δ := by nlinarith only [a'_le, A_ge]
  have a_small : 1000 * a < a' + 1 :=
    Nat.lt_of_mul_lt_mul_left (a := A) (by nlinarith only [a_le, le_a', A_ge, Nat.zero_le (a * A)])
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 8 * η ≤ a')
  refine ⟨a, k, rfl, rfl, ?_, by omega⟩
  have square : 2 ^ 15 * (δ * a) ≤ (k + 8 * η + 1) ^ 2 := Nat.le_of_mul_le_mul_left (c := A ^ 2)
    (by linarith only [Nat.mul_le_mul_left δ a_le, Nat.pow_le_pow_left le_a'.le 2]) (by positivity)
  linarith only [square, Nat.mul_le_mul_left δ (by omega : a + 3 ≤ 2 * a), Nat.zero_le (δ * a),
    Nat.pow_le_pow_left (by omega : 10 * (k + 8 * η + 1) ≤ 11 * k) 2]

namespace HighPoint
variable (point : HighPoint l y ε ζ) (η_large : 200 * ζ ≤ η) (η_small : 8 * η * excessDivisor 5 ≤ δ) (near : 4 * (ε * δ) ≤ η)
  (hK : K + 8 * η = 4 * δ)
include point η_large η_small near hK

/-- One stage raises the exponent of the rank from `ρ'` to `ρ`. -/
theorem stage {c₁ c₂ c₃ : ℝ} (fits : Fits l ε ζ c₁ c₂ c₃) (hc₃ : 0 ≤ c₃) (i ρ' ρ : ℕ)
    (sizes : i < 5 ∧ ρ' < ρ ∧ δ ≤ ρ ∧ ρ ≤ 2 * δ) (columns : ρ' + 2 * δ + 4 * η ≤ c₁ * (2 * δ - 9 / 2 * η))
    (rows : δ / 1000 + 2 * (ρ - ρ') + c₂ * (2 * δ - 9 / 2 * η) ≤ 2 * δ) (grid : c₃ * (2 * (ζ * δ)) ≤ H + ρ' + 2 * δ)
    (later : HasGrid l H K (ρ' + δ / excessDivisor i) (ρ' + 2 * δ + 3 * η + (5 - i)) (H + ρ') (i + 1)) :
    HasGrid l H K (ρ + δ / excessDivisor (i + 1)) (ρ + 2 * δ + 3 * η + (5 - (i + 1))) (H + ρ) (i + 2) := by
  have five := point.five_le
  have η_ge : 1000 ≤ η := by exact_mod_cast (by linarith : (1000 : ℝ) ≤ η)
  obtain ⟨a, k, excess, next, gain, bounds⟩ :=
    exists_excesses (i := i) η_ge ((Nat.mul_le_mul_left _ (excessDivisor_mono sizes.1)).trans η_small)
  obtain ⟨m, hm⟩ : ∃ m, m = ρ' + 2 * δ + 3 * η + (5 - i) := ⟨_, rfl⟩
  rw [next, ← hm, add_left_comm] at later
  rw [excess]
  clear η_small excess next
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 3 ≤ ρ)
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_lt sizes.2.1
  obtain ⟨_, _, _, _, _⟩ : (ρ' + 2 * δ + 3 * η + 1 : ℝ) ≤ m ∧ m ≤ (ρ' + 2 * δ + 3 * η + 5 : ℝ) ∧ (8 * η : ℝ) ≤ a ∧
      (1000 * a : ℝ) ≤ δ ∧ (r + 3 : ℝ) = ρ' + b + 1 := by
    exact_mod_cast (by omega : ρ' + 2 * δ + 3 * η + 1 ≤ m ∧ m ≤ ρ' + 2 * δ + 3 * η + 5 ∧ 8 * η ≤ a ∧ 1000 * a ≤ δ ∧
      r + 3 = ρ' + b + 1)
  -- The thin pad has the excess of this stage, and its public matrices become the excess of the next.
  have thin := point.square_pad (k := k) (w := r) (g := a + 3) (by omega) (by omega)
    (le_trans (Nat.mul_le_mul_right _ (by omega)) gain)
    (by push_cast; linarith [mul_le_mul_of_nonneg_left (Nat.cast_le.2 (by omega : k ≤ δ)) point.nonneg]) (by push_cast; linarith)
  -- The wide pad is a chain of instances. It is `q ^ B` times wider than a block, and has to fit into the grid.
  obtain ⟨n, le_n, n_le, wide⟩ := fits (2 * δ - 9 / 2 * η) (by linarith)
  obtain ⟨B, rfl⟩ := Nat.exists_eq_add_of_le' (show m ≤ n by exact_mod_cast (by linarith : (m : ℝ) ≤ n))
  push_cast at n_le rows
  have B_le : B ≤ H := by exact_mod_cast (by linarith [show 0 ≤ c₃ * (ζ * η) by positivity] : (B : ℝ) ≤ H)
  exact later.stage (b := b) (r := r) (wide _ _ _ (by push_cast; linarith)
    (by linarith [show (K + 8 * η : ℝ) = 4 * δ by exact_mod_cast hK, mul_nonneg point.nonneg η.cast_nonneg])
    (by push_cast; linarith)) thin.mono (by omega)

/-- **Lemma 16.6.** Three stages with chains of three instances, and two with chains of four. -/
theorem five_stages (hH : 99 / 100 * (ζ * δ) ≤ H + 4 * δ + η) : HasGrid l H K (2 * δ) (4 * δ + η) (H + (2 * δ - 2 * η)) 6 := by
  have five := point.five_le
  have ζδ := mul_le_mul_of_nonneg_right five δ.cast_nonneg
  have η_ge : 1000 ≤ η := by exact_mod_cast (by linarith : (1000 : ℝ) ≤ η)
  have small : 8 * η * 33554432 ≤ δ := (Nat.mul_le_mul_left _ (excessDivisor_mono (by omega : 1 ≤ 5))).trans η_small
  have three := point.stage (H := H) η_large η_small near hK point.fits_three (by norm_num)
  have four := point.stage (H := H) η_large η_small near hK point.fits_four (by norm_num)
  have rows := (Nat.le_div_iff_mul_le (lt_of_lt_of_le (by decide) (le_excessDivisor 5))).2 η_small
  clear η_small
  -- The exponents of the ranks are those of the paper's table, in hundredths of δ.
  obtain ⟨t, ht⟩ : ∃ t, t = δ / 100 := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = 2 * δ - 2 * η := ⟨_, rfl⟩
  obtain ⟨_, _, _, _⟩ : (100 * t : ℝ) ≤ δ ∧ δ ≤ (100 * t + 100 : ℝ) ∧ (1000000 * η : ℝ) ≤ δ ∧ (ρ + 2 * η : ℝ) = 2 * δ := by
    exact_mod_cast (by omega : 100 * t ≤ δ ∧ δ ≤ 100 * t + 100 ∧ 1000000 * η ≤ δ ∧ ρ + 2 * η = 2 * δ)
  have all : HasGrid l H K (ρ + δ / excessDivisor 5) (ρ + 2 * δ + 3 * η) (H + ρ) 6 := by
    refine three 4 (175 * t) ρ (by omega) ?_ ?_ ?_ <| three 3 (150 * t) _ (by omega) ?_ ?_ ?_ <|
      three 2 (125 * t) _ (by omega) ?_ ?_ ?_ <| four 1 (109 * t) _ (by omega) ?_ ?_ ?_ <|
      four 0 (93 * t) _ (by omega) ?_ ?_ ?_ <| .of_entries (by rw [excessDivisor]; omega)
    all_goals push_cast; linarith
  filter_upwards [all, Regime.large (l := l) 8] with s h hq
  exact h.mono le_rfl rfl (by power_bound hq) (by power_bound hq) (by power_bound hq)

end HighPoint

end PlainMinRank
