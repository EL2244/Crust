import EKEX.DirectProduct.Table

/-! # The two tables for eKEX

Eve has λ · 2¹⁴³ gates. One table is for λ ≥ 2⁻⁸, and one for the smaller λ, down to 2⁻¹⁰⁰. -/

namespace EKEX.Table

def near (c : ℕ) : ℚ := if c ≤ 0 then 129 / 10000 else if c ≤ 2 then 195 / 10000 else if c ≤ 8 then 575 / 10000 else 71 / 100

def rates (τ k : ℚ) (range finest : ℕ) : Rates := ⟨182, 114, 190, near, τ, k, 2 ^ 133, range, 280, finest⟩

/-- The table bounds the chance of a right guess by 0.9 λ / 2³² with 250 hidden runs, and by 0.413 λ / 2³² with 280. -/
def Suffices (X : Rates) (gaps : List ℕ) : Prop :=
  gaps.length ≤ 41 ∧ X.finest + gaps.sum < 250 ∧
    (X.potentials gaps 0).getD 250 0 * 1000 ≤ 891 * (250 - (X.finest + gaps.sum)) * 2 ^ 28 ∧
    (X.potentials gaps 0).getD 280 0 * 100000 ≤ 40887 * (280 - (X.finest + gaps.sum)) * 2 ^ 28

instance (X gaps) : Decidable (Suffices X gaps) := inferInstanceAs (Decidable (_ ∧ _))

theorem large_suffices :
    Suffices (rates (367 / 100000) (1391 / 1000 / 2 ^ 20) (2 ^ 8) 133) ([26, 16, 11, 7, 3, 2, 2, 1, 2, 1] ++ List.replicate 14 2) := by
  decide +kernel

theorem small_suffices :
    Suffices (rates (151 / 100000) (325 / 1000 / 2 ^ 20) (2 ^ 100) 108) ([27, 15, 9, 4, 2, 1, 1, 1, 1] ++ List.replicate 29 2) := by
  decide +kernel

end EKEX.Table
