import PowerBound
/-! The errors of the wallet and recursive proofs, checked to a hundredth of a bit. An error `x` in a round
with `g` bits of grinding has `N/100` bits if `x^100 · 2^N ≤ 2^(100 g)`, which can be checked in integers. -/
open PolyMultLevels
namespace TowerLevels
/-- `a / b ≤ 2^(g - N/100)`, in integers. -/
def bits (a b g N : ℕ) : Prop := a ^ 100 * 2 ^ N ≤ b ^ 100 * 2 ^ (100 * g) ∧ 0 < b
instance (a b g N : ℕ) : Decidable (bits a b g N) := by unfold bits; infer_instance

/-- `n, k, w, r, A, t, k₂, H, lg |F|`; ground bits at `ζ` and points; bits × 100 of seeds, `ζ`, points. -/
def digitRows : List (List ℕ) :=
  [[51200, 1296, 644, 176, 1878, 25, 1423, 81, 128, 13, 13, 13397, 13300, 13216],
   [51200, 1392, 596, 186, 1985, 25, 1519, 87, 128, 13, 15, 13246, 13291, 13222],
   [53248, 1584, 644, 208, 2225, 26, 1711, 99, 128, 17, 17, 13754, 13674, 13604],
   [55296, 1712, 596, 218, 2441, 27, 1839, 107, 128, 17, 15, 13740, 13666, 13616],
   [131072, 496, 96, 101, 862, 16, 543, 31, 192, 0, 16, 14371, 18496, 13200],
   [229376, 496, 48, 112, 895, 14, 543, 31, 192, 0, 20, 16753, 18485, 13204],
   [16384, 960, 48, 97, 1252, 32, 1055, 30, 192, 0, 14, 18134, 18502, 13275],
   [43008, 640, 96, 98, 935, 21, 735, 20, 192, 0, 16, 16896, 18512, 13202]]

def Row (C : ℕ → ℕ → ℕ) : List ℕ → Prop
  | [n, k, w, r, A, t, k₂, H, q, gz, gp, bs, bz, bp] =>
    bits (w ^ (r + 1) * C n (k + 2 * r + 1)) (2 ^ (64 * (r + 1)) * C (A - (r + 1)) (k + r)) 0 bs ∧
    bits (H + r - 1) (2 ^ q) gz bz ∧
    bits ((max A (k₂ + r) - 1) ^ t * 2 ^ q + t * n ^ t) (n ^ t * 2 ^ q) gp bp
  | _ => False
instance (C : ℕ → ℕ → ℕ) (x : List ℕ) : Decidable (Row C x) := by unfold Row; split <;> infer_instance

theorem row_digits : ∀ x ∈ digitRows, Row Nat.choose x :=
  funext₂ ch_eq ▸ (by decide +kernel : ∀ x ∈ digitRows, Row ch x)

/-- One more hundredth of a bit in the round of seeds fails. -/
def Tight (C : ℕ → ℕ → ℕ) : List ℕ → Prop
  | [n, k, w, r, A, _, _, _, _, _, _, bs, _, _] =>
    ¬ bits (w ^ (r + 1) * C n (k + 2 * r + 1)) (2 ^ (64 * (r + 1)) * C (A - (r + 1)) (k + r)) 0 (bs + 1)
  | _ => False
instance (C : ℕ → ℕ → ℕ) (x : List ℕ) : Decidable (Tight C x) := by unfold Tight; split <;> infer_instance

theorem row_digits_tight : ∀ x ∈ digitRows, Tight Nat.choose x :=
  funext₂ ch_eq ▸ (by decide +kernel : ∀ x ∈ digitRows, Tight ch x)
end TowerLevels
