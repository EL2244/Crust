import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log
/-! The numerical step as a computation on natural numbers. Chances are in units of 2^-320, and logarithms in units of
10^-20. t = 2^e Q. -/
namespace Vrf.Hash.Walk.Check
def one : ℕ := 2 ^ 320
def unit : ℕ := 10 ^ 20
def lnLow : ℕ := 6931471803 * 10 ^ 10
def lnHigh : ℕ := 6931471808 * 10 ^ 10
/-- Makes the kernel evaluate a number, or a list, before it is used many times. -/
def force {β : Type} (x : ℕ) (k : ℕ → β) : β := match x with | 0 => k 0 | n + 1 => k (n + 1)
def forceL {β : Type} : List ℕ → (List ℕ → β) → β
  | [], k => k []
  | x :: l, k => force x fun y => forceL l fun l' => k (y :: l')
def forceM {β : Type} : List (List ℕ) → (List (List ℕ) → β) → β
  | [], k => k []
  | x :: l, k => forceL x fun y => forceM l fun l' => k (y :: l')
/-- Chernoff's bound at the mean a / b, times exp(extra). -/
def chernoff (a b z extra : ℕ) : ℕ :=
  if z * b ≤ a then one else force (Nat.log2 (z * b / a)) fun j =>
    2 ^ (320 - (z * (j * lnLow + 2 * (z * b - a * 2 ^ j) * unit / (z * b + a * 2 ^ j)) + a * unit / b - (z * unit + extra)) / lnHigh)
/-- A bound on ln C(t, Q). -/
def choices (Q e : ℕ) : ℕ := Q * (unit + e * lnHigh)
/-- A bound on Pr[G(m) ≥ z]. -/
def entry (Q e m z : ℕ) : ℕ :=
  if m < z then 0 else force (m * (2 * Q + m - 1)) fun a => force (2 * (2 ^ e * Q)) fun b =>
    min (min (chernoff a b z 0) (chernoff m (2 ^ e) z (choices Q e)))
      (if z ≤ 32 then a ^ z * one / (b ^ z * z.factorial) + 1 else one)
def grid : ℕ → ℕ → List ℕ
  | 0, x => [x]
  | n + 1, x => x :: grid n (x + max 1 (x / 5))
def dot : List ℕ → List ℕ → ℕ
  | a :: l, b :: l' => a * b + dot l l'
  | _, _ => 0
def rises : List ℕ → List ℕ
  | a :: b :: l => (b - a) :: rises (b :: l)
  | _ => []
/-- A number c with V ≤ c m on the cells of the grid. -/
def slope : List ℕ → List ℕ → ℕ
  | g :: G, _ :: v :: V => max (v / (g + 1) + 1) (slope G (v :: V))
  | _, _ => 0
def next (M : List (List ℕ)) (V : List ℕ) : List ℕ :=
  forceL (rises V) fun D => M.map fun r => min one (V.headD one + dot r D / one + 1)
/-- Above the grid, the mean of G(m) is at most ((1 + 1/d) / 2^e + 2^-20) m. -/
def above (e d c : ℕ) : ℕ := c * ((d + 1) * 2 ^ 20 + d * 2 ^ e) / (d * 2 ^ e * 2 ^ 20) + 1
def loop (e d : ℕ) (G : List ℕ) (M : List (List ℕ)) : ℕ → List ℕ → ℕ → ℕ
  | 0, _, c => c
  | k + 1, V, c => forceL (next M V) fun V' => force (max (above e d c) (slope G V')) (loop e d G M k V')
def bound (Q e d n k : ℕ) : ℕ := forceL (grid n 0) fun G =>
  forceM (G.map fun m => G.map fun g => entry Q e m (g + 1)) fun M => loop e d G M k (G.map fun g => if g = 0 then 0 else one) one
/-- The grid reaches far enough for `above`. -/
def far (Q e d n : ℕ) : Prop := (choices Q e + 14 * unit) * (2 ^ e * (d * (2 * d + 1))) ≤ (grid n 0).getLastD 0 * unit
end Vrf.Hash.Walk.Check
