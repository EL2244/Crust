import Mathlib
/-! # The error terms of the count of openings for AES trees -/
noncomputable section
namespace Vrf.Vole.Aes
open Nat

/-- X blocks and Y commitments. A cipher takes n prescribed values with chance at most p^n, and the commitment with at most q^n. -/
structure Rates where (X Y p q : ℝ)
namespace Rates
variable (r : Rates) (M x l D : ℕ)
/-- Fact 1: more than M arguments share a commitment. -/
def crowd : ℝ := r.Y * (r.X * r.q) ^ (M + 1) / (M + 1)!
/-- The mean number of ordered pairs of twins at a twig. -/
def twins : ℝ := (r.X * r.p * M) ^ 2
/-- A tree with 2^D leaves has a list of commitments with more than 6M·2^D openings: Fact 1, four twins at a twig, three at
height 2, or two at height 3. -/
def wide : ℝ := r.crowd M + 2 ^ D * r.twins M * r.p ^ 2 * (M ^ 4 + 54 * (r.X * r.p) + 24 * (r.X * r.p) ^ 2)
/-- The tree is not ordinary, for blocks of 2^l leaves: Fact 1, three twins at a twig or two at height 2, or one of the three
properties fails. -/
def odd : ℝ := r.crowd M + 2 ^ D * r.twins M * r.p * (M ^ 2 + 6 * (r.X * r.p)) +
  2 ^ D * 2 ^ l * (3 * (r.X * r.p) ^ 2 * r.p * (r.twins M ^ 2 + 2 * r.twins M)) +
  2 * 2 ^ D * 4 ^ l * (3 * (r.X * r.p) ^ 2 * r.p + 6 * (r.X * r.p) ^ 2 * (r.Y * r.q ^ 2) + r.X * r.Y * r.q ^ 3) +
  2 ^ D * r.X * ((r.X * 2 ^ l * (r.Y * r.q ^ 2)) ^ x / x !)
end Rates
/-- The rates of uniform permutations of 128-bit blocks at up to 1,024 points, for Y commitments. -/
def aes (Y : ℝ) : Rates := ⟨2 ^ 128, Y, 1 / (2 ^ 128 - 1024), (2 ^ 128 / (2 ^ 128 - 1024)) ^ 2 / Y⟩
/-- Lemma B's bound, (N/L)(L + 2x + 2M). -/
def usual (M x l D : ℕ) : ℕ := 2 ^ (D - l) * (2 ^ l + 2 * x + 2 * M)
end Vrf.Vole.Aes
