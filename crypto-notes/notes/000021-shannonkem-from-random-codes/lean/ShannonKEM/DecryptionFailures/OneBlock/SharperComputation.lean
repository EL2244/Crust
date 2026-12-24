import ShannonKEM.DecryptionFailures.OneBlock.Computation
import ShannonKEM.DecryptionFailures.OneBlock.Moments.LinkedPairsComputation
/-! This file defines `cert1E`, a Boolean check of numerical bounds on sums over the entries
(`Line`) of the table for one inner block. It treats the rank thresholds `2 ^ c` for several cutoffs
on `c` at once, and it can use a further bound on the tail of the rank, such as the one that `tail`
computes. -/
noncomputable section
namespace ShannonKEM.Slots.InnerBlock
open NoiseLaw NoiseLaw.Packed ShannonKEM.Tables.Metrics ReedSolomon
/-- The mixture of `a` and `b`, with the weight `θ / 2 ^ 32` on `b`, rounded up. -/
def mx (θ a b : ℕ) : ℕ := ((2 ^ 32 - θ) * a + θ * b) / 2 ^ 32 + 1
/-- Stein's test function, `n` steps on from its value `y` at `x`. Once it grows at the greatest
rate, the remaining steps are taken together. -/
def climb (Q γ m n : ℕ) : ℕ → ℕ → ℕ := n.rec (fun _ y => y) fun n go x y => force (((γ.add (x.mul y)).mul Q).div m) fun z =>
  cond ((y.add Q).ble z && m.ble (x.mul Q)) (y + (n + 1) * Q) (force (Checks.mn (y.add Q) z) fun y => force (x.add 1) fun x => go x y)
/-- This computes the bound for the event that the rank is at least `ρ`, when the tie-breaking value
lies in part `j` of the 16 parts of its range. -/
def slice (Q h S ρ γ f : ℕ) (s t : Tri) (j : ℕ) : ℕ := force (Checks.mn (2 ^ 32) ((j + 1) * 2 ^ (h - 4) * (2 ^ 32 / (2 ^ h - 1) + 1))) fun θ => force (mx θ s.n t.n * Q / 2 ^ S + 1) fun m =>
  cond (m.blt (ρ * Q)) (Checks.mn f (Q * (γ * f + (climb Q γ m 1 0 0 * mx θ s.a t.a + Q * mx θ s.q t.q)) / (γ * Q + (ρ * Q - m) * climb Q γ m ρ 0 0) + 1)) f
/-- The digits of `Γ` are guesses that may be chosen freely. If the relevant digit is 0, the
probability mass `x.f` is returned unchanged. -/
def tail (h : ℕ) (v : Win) (t0 t1 Γ : ℕ) (e : ℕ → Tri × Tri) (c d : ℕ) (x : Line) : ℕ := force (dig 6 Γ (8 * (t1 - d) + c)) fun g =>
  cond (Nat.blt 0 g && Nat.ble 4 h && t0.ble d && d.blt t1 && v.d0.blt d && d.blt v.d1) (force ((2 + g % 2) * 2 ^ (g / 2)) fun γ => force (2 ^ c) fun ρ => ns (slice 16777216 h v.S ρ γ x.f (e d).1 (e d).2) 16 / 16 + 1) x.f
/-- The table `place`, capped by the further bound `τ` on the tail of the rank. -/
def placeE (k : Packed) (v : Win) (s r ρ : ℕ) (τ : ℕ → Line → ℕ) (d : ℕ) (x : Line) : V := force (τ d x) fun t =>
  cond (t.blt x.f) (pick k (s + 2) (place k v s r ρ d x) (k.one.mul (2 * (r + 1) * ρ * t))) (place k v s r ρ d x)
/-- The check for one block: summed over all noise weights, the tables stay below the numbers T(l),
w_k T(l) and V_k of each cutoff in `ms`. -/
def cert1E (L : Level) (N : ℕ → Nums) (ms : List ℕ) (v : Win) (τ : ℕ → ℕ → Line → ℕ) (X : List Line) : Bool := (fun k : Packed =>
  decide (0 < L.h ∧ 0 < v.B ∧ L.lo ≤ v.d0 ∧ L.theta ≤ v.d1 ∧ v.d1 ≤ L.clip ∧ v.d0 ≤ v.d1) && (Checks.all ms fun m => m.ble L.most && Checks.all (N m).cuts fun p => p.1.ble L.theta) &&
  Checks.upto (fun c => force (2 ^ c - 1) fun r => force (r + (1 - c)) fun ρ => acc (placeE k v L.theta r ρ (τ c)) (fun z => z.c.blt (2 ^ v.B) && Checks.all ms fun m => m.blt c ||
    force ((N m).T.getD c 0 * (2 * (r + 1) * ρ * 2 ^ v.S)) fun T => (dig v.B z.x (L.theta + 1) * 2 ^ (N m).s).ble T &&
      Checks.all (N m).cuts fun p => (dig v.B z.x (L.theta - p.1) * (2 ^ (N m).s * 2 ^ (N m).s)).ble (p.2.1 * T)) X v.d0 ⟨0, 0⟩) (L.most + 1) &&
  acc (side k 0 L.theta 1 1) (fun z => z.c.blt (2 ^ v.B) && Checks.all ms fun m => Checks.all (N m).cuts fun p => (dig v.B z.x p.1 * 2 ^ (N m).s).ble (p.2.2 * 2 ^ v.S)) X v.d0 ⟨0, 0⟩) ⟨v.B, 1, L.theta + 1, 0, 0⟩
end ShannonKEM.Slots.InnerBlock
