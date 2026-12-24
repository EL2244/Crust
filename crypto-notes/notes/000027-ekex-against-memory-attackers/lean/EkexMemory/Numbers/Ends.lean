import EKEX.Ends
import EkexMemory.Definitions.Parameters

/-! # The plans for the two ends of a run

Each end has two plans: one for an observer who does very well on a few codes, and one for an observer who does slightly well on many.
They were chosen by scripts/ends.py. -/

namespace EkexMemory.Numbers
open EKEX Ends

def blankPlans : List Plan := [
  { outer := ![0, 0, 0, 17], marked := ![0, 8, 0, 0], d := 0, t := 5, P := 416, L := 209, high := 567, r := 199, faint := 99,
    s := 18, w := 2749, usual := 1, ζ := 0.751, spread := 0.18, gap := 67.7, θ := 0.5, root := 0.0007507, price := 1.42e-91 },
  { outer := ![0, 0, 0, 17], marked := ![0, 8, 0, 0], d := 0, t := 5, P := 416, L := 193, high := 549, r := 208, faint := 13,
    s := 18, w := 2749, usual := 1, ζ := 0.751, spread := 0.18, gap := 49.7, θ := 0.9, root := 0.01856, price := 7.013e-92 }]

def noisePlans : List Plan := [
  { outer := ![0, 0, 0, 14], marked := ![12, 0, 0, 0], d := 0, t := 8, P := 428, L := 68, high := 140, r := 25, faint := 12,
    s := 17, w := 1538, usual := 0, ζ := 0.473, spread := 0.129, gap := 29.0, θ := 0.3, root := 2.317e-6, price := 2.103e-96 },
  { outer := ![0, 0, 0, 16], marked := ![12, 0, 0, 0], d := 0, t := 5, P := 431, L := 53, high := 104, r := 15, faint := 1,
    s := 17, w := 1536, usual := 0, ζ := 0.472, spread := 0.128, gap := 21.4, θ := 0.8, root := 0.008277, price := 1.159e-97 }]

theorem blankPlans_valid : ∀ A ∈ blankPlans, A.Valid (blank 53 8 9043 1615) 1 ∧ A.root ≤ 1 ∧
    (A.N (blank 53 8 9043 1615), A.h (blank 53 8 9043 1615), A.P) ∈ EkexMemory.triples ∧ 400 ≤ A.P := by decide +kernel

theorem noisePlans_valid : ∀ A ∈ noisePlans, A.Valid (noisy 53 12 5693 1365 2010 32) (1 / (53 : ℕ) ^ 2) ∧ A.root ≤ 1 ∧
    (A.N (noisy 53 12 5693 1365 2010 32), A.h (noisy 53 12 5693 1365 2010 32), A.P) ∈ EkexMemory.triples ∧ 400 ≤ A.P := by decide +kernel

end EkexMemory.Numbers
