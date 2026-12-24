import ShannonKEM.DecryptionFailures.NotCovered.Sums
/-! This file defines a computation for the bound on the probability that no test pattern covers the
correct polynomial, with the lengths of the ranks cut off separately in each term. The function
`termE` computes the terms, `partE` checks an upper bound on a sum of consecutive terms, and
`cert2E` checks that every cutoff passes `cert2` and uses the same scale `s`. -/
noncomputable section
namespace ShannonKEM.ReedSolomon
open NoiseLaw NoiseLaw.Packed ShannonKEM.Tables.Metrics
/-- This is the greatest length of a rank that is distinguished in the term with `a + 1` nonzero
ranks and `x` blocks kept at their best symbol. -/
def Level.pick (L : Level) (up : List ℕ) (a x : ℕ) : ℕ := min L.most (up.getD ((L.budget (a + 1) x - a) / (L.eta + 1)) L.most)
/-- The term for `a + 1` and `x` occurs in the sum, because the budget starts or drops at `x`, and
its cutoff is `m`. -/
def Level.on (L : Level) (up : List ℕ) (m a x : ℕ) : Bool := (x.beq 0 || (L.budget (a + 1) x).blt (L.budget (a + 1) (x - 1))) && (L.pick up a x).beq m
/-- The terms with `a + 1 + e` blocks of nonzero rank, scaled to a natural number. Terms with the
same cutoff `m` share one packed table. -/
def termE (L : Level) (e : ℕ) (N : ℕ → Nums) (up : List ℕ) (a : ℕ) : ℕ := force (L.k - (a + 1)) fun n => force (a + 1 + e) fun j => force (n + 1 + (L.C.getD a []).countP (Nat.blt 0) / 2) fun D =>
  chF (L.k + e) j * ns (fun m => force ((N m).s * (n + 2) + 24) fun b => force (cond ((List.range (2 * n)).any fun x => L.on up m a (x + 1)) (quick (N m) b D j n * (box b n D n).x) 0) fun X =>
    ns (fun x => cond (L.on up m a x) (cond (x.beq 0) ((2 ^ (N m).s) ^ (n + 2)) (ns (fun x2 => dig b X ((x - x2 + n) * D + (x2 + n))) (x / 2 + 1)) * overN (N m) e L.eta m (L.budget (a + 1) x) j) 0) (2 * n + 1)) (L.most + 1)
/-- This checks that the values of `termE` at the indices `a`, ..., `a + n - 1` sum to at most
`z`. -/
def partE (L : Level) (e : ℕ) (N : ℕ → Nums) (up : List ℕ) (a n z : ℕ) : Bool := (ns (fun i => force (a + i) (termE L e N up)) n).ble z
/-- The numbers for every cutoff are monotone and have the same scale, and the scaled sum `z` stands
for at most `d`. -/
def cert2E (L : Level) (e : ℕ) (N : ℕ → Nums) (up : List ℕ) (z : ℕ) (d : ℚ) : Bool := (L.most :: up).all fun m => cert2 {L with most := m} e (N m) z d && (N m).s.beq (N L.most).s
end ShannonKEM.ReedSolomon
