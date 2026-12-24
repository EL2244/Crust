import ShannonKEM.DecryptionFailures.Steps.BlockBounds
/-! This file defines, as computations on natural numbers, the sums `overN`, `pairs` and `quick`
used to bound the probability that the correct polynomial is not covered by a test pattern. It also
defines `cert2`, which checks size and monotonicity conditions on the numerical data and checks that
a given number `z` is at most a rational bound `d` scaled by a power of two. -/
noncomputable section
namespace ShannonKEM.ReedSolomon
open NoiseLaw NoiseLaw.Packed ShannonKEM.Tables.Metrics
/-- The numerator of T(l + 1). -/
def Nums.tn (N : Nums) (l : ℕ) : ℕ := N.T.getD l 0
/-- The numerator of V_k. -/
def Nums.vn (N : Nums) (k : ℕ) : ℕ := (N.cuts.getD k (0, 0, 2 ^ N.s)).2.2
/-- The numerator of y_k. -/
def Nums.yn (N : Nums) (j k : ℕ) : ℕ := k.casesOn (2 ^ N.s) fun k => cond (k.blt N.cuts.length) (2 ^ N.s - (2 ^ N.s - j * (N.cuts.getD k (0, 0, 0)).2.1)) 0
/-- The sum `win N l k lo hi` runs over the sequences of `k` lengths, each between 1 and `l`, whose
total lies in `[lo, hi)`. Each length `i + 1` contributes a factor `N.tn i - N.tn (i + 1)`. -/
def win (N : Nums) (l k : ℕ) : ℕ → ℕ → ℕ := k.rec (fun lo hi => cond (lo.beq 0 && Nat.blt 0 hi) 1 0) fun _ go lo hi => force lo fun lo => force hi fun hi =>
  cond (hi.beq 0) 0 (ns (fun i => (N.tn i - N.tn (i + 1)) * go (lo - (i + 1)) (hi - (i + 1))) l)
/-- If `a` lengths exceed `l`, the others must add up to this much for the cutoff `l + 1` to be over
the budget `c`. -/
def lo (e eta most c l a : ℕ) : ℕ := cond (l.beq most) 0 (c + 1 - (a - e + eta) * (l + 1))
/-- They must add up to less than this for the cutoff `l` to be within the budget. It is 0 if all
long ones can be erased. -/
def hi (e eta c l a : ℕ) : ℕ := cond (e.blt a) (c + 1 - (a - e + eta) * l) 0
/-- The numerator of the bound on G_j(c): a sum over the least cutoff that is over the budget, and
over the number of long lengths. -/
def overN (N : Nums) (e eta most c j : ℕ) : ℕ := ns (fun l => ns (fun a => win N l (j - a) (lo e eta most c l a) (hi e eta c l a) * (chF j a * N.tn l ^ a)) (j + 1)) (most + 1)
/-- A packed table with a one at each point of the rectangle from (0, 0) to (i, n). An entry has `b`
bits, and a row has `D` entries. -/
def box (b n D i : ℕ) : V := i.rec (Packed.one ⟨b, 1, n, 0, 0⟩) fun _ z => (Packed.one ⟨b, 1, n, 0, 0⟩).add (z.shl (b * D))
/-- The joint distribution of the numbers of blocks of the two kinds among `n`, as the power of a
packed trinomial. -/
def tri (b D S α β n : ℕ) : ℕ := (S - α + (α - β) <<< (b * D) + β <<< (b * (D + 1))) ^ n
/-- The weight of the threshold `k'` beside `k`. All thresholds from `k` on act like `k`, so their
weights are collected there. -/
def Nums.om (N : Nums) (j k k' : ℕ) : ℕ := cond (k'.blt k) (N.yn j k' - N.yn j (k' + 1)) (N.yn j k)
/-- The weighted sum of these distributions over all pairs of thresholds. -/
def pairs (N : Nums) (b D j n : ℕ) : ℕ := ns (fun k => force (N.yn j k - N.yn j (k + 1)) fun δ => cond (δ.beq 0) 0
  (δ * force (N.vn k) fun α => ns (fun k' => N.om j k k' * tri b D (2 ^ N.s) α (N.vn k') n) (k + 1))) (N.cuts.length + 1)
/-- With this function, `quick` computes the same number as `pairs` by the binomial theorem, making
one pass over `N.cuts` for each term. -/
def sweep (S j q r Y : ℕ) (l : List (ℕ × ℕ × ℕ)) : ℕ → ℕ → ℕ → ℕ := l.rec (fun y m z => z + y * (m + y * S ^ q) * (S - S + S * Y) ^ r) fun c _ go y m z =>
  force (S - (S - j * c.2.1)) fun y' => force (c.2.2 ^ q) fun a => force (m + (y - y') * a) fun m' => force (z + (y - y') * (m + y * a) * (S - c.2.2 + c.2.2 * Y) ^ r) fun z' => go y' m' z'
/-- A faster way to compute `pairs`. -/
def quick (N : Nums) (b D j n : ℕ) : ℕ := force (1 <<< (b * D)) fun Y => force (2 ^ N.s) fun S => ns (fun q => force (n - q) fun r => chF n q * (Y * (1 <<< b - 1)) ^ q * ReedSolomon.sweep S j q r Y N.cuts S 0 0) (n + 1)
/-- The numbers `N` have the right sizes and are monotone, and the scaled sum `z` stands for at most
`d`. -/
def cert2 (L : Level) (e : ℕ) (N : Nums) (z : ℕ) (d : ℚ) : Bool :=
  decide (L.k ≤ 64 ∧ N.cuts.length < 256 ∧ N.T.length = L.most + 1 ∧ (∀ l, l < L.most → N.tn (l + 1) ≤ N.tn l) ∧ ∀ k, k < N.cuts.length → N.vn k ≤ N.vn (k + 1) ∧
    (k + 1 < N.cuts.length → N.cut k ≤ N.cut (k + 1) ∧ (N.cuts.getD (k + 1) (0, 0, 0)).2.1 ≤ (N.cuts.getD k (0, 0, 0)).2.1)) &&
  decide ((z : ℚ) ≤ d * (2 ^ (N.s * (L.k + e + 2)) : ℕ))
end ShannonKEM.ReedSolomon
