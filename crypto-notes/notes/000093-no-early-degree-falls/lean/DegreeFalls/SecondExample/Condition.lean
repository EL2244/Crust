import DegreeFalls.Definitions

/-!
# The sufficient condition (Section 10.2)
-/

namespace DegreeFalls

/-- The recursion (10.1): `Fits d q marks j c i u L` says that `L ≤ μⱼ(c, i, u)`, where `marks i` is `nᵢ`. Roughly, `L`
generic forms in `c` variables `x` and `u` variables `y` are regular up to the bidegree `(1, i)`, together with `j - 1`
other blocks of forms. -/
inductive Fits (d q : ℕ) (marks : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Prop
  | no_block {c i u L : ℕ} : Fits d q marks 0 c i u L
  | no_degree {j c u L : ℕ} : Fits d q marks j c 0 u L
  | new_block {j c i u : ℕ} : Fits d q marks j d i u (q + Nat.log 2 j) → Fits d q marks (j + 1) c i u 0
  | new_variable {j c i u L : ℕ} (h : ℕ) : marks (i + 1) ≤ u → h ≤ c →
    Fits d q marks j c (i + 1) u (L - h) → Fits d q marks j (c - h) i u L → Fits d q marks j c (i + 1) (u + 1) L

/-- The condition (10.2), under which a generic Frobenius sequence of `M'` forms in `m + n` variables, of which
`m' + n'` are unmarked, has the property `Reg(k, a; l, b)`. -/
def Sufficient (M' m m' n n' k a l b : ℕ) : Prop :=
  ∃ d p q, M' ≤ p * q ∧ (p + a - 1) * d ≤ m ∧ (p + k - 1) * d ≤ m' ∧
    Fits d q (fun i => if b < i + l then n - n' else 0) a d b n (q + Nat.log 2 a)

/-- The factor `R` of Proposition 10.3, a bound for the total size of the minors that guarantee `Reg(k, a; l, b)`. -/
def minorsSize (m n k a l b : ℕ) : ℕ := 3 * (k + 1) * (l + 1) * monomialsUpTo m a * (n + 1) ^ b

end DegreeFalls
