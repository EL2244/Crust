import Reproof.Law
/-! Rounds of the leaf: folds of digits, coefficients, factors.  DEFINITIONS ONLY.
A coin is a pair (a Q round reads both entries, an R round the first). -/
open Finset Classical
noncomputable section
namespace MaskedHiding.LeafRounds
variable {K : Type} [Field K] {n : ℕ} {D : Fin n → Type} [∀ t, Fintype (D t)]

/-- the table T with its first j digits folded by the weights w at the coins x -/
def fold (w : ∀ t, K × K → D t → K) (x : Fin n → K × K) (j : ℕ) (T : (∀ t, D t) → K) (i : ∀ t, D t) : K :=
  ∑ i', (∏ t, if t.val < j then w t (x t) (i' t) else if i' t = i t then 1 else 0) * T i'

/-- sum over the digits from j on (folded digits are put to z), with factors o on them -/
def rest (z : ∀ t, D t) (o : ∀ t, D t → K) (j : ℕ) (g : (∀ t, D t) → K) : K :=
  ∑ i : ∀ t, D t, (∏ t, if t.val < j then (if i t = z t then 1 else 0) else o t (i t)) * g i

abbrev Mo (d : ℕ × ℕ) := Fin (d.1 + 1) × Fin (d.2 + 1)
def mono {d : ℕ × ℕ} (e : Mo d) (y : K × K) : K := y.1 ^ e.1.val * y.2 ^ e.2.val
/-- coefficients of f as a polynomial of degrees at most d (unique, as K has more than d elements) -/
def cof (d : ℕ × ℕ) (f : K × K → K) : Mo d → K :=
  if h : ∃ c : Mo d → K, ∑ e, c e • mono e = f then h.choose else 0

/-- a phase: n rounds, round t folds digit t; D_t = pt t, weights a_d = aw t -/
structure Phase (K : Type) {n : ℕ} (D : Fin n → Type) where
  z : ∀ t, D t
  pt : ∀ t, D t → K × K
  aw : ∀ t, D t → K
  o : ∀ t, D t → K
/-- the polynomial h of round t; val j x is the summand after j folds at the coins x -/
def Phase.h (P : Phase K D) (val : ℕ → (Fin n → K × K) → (∀ t, D t) → K) (x : Fin n → K × K) (t : Fin n)
    (y : K × K) : K := rest P.z P.o (t + 1) (val (t + 1) (Function.update x t y))
/-- the factor x^e + ∑ a_d d^e -/
def Phase.fac (P : Phase K D) (x : Fin n → K × K) (t : Fin n) {d : ℕ × ℕ} (e : Mo d) : K :=
  mono e (x t) + ∑ k, P.aw t k * mono e (P.pt t k)
end MaskedHiding.LeafRounds
