import Mathlib.Data.Finset.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
/- The model of Section 2: codes, separate families, Price and readiness. -/
namespace KeyTable

structure Code (Key Id : Type) where
  K : Finset Key
  beta : Finset Id
  cap : ℝ

variable {Key Id : Type}

def Sep (Z : List (Code Key Id)) : Prop := Z.Pairwise (fun a b => Disjoint a.beta b.beta)

def Price (ok : Code Key Id → Prop) : Prop :=
  ∀ (E Z : List (Code Key Id)), (∀ e ∈ E, ok e) → (∀ z ∈ Z, ok z) → Sep Z →
    (∀ z ∈ Z, ∀ l ∈ z.K, ∃ e ∈ E, l ∈ e.K) → (Z.map Code.cap).sum ≤ (E.map Code.cap).sum

/-- The codes `ok` show keys of `T`, have nonnegative caps and satisfy Price. -/
structure Table (ok : Code Key Id → Prop) (T : Finset Key) : Prop where
  keys : ∀ z, ok z → z.K ⊆ T ∧ 0 ≤ z.cap
  price : Price ok

/-- A separate family of `N` codes with caps in `[v, (1 + ε) v]`. -/
def Family (ok : Code Key Id → Prop) (N : ℕ) (ε v : ℝ) (Z : List (Code Key Id)) : Prop :=
  (∀ z ∈ Z, ok z) ∧ Sep Z ∧ Z.length = N ∧ ∀ z ∈ Z, v ≤ z.cap ∧ z.cap ≤ (1 + ε) * v

def Ready (ok : Code Key Id → Prop) (N : ℕ) (ε v : ℝ) : Prop := ∃ Z, Family ok N ε v Z

/-- Ready at `v` with codes that show pairwise disjoint sets of at most `k` keys. -/
def ReadyFew (ok : Code Key Id → Prop) (N k : ℕ) (ε v : ℝ) : Prop :=
  ∃ Z, Family ok N ε v Z ∧ Z.Pairwise (fun a b => Disjoint a.K b.K) ∧ ∀ z ∈ Z, z.K.card ≤ k

end KeyTable
