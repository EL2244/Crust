import ShiftConjugacy.Definitions
/-!
# The sign-gyration invariants

The definitions of Section 11: for a conjugacy, for a step RS → SR with entries of either sign, and for an isomorphism
of dimension modules. They name the class in Theorem 3.1.
-/
namespace ShiftConjugacy
open SymbolicDynamics.FullShift (shift)
noncomputable section
variable {n m : ℕ}

/-! ## Conjugacies -/

/-- The edges x₀ … x_(k-1). Lists are ordered lexicographically, so edges are ordered by initial vertex, then by
terminal vertex, then by number. -/
def firstEdges (k : ℕ) (x : ℤ → Edge (Fin n)) : List (List ℕ) :=
  (List.range k).map fun s : ℕ => [(x s).src, (x s).tgt, (x s).num]

/-- The base point of an orbit of length `k` is the point whose first edges are least. -/
def IsBasePoint (k : ℕ) (x : ℤ → Edge (Fin n)) : Prop :=
  leastPeriod x = k ∧ ∀ i, ¬ firstEdges k (shift i x) < firstEdges k x

/-- The orbit of `x` comes before that of `y`: its base point is the smaller. -/
def Precedes (k : ℕ) (x y : ℤ → Edge (Fin n)) : Prop :=
  ∃ i, ∀ j, firstEdges k (shift i x) < firstEdges k (shift j y)

section
variable {A : Mat n} {B : Mat m}

/-- gy_k(h): the sum over the base points x of the j such that h(x) is σ^j of a base point. -/
def gyrationNumber (k : ℕ) (h : edgeShift A → edgeShift B) : ZMod k :=
  ∑ᶠ (x : edgeShift A) (_ : IsBasePoint k x.1) (j : Fin k) (_ : IsBasePoint k (shift (-(j : ℕ)) (h x).1)),
    ((j : ℕ) : ZMod k)

/-- The number of pairs of orbits of length `k` whose order `h` reverses. Its parity is sg_k(h). -/
def reversals (k : ℕ) (h : edgeShift A → edgeShift B) : ℕ :=
  Nat.card {p : edgeShift A × edgeShift A //
    IsBasePoint k p.1.1 ∧ IsBasePoint k p.2.1 ∧ Precedes k p.1.1 p.2.1 ∧ Precedes k (h p.2).1 (h p.1).1}

/-- sgc_k(h) = gy_k(h) + (k/2) (sg_(k/2)(h) + sg_(k/4)(h) + ⋯). -/
def sgc (k : ℕ) (h : edgeShift A → edgeShift B) : ZMod k :=
  gyrationNumber k h + ∑ j ∈ Finset.range k, reversals j h • halfTurns j k

end

/-! ## Steps -/

/-- An edge of RS from u to w is an edge r of R from u to some v, followed by an edge s of S from v to w. The rule `ν`
gives these parallel edges their numbers, in any order. -/
def Numbers (R : Matrix (Fin n) (Fin m) ℕ) (S : Matrix (Fin m) (Fin n) ℕ) (ν : Fin n → Fin n → Fin m × ℕ × ℕ → ℕ) :
    Prop :=
  ∀ u w, Set.BijOn (ν u w) {e | e.2.1 < R u e.1 ∧ e.2.2 < S e.1 w} (Set.Iio ((R * S) u w))

/-- The conjugacy of a step maps the point with edges x_i = r_i s_i to the point with edges y_i = s_i r_(i+1). -/
def IsStepConjugacy (R : Matrix (Fin n) (Fin m) ℕ) (S : Matrix (Fin m) (Fin n) ℕ)
    (h : edgeShift (R * S) → edgeShift (S * R)) : Prop :=
  ∃ ν ν', Numbers R S ν ∧ Numbers S R ν' ∧ ∀ (x : edgeShift (R * S)) (v : ℤ → Fin m) (r s : ℤ → ℕ),
    (∀ i, r i < R (x.1 i).src (v i) ∧ s i < S (v i) (x.1 i).tgt ∧
      (x.1 i).num = ν (x.1 i).src (x.1 i).tgt (v i, r i, s i)) →
    ∀ i, (h x).1 i = ⟨v i, v (i + 1), ν' (v i) (v (i + 1)) ((x.1 i).tgt, s i, r (i + 1))⟩

/-- c = sgc_k(R, S), for entries of either sign: reduce them modulo k · k! to non-negative integers, and count orbits. -/
def IsStepNumber (k : ℕ) (R : Matrix (Fin n) (Fin m) ℤ) (S : Matrix (Fin m) (Fin n) ℤ) (c : ZMod k) : Prop :=
  ∃ (R' : Matrix (Fin n) (Fin m) ℕ) (S' : Matrix (Fin m) (Fin n) ℕ) (h : edgeShift (R' * S') → edgeShift (S' * R')),
    (∀ i j, R i j ≡ R' i j [ZMOD (k * k.factorial : ℕ)]) ∧ (∀ i j, S i j ≡ S' i j [ZMOD (k * k.factorial : ℕ)]) ∧
    IsStepConjugacy R' S' h ∧ c = sgc k h

/-! ## Isomorphisms -/

/-- `StepSequence k A B a M c`: steps, each taken forwards or backwards, lead from A to B and induce v ↦ t^a vM, and c
is the sum of their numbers modulo k, with a minus sign for each backward step. -/
inductive StepSequence (k : ℕ) : {n m : ℕ} → Matrix (Fin n) (Fin n) ℤ → Matrix (Fin m) (Fin m) ℤ → ℕ →
    Matrix (Fin n) (Fin m) ℤ → ZMod k → Prop
  | forward {n m : ℕ} {R : Matrix (Fin n) (Fin m) ℤ} {S : Matrix (Fin m) (Fin n) ℤ} {c : ZMod k} :
      IsStepNumber k R S c → StepSequence k (R * S) (S * R) 0 R c
  | backward {n m : ℕ} {R : Matrix (Fin n) (Fin m) ℤ} {S : Matrix (Fin m) (Fin n) ℤ} {c : ZMod k} :
      IsStepNumber k R S c → StepSequence k (S * R) (R * S) 1 S (-c)
  | trans {n m l : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} {B : Matrix (Fin m) (Fin m) ℤ} {C : Matrix (Fin l) (Fin l) ℤ}
      {a b : ℕ} {M : Matrix (Fin n) (Fin m) ℤ} {M' : Matrix (Fin m) (Fin l) ℤ} {c c' : ZMod k} :
      StepSequence k A B a M c → StepSequence k B C b M' c' → StepSequence k A C (a + b) (M * M') (c + c')

/-- c = sgc_k(φ): some sequence of steps induces φ, and the sum of its numbers is c. -/
def HasInvariant (k : ℕ) {A : Mat n} {B : Mat m} (φ : ModuleIso A B) (c : ZMod k) : Prop :=
  ∃ a M, StepSequence k (A.map Nat.cast) (B.map Nat.cast) a M c ∧
    ∀ i, φ (generator A 0 i) = ∑ j, M i j • generator B a j

end
end ShiftConjugacy
