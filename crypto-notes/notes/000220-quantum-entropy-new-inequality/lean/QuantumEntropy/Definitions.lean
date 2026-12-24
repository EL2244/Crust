import Shared.Quantum.Definitions.Information

/-!
# States, entropy vectors, the basic inequalities and the penalty

Three notions come from the shared library: `IsDensity` (positive semidefinite with trace one), `marginal` (the partial
trace) and `vonNeumannEntropy` (−tr ρ log₂ ρ).
-/

noncomputable section
namespace QuantumEntropy
open Shared.Quantum Finset

/-! ## States -/

/-- A mixed state of finitely many quantum systems, named by the elements of `α`. Their dimensions are finite and otherwise
arbitrary. -/
structure State (α : Type) [Fintype α] [DecidableEq α] where
  dim : α → ℕ
  matrix : Matrix (∀ x, Fin (dim x)) (∀ x, Fin (dim x)) ℂ
  isDensity : IsDensity matrix

variable {α V : Type} [DecidableEq α]

/-- The entropy vector of a state: `ρ.entropy X` is the von Neumann entropy of its marginal on the set `X` of systems. -/
def State.entropy [Fintype α] (ρ : State α) (X : Finset α) : ℝ := vonNeumannEntropy (marginal ρ.matrix X)

/-! ## Linear expressions in entropies

Here `S` is any table of would-be entropies, whether or not it comes from a state. -/

/-- The conditional entropy S(X|Y). -/
def condEntropy (S : Finset α → ℝ) (X Y : Finset α) : ℝ := S (X ∪ Y) - S Y

/-- The conditional mutual information I(X;Y|Z). -/
def condInfo (S : Finset α → ℝ) (X Y Z : Finset α) : ℝ := condEntropy S X Z - condEntropy S X (Y ∪ Z)

/-- The mutual information I(X;Y). -/
def info (S : Finset α → ℝ) (X Y : Finset α) : ℝ := condInfo S X Y ∅

/-- The table `S` obeys the basic inequalities. -/
structure Basic (S : Finset α → ℝ) : Prop where
  empty : S ∅ = 0
  strong_subadditivity : ∀ X Y Z, Disjoint X Y → Disjoint X Z → Disjoint Y Z → 0 ≤ condInfo S X Y Z
  weak_monotonicity : ∀ X Y Z, Disjoint X Y → Disjoint X Z → Disjoint Y Z → 0 ≤ condEntropy S X Y + condEntropy S X Z

/-- The expression of Zhang and Yeung, I(a;b) + 2 I(c;d|a) + I(c;d|b) + I(a;c|d) + I(a;d|c) − I(c;d). -/
def ZY (S : Finset α → ℝ) (a b c d : α) : ℝ :=
  info S {a} {b} + 2 * condInfo S {c} {d} {a} + condInfo S {c} {d} {b} + condInfo S {a} {c} {d} + condInfo S {a} {d} {c}
    - info S {c} {d}

/-! ## Spares and the penalty -/

/-- Systems in families: there are `n v` with the label `v`. The original is `⟨v, 0⟩` (the paper's v₁), and the others are its
spares. -/
abbrev Families (n : V → ℕ) : Type := Σ v, Fin (n v)

variable [Fintype V] [DecidableEq V] {n : V → ℕ}

/-- The originals whose labels lie in `W`. -/
def originals (W : Finset V) : Finset (Families n) := univ.filter fun x => x.1 ∈ W ∧ x.2.val = 0

/-- The penalty Δ: the sum of the conditional entropies of each system given each other member of its family. -/
def penalty (S : Finset (Families n) → ℝ) : ℝ :=
  ∑ v, ∑ i : Fin (n v), ∑ j ∈ univ.erase i, condEntropy S {⟨v, i⟩} {⟨v, j⟩}

/-- The members of each family are copies up to `ε`: no term of the penalty exceeds `ε`. -/
def CopiesUpTo (S : Finset (Families n) → ℝ) (ε : ℝ) : Prop :=
  ∀ (v : V) (i j : Fin (n v)), i ≠ j → condEntropy S {⟨v, i⟩} {⟨v, j⟩} ≤ ε

/-! ## The 28 systems -/

inductive Label | a | b | c | d
  deriving DecidableEq, Nonempty

instance : Fintype Label := ⟨{.a, .b, .c, .d}, fun v => by cases v <;> decide⟩

/-- There are six systems with each of the labels a and b, and eight with each of c and d. -/
def familySize : Label → ℕ
  | .a | .b => 6
  | .c | .d => 8

/-- The 28 systems of the inequality. -/
abbrev System : Type := Families familySize

/-- The original with the label `v`. -/
def original (v : Label) : System := ⟨v, 0, by cases v <;> decide⟩

/-- ZY(a₁, b₁, c₁, d₁) + C Δ. -/
def penalizedZY (C : ℝ) (S : Finset System → ℝ) : ℝ :=
  ZY S (original .a) (original .b) (original .c) (original .d) + C * penalty S

/-! ## The two cones -/

/-- The quantum entropy cone: the closure of the set of entropy vectors of states of `n` systems. -/
def quantumCone (n : ℕ) : Set (Finset (Fin n) → ℝ) := closure (Set.range fun ρ : State (Fin n) => ρ.entropy)

/-- The cone that the basic inequalities define. -/
def basicCone (n : ℕ) : Set (Finset (Fin n) → ℝ) := {S | Basic S}

/-! ## A first and a second sample

The copy lemma speaks of two systems v and v′ for each label. They are the two summands of `V ⊕ V`. -/

/-- The systems v, for v in `W`. -/
def unprimed (W : Finset V) : Finset (V ⊕ V) := W.image Sum.inl

/-- The systems v′, for v in `W`. -/
def primed (W : Finset V) : Finset (V ⊕ V) := W.image Sum.inr

end QuantumEntropy
