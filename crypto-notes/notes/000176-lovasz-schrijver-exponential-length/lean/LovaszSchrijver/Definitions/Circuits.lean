import LovaszSchrijver.Definitions.Formula

/-!
# Monotone linear programming circuits, and a function that is hard for them (Section 7.1)

A wire carries an extended real number, that is, a value in `[-∞, ∞]`.
-/

noncomputable section

namespace LSLowerBound
open Matrix

/-- The linear program "maximize `(c + C w) ⬝ p` subject to `A p ≤ b + B w` and `p ≥ 0`", in which the `k` inputs `w`
enter the right-hand side and the objective with nonnegative coefficients (Definition 7.1). -/
structure Program (k : ℕ) where
  (constraints unknowns : ℕ)
  A : Matrix (Fin constraints) (Fin unknowns) ℝ
  b : Fin constraints → ℝ
  c : Fin unknowns → ℝ
  B : Matrix (Fin constraints) (Fin k) ℝ
  C : Matrix (Fin unknowns) (Fin k) ℝ
  B_nonneg : ∀ i j, 0 ≤ B i j
  C_nonneg : ∀ i j, 0 ≤ C i j

/-- The optimum of the program, which is `-∞` if it is infeasible and `∞` if it is unbounded. Infinite inputs are
approached from below, so a single input `-∞` makes the output `-∞`. -/
def Program.maximum {k : ℕ} (P : Program k) (input : Fin k → EReal) : EReal :=
  sSup {v | ∃ (w : Fin k → ℝ) (p : Fin P.unknowns → ℝ), (∀ i, w i ≤ input i) ∧
    0 ≤ p ∧ P.A *ᵥ p ≤ P.b + P.B *ᵥ w ∧ v = ((P.c + P.C *ᵥ w) ⬝ᵥ p : ℝ)}

/-- The optimum of the dual program. Infinite inputs are approached from above, so a single input `∞` makes the output
`∞`. -/
def Program.minimum {k : ℕ} (P : Program k) (input : Fin k → EReal) : EReal :=
  sInf {v | ∃ (w : Fin k → ℝ) (q : Fin P.constraints → ℝ), (∀ i, input i ≤ w i) ∧
    0 ≤ q ∧ P.c + P.C *ᵥ w ≤ P.Aᵀ *ᵥ q ∧ v = ((P.b + P.B *ᵥ w) ⬝ᵥ q : ℝ)}

/-- A gate that comes after `m` others, in a circuit whose input bits are indexed by `ι`. -/
inductive Gate (ι : Type) (m : ℕ)
  | input (i : ι)
  | const (v : EReal)
  /-- A monotone real gate: any nondecreasing function of two wires. -/
  | real (f : EReal × EReal → EReal) (monotone : Monotone f) (left right : Fin m)
  | maximize {k : ℕ} (P : Program k) (wires : Fin k → Fin m)
  | minimize {k : ℕ} (P : Program k) (wires : Fin k → Fin m)

/-- A circuit of `m` monotone real gates and monotone linear programming gates. -/
inductive Circuit (ι : Type) : ℕ → Type
  | nil : Circuit ι 0
  | snoc {m : ℕ} : Circuit ι m → Gate ι m → Circuit ι (m + 1)

variable {ι : Type} {m : ℕ}

def Gate.eval (x : ι → Bool) (earlier : Fin m → EReal) : Gate ι m → EReal
  | .input i => if x i then 1 else 0
  | .const v => v
  | .real f _ left right => f (earlier left, earlier right)
  | .maximize P wires => P.maximum (earlier ∘ wires)
  | .minimize P wires => P.minimum (earlier ∘ wires)

def Gate.size : Gate ι m → ℕ
  | .maximize (k := k) P _ | .minimize (k := k) P _ => 1 + k + P.constraints + P.unknowns
  | _ => 1

/-- The values of all the gates. -/
def Circuit.eval (x : ι → Bool) : ∀ {m}, Circuit ι m → Fin m → EReal
  | _, .nil => Fin.elim0
  | _, .snoc C g => Fin.snoc (C.eval x) (g.eval x (C.eval x))

def Circuit.size : ∀ {m}, Circuit ι m → ℕ
  | _, .nil => 0
  | _, .snoc C g => C.size + g.size

/-- The last gate is larger on each input that `f` accepts than on each input that it rejects. A circuit whose output is
`f` itself is a special case. -/
def Circuit.Separates (C : Circuit ι (m + 1)) (f : (ι → Bool) → Bool) : Prop :=
  ∀ x y, f x = true → f y = false → C.eval y (Fin.last m) < C.eval x (Fin.last m)

/-! ## The hard function -/

variable {V E : Type} [Fintype E]

/-- The entries of the tables are unknowns modulo 2. A vertex equation prescribes the sum of one entry from each of the
edges at a vertex. -/
structure VertexEquation (G : Multigraph V E) (t : ℕ) where
  vertex : V
  address : G.cut {vertex} → Address t
  value : ZMod 2

open Classical in
/-- The function `fₙ`: the chosen vertex equations have no common solution. -/
def unsolvable (G : Multigraph V E) (t : ℕ) (chosen : VertexEquation G t → Bool) : Bool :=
  ¬∃ y : E → Address t → ZMod 2, ∀ q, chosen q → ∑ e, y e.1 (q.address e) = q.value

end LSLowerBound
