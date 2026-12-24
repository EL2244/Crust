import DepthHierarchy.Arithmetic.Provable.Definable
/-!
# The ordering principle and the lift, in the language of arithmetic (Section 17.2)

These are the clauses of `OP a` and of `lift a a` once more, now with numbers of any model in the place of names. A variable,
table or chain is the tuple of its indices, and the length of the tuple tells its kind. The paper numbers the clauses by
polynomial-time functions. Buss's language has no symbols for those, so here a clause is its triple of literals, and a
Σᵇ₁ formula says which triples are clauses. Every number up to a bound gets a table, whether or not it codes a variable. The spare
tables do no harm, because each can be read as a copy of a real one (`DecodingLift`).
-/
namespace DepthHierarchy.Arithmetic.Provable

/-- A uniform family of 3-CNFs (Definition 17.1). `Has a C` says that `C` is a clause of the `a`th one. -/
structure Family where
  Has : ∀ {M : Type} [Numbers M], M → (Fin 3 → M) → Prop
  bound : ∀ {M : Type} [Numbers M], M → M
  has_definable {n : ℕ} (a x y z : Fin n) : Definable 1 true fun _ _ _ v => Has (v a) ![v x, v y, v z]
  bound_likeTerm {n : ℕ} (a : Fin n) : LikeTerm fun _ _ v => bound (v a)
  le_bound {M : Type} [Numbers M] {a : M} {C} : Has a C → ∀ j, C j ≤ bound a

macro_rules | `(tactic| definable_step) => `(tactic| first | apply Family.has_definable | apply Family.bound_likeTerm)

variable {M : Type} [Numbers M]

/-- Some clause has the property `P`. This is written with bounded quantifiers. -/
def Family.Some (η : Family) (a : M) (P : (Fin 3 → M) → Prop) : Prop :=
  ∃ x ≤ η.bound a, ∃ y ≤ η.bound a, ∃ z ≤ η.bound a, η.Has a ![x, y, z] ∧ P ![x, y, z]

theorem Family.Some.exists {η : Family} {a : M} {P} : η.Some a P → ∃ c, η.Has a c ∧ P c
  | ⟨_, _, _, _, _, _, h⟩ => ⟨_, h⟩

theorem Family.some (η : Family) {a : M} {P : (Fin 3 → M) → Prop} {c} (hc : η.Has a c) (h : P c) : η.Some a P :=
  ⟨c 0, η.le_bound hc 0, c 1, η.le_bound hc 1, c 2, η.le_bound hc 2, (triple_entries c).symm ▸ ⟨hc, h⟩⟩

/-- Σᵇᵢ(α) induction implies that, for all `a ≥ 1`, the oracle does not satisfy the `a`th 3-CNF of the family. -/
def Refutes (i : ℕ) (η : Family) : Prop :=
  ∀ (M : Type) [Numbers M] (α : M → Prop), Induction i α → ∀ a : M, 0 < a → ¬∀ C, η.Has a C → ClauseTrue α C

/-- `C` is a piece of the split clause `ℓ 0 ∨ … ∨ ℓ (m-1)`. The auxiliary variables are `pair j name`. -/
def Split (name m : M) (ℓ : M → M) (C : Fin 3 → M) : Prop :=
  C = unitClause (literal (pair 0 name) false) ∨
  (∃ j < m, C = ![literal (pair j name) true, ℓ j, literal (pair (j + 1) name) false]) ∨
  C = unitClause (literal (pair m name) true)

/-! ## The ordering principle -/

def precedes (x y : M) : M := tuple [x, y]

def OrderingClause (a : M) (C : Fin 3 → M) : Prop :=
  ∃ x < a, C = unitClause (literal (precedes x x) false) ∨
    (∃ y < a, ∃ z < a, C = ![literal (precedes x y) false, literal (precedes y z) false, literal (precedes x z) true]) ∨
    Split (tuple [x, 0]) a (fun y => literal (precedes y x) true) C

/-! ## The lift -/

def rows (a : M) : M := 10 * a * a + 1

structure Chain (M : Type) where
  name : M
  source : M
  target : M

def varChain (y : M) : Chain M := ⟨tuple [y], tuple [], tuple [y]⟩

def clauseChain (c : Fin 3 → M) (j : Fin 3) : Chain M :=
  ⟨tuple [c 0, c 1, c 2, j.val], tuple [half (c j)], tuple [c 0, c 1, c 2]⟩

def Chain.table (ch : Chain M) (a i : M) : M := if i = 0 then ch.source else if i = a then ch.target else tuple [ch.name, i]

def value (y r : M) : M := tuple [y, r]

def color (X r w : M) : M := tuple [X, r, w]

def matched (ch : Chain M) (i r s : M) : M := tuple [ch.name, i, r, s]

def partner (ch : Chain M) (i : M) (forward : Bool) (r s : M) : M := bif forward then matched ch i r s else matched ch i s r

/-- The literal "in table `i` of the chain of `(c, j)`, row `r` holds `b`". -/
def holds (c : Fin 3 → M) (j : Fin 3) (i r : M) (b : Bool) : M :=
  if i = 0 then
    if c j = 2 * half (c j) then literal (value (half (c j)) r) (!b) else literal (value (half (c j)) r) b
  else literal (tuple [c 0, c 1, c 2, j.val, i, r]) b

def RootClause (a : M) (C : Fin 3 → M) : Prop :=
  ∃ r < rows a, ∃ w < a, ∃ u ≤ r, ∃ remainder < a, r = a * u + remainder ∧
    C = unitClause (if r = 0 then literal (color (tuple []) r w) false
      else if remainder = w then literal (color (tuple []) r w) true else literal (color (tuple []) r w) false)

/-- Each link of the chain is a perfect matching that preserves colors. -/
def ChainClause (a : M) (ch : Chain M) (C : Fin 3 → M) : Prop :=
  ∃ i < a, ∃ r < rows a, ∃ b : Bool,
    Split (tuple [ch.name, i, b.toNat, r]) (rows a) (fun s => literal (partner ch i b r s) true) C ∨
    (∃ s < rows a, ∃ s' < rows a, s ≠ s' ∧
      C = ![literal (partner ch i b r s) false, literal (partner ch i b r s') false, literal (partner ch i b r s') false]) ∨
    (∃ s < rows a, ∃ w < a,
      C = ![literal (matched ch i r s) false, literal (color (ch.table a i) r w) (!b), literal (color (ch.table a (i + 1)) s w) b])

/-- The chain of `(c, j)` preserves values too. -/
def ValueClause (a : M) (c : Fin 3 → M) (j : Fin 3) (C : Fin 3 → M) : Prop :=
  ∃ i < a, ∃ r < rows a, ∃ s < rows a, ∃ b : Bool,
    C = ![literal (matched (clauseChain c j) i r s) false, holds c j i r (!b), holds c j (i + 1) s b]

def RowClause (a : M) (c C : Fin 3 → M) : Prop :=
  ∃ r < rows a, C = ![holds c 0 a r true, holds c 1 a r true, holds c 2 a r true]

def LiftClause (η : Family) (a : M) (C : Fin 3 → M) : Prop :=
  RootClause a C ∨ (∃ y ≤ η.bound a, ChainClause a (varChain y) C) ∨
    η.Some a fun c => RowClause a c C ∨ ∃ j, ChainClause a (clauseChain c j) C ∨ ValueClause a c j C

end DepthHierarchy.Arithmetic.Provable
