import PolynomialFactoring.Group.Tools
import PolynomialFactoring.Group.Lines

/-!
# A many-valued product of independent objects

The three rules of Lemma 12.5. Curves satisfy them, and the group is reached by improving such a product twice: first
it is made *separated*, and then *single-valued*.
-/

noncomputable section

namespace PolynomialFactoring.Coloring

open Classical Finset

variable {Ω S B C : Type} [Fintype Ω] [Coding Ω S] [Coding Ω B] [Coding Ω C] {M : Coloring Ω}

variable (M S) in
/-- An invariant product on a sort of rank one, defined for independent factors and possibly with several values. -/
structure GenericProduct where
  /-- `Mul s t u` says that `u` is a value of the product of `s` and `t`. -/
  Mul : S → S → S → Prop
  inv : S → S
  invariant_mul : M.Invariant () fun p : S × S × S => Mul p.1 p.2.1 p.2.2
  invariantMap_inv : M.InvariantMap () inv
  nonempty : Nonempty S
  rank_eq : ∀ s : S, M.rank s = 1
  inv_inv : ∀ s, inv (inv s) = s
  /-- (Lines) Independent objects have a product, and it lies on their line. -/
  exists_mul : ∀ s t, 2 ≤ M.rank (s, t) → ∃ u, Mul s t u
  collinear : ∀ {s t u}, Mul s t u → M.Collinear s t u
  /-- (Symmetry) A factor can be moved to the other side. -/
  left : ∀ {s t u}, Mul s t u → Mul (inv s) u t
  right : ∀ {s t u}, Mul s t u → Mul u (inv t) s
  /-- (Associativity) For independent factors, `(a * b) * c` and `a * (b * c)` have a common value. -/
  assoc : ∀ {a b c ab bc}, Mul a b ab → Mul b c bc → 3 ≤ M.rank (a, b, c) → ∃ v, Mul ab c v ∧ Mul a bc v

namespace GenericProduct

attribute [invariant] invariant_mul invariantMap_inv

variable (P : M.GenericProduct S) {s t u u' : S}

/-- (Separation) Two interdefinable values of one product are equal. -/
def Separated : Prop := ∀ ⦃s t u u'⦄, P.Mul s t u → P.Mul s t u' → M.Determines u u' → u = u'

/-- A product has only one value. -/
def SingleValued : Prop := ∀ ⦃s t u u'⦄, P.Mul s t u → P.Mul s t u' → u = u'

theorem flip (h : P.Mul s t u) : P.Mul (P.inv t) (P.inv s) (P.inv u) := P.left (P.right (P.left h))

variable [M.Short 700 S] [M.Short 600 B] [M.Short 600 C]

theorem inv_determines (s : S) : M.Determines (P.inv s) s := by
  simpa only [P.inv_inv] using show M.Determines (P.inv s) (P.inv (P.inv s)) by determined

/-- (Associativity), read from left to right. -/
theorem assoc_right {a b c ab v : S} (h : P.Mul a b ab) (k : P.Mul ab c v) (free : 3 ≤ M.rank (a, b, c)) :
    ∃ bc, P.Mul b c bc ∧ P.Mul a bc v :=
  let ⟨bc, first, second⟩ := P.assoc (P.left h) k (by ranks [(P.collinear h).det, P.inv_determines a])
  ⟨bc, first, P.inv_inv a ▸ P.left second⟩

variable {P} in
/-- At most one value of a product lies in a subspace `w` that does not contain the line of its factors. That `w` does
not contain the line is shown by an object `z`, of larger rank than `w`, that lies in the span of both. -/
theorem Separated.eq (separated : P.Separated) (h : P.Mul s t u) (h' : P.Mul s t u') (w : B) (z : C)
    (outside : M.rank w < M.rank z) (span : M.Determines (w, s, t) z) (both : M.Determines w (u, u')) : u = u' :=
  separated h h' (by ranks [(P.collinear h).facts, (P.collinear h').det])

theorem rank_pair_le (P : M.GenericProduct S) (s t : S) : M.rank (s, t) ≤ 2 := by ranks [P.rank_eq s, P.rank_eq t]

theorem rank_triple_le (P : M.GenericProduct S) (s t u : S) : M.rank (s, t, u) ≤ 3 := by
  ranks [P.rank_eq s, P.rank_pair_le t u]

end GenericProduct

end PolynomialFactoring.Coloring
