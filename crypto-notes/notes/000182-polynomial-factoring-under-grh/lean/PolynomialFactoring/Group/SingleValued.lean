import PolynomialFactoring.Group.Triples

/-!
# Making the product single-valued (Section 12.3)

Fix a code of an element `e`. In the coloring over that code, the triples whose first entry is still generic have a
single-valued product.
-/

noncomputable section

namespace PolynomialFactoring.Coloring

open Classical Finset

namespace GenericProduct

variable {Ω S T : Type} [Fintype Ω] [Coding Ω S] [Coding Ω T] {M N : Coloring Ω} {P : M.GenericProduct S}

variable (P N T) in
/-- `N` is the coloring `M` with a code of `e` fixed, and its sort `T` is the paper's `G₀`: the triples whose first
entry still has rank one. -/
structure GenericTriples where
  e : S
  finer : N.Refines M
  fixed : N.Determines () e
  /-- Objects that are independent in `N` are independent from `e` in `M`. -/
  rank_lt : ∀ {A : Type} [Coding Ω A] [M.Short 800 A] (x : A), N.rank x + 1 ≤ M.rank (e, x)
  val : T → S × S × S
  injective : val.Injective
  invariantMap_val : N.InvariantMap () val
  range : ∀ x, (∃ α, val α = x) ↔ P.Triple e x ∧ N.rank x.1 = 1

namespace GenericTriples

attribute [invariant] invariantMap_val

variable (G : P.GenericTriples T N) {α β γ δ κ : T}

theorem triple (α : T) : P.Triple G.e (G.val α) := ((G.range _).1 ⟨α, rfl⟩).1

theorem rank_first (α : T) : N.rank (G.val α).1 = 1 := ((G.range _).1 ⟨α, rfl⟩).2

include G in
/-- Two of the three objects of a product still determine the third. -/
theorem line {a b c : S} (h : P.Mul a b c) : N.Determines (a, b) c ∧ N.Determines (a, c) b ∧ N.Determines (b, c) a :=
  let ⟨hc, hb, ha⟩ := (P.collinear h).det
  ⟨G.finer.determines hc, G.finer.determines hb, G.finer.determines ha⟩

/-- `γ` is the product of the independent triples `α` and `β`. -/
def Mul (α β γ : T) : Prop := P.Law (G.val α) (G.val β) (G.val γ) ∧ 2 ≤ N.rank (α, β)

section
variable [M.Short 900 S]

include G

theorem rank_le_one (a : S) : N.rank a ≤ 1 := Nat.le_of_succ_le_succ ((G.rank_lt a).trans (P.rank_pair_le G.e a))

/-- Any object that still has rank one is the first entry of a triple. -/
theorem nonempty {a : S} (generic : N.rank a = 1) : Nonempty T := by
  have free : 2 ≤ M.rank (G.e, a) := by have := G.rank_lt a; omega
  obtain ⟨a', h'⟩ := P.exists_mul (P.inv G.e) a (by ranks only [free, P.inv_determines G.e])
  obtain ⟨a'', h''⟩ := P.exists_mul a G.e (by ranks only [free])
  obtain ⟨α, -⟩ := (G.range (a, a', a'')).2 ⟨⟨by simpa only [P.inv_inv] using P.left h', h''⟩, generic⟩
  exact ⟨α⟩

end

variable [N.Short 900 S] [N.Short 800 T]

/-- A triple is determined by its first entry. -/
theorem first_determines (α : T) : N.Determines (G.val α).1 α := by
  determined [G.fixed, G.line (G.triple α).1, G.line (G.triple α).2,
    G.invariantMap_val.determines_argument G.injective α]

theorem Mul.collinear {G : P.GenericTriples T N} (h : G.Mul α β γ) : N.Collinear α β γ := by
  obtain ⟨free, line, _, _, _⟩ := h.2, G.line h.1.1, G.first_determines α, G.first_determines β, G.first_determines γ
  exact ⟨by ranks [G.rank_first α, G.rank_first β, G.rank_first γ], by determined, by determined, by determined⟩

variable [M.Short 900 S]

theorem exists_inverse (α : T) : ∃ β, G.val β = P.invert (G.val α) :=
  (G.range _).2 ⟨(G.triple α).invert, show N.rank (P.inv (G.val α).1) = 1 by
    ranks [G.rank_first α, G.rank_le_one (P.inv (G.val α).1), G.finer.determines (P.inv_determines (G.val α).1)]⟩

/-- The first entries of two independent triples are independent from each other and from `e`. -/
theorem independent (free : 2 ≤ N.rank (α, β)) : 3 ≤ M.rank (G.e, (G.val α).1, (G.val β).1) :=
  le_trans (by ranks [G.first_determines α, G.first_determines β]) (G.rank_lt _)

theorem exists_mul (α β : T) (free : 2 ≤ N.rank (α, β)) : ∃ γ, G.Mul α β γ := by
  obtain ⟨x, triple, law⟩ := exists_law (G.triple α) (G.triple β) (G.independent free)
  have generic : N.rank x.1 = 1 := by
    ranks [G.first_determines α, G.first_determines β, G.rank_first α, G.rank_le_one x.1, G.line law.1]
  obtain ⟨γ, rfl⟩ := (G.range x).2 ⟨triple, generic⟩
  exact ⟨γ, law, free⟩

variable {G} (separated : P.Separated)

include separated

theorem Mul.unique {γ' : T} (h : G.Mul α β γ) (h' : G.Mul α β γ') : γ = γ' :=
  G.injective (h.1.unique separated (G.triple α) (G.triple β) (G.triple γ) (G.triple γ') h'.1 (G.independent h.2))

theorem Mul.assoc (αβ : G.Mul α β γ) (βδ : G.Mul β δ κ) (free : 3 ≤ N.rank (α, β, δ)) :
    ∃ φ, G.Mul γ δ φ ∧ G.Mul α κ φ := by
  obtain ⟨φ, γδ⟩ := G.exists_mul γ δ (by ranks [αβ.collinear.facts])
  obtain ⟨ψ, ακ⟩ := G.exists_mul α κ (by ranks [βδ.collinear.facts])
  have four : 4 ≤ M.rank (G.e, (G.val α).1, (G.val β).1, (G.val δ).1) :=
    le_trans (by ranks [G.first_determines α, G.first_determines β, G.first_determines δ]) (G.rank_lt _)
  obtain rfl : φ = ψ := G.injective <|
    Law.assoc separated (G.triple α) (G.triple β) (G.triple δ) (G.triple φ) (G.triple ψ) αβ.1 βδ.1 γδ.1 ακ.1 four
  exact ⟨φ, γδ, ακ⟩

/-- The product of triples satisfies the three rules, and has only one value. -/
theorem exists_singleValued (G : P.GenericTriples T N) (nonempty : Nonempty T) :
    ∃ P' : N.GenericProduct T, P'.SingleValued := by
  choose inv val_inv using G.exists_inverse
  have inv_inv (α : T) : inv (inv α) = α := G.injective (by rw [val_inv, val_inv, invert_invert])
  have map : N.InvariantMap () inv := G.invariantMap_val.of_comp G.injective <| by
    simp only [val_inv, invert]
    invariant [G.finer.invariantMap P.invariantMap_inv]
  have back (α : T) : N.Determines (inv α) α := map.determines_argument (Function.LeftInverse.injective inv_inv) α
  exact ⟨{
    Mul := G.Mul
    inv, inv_inv, nonempty
    invariant_mul := by simp only [Mul, Law]; invariant [G.finer.invariant P.invariant_mul]
    invariantMap_inv := map
    rank_eq α := by ranks [G.first_determines α, G.rank_first α]
    exists_mul := G.exists_mul
    collinear := Mul.collinear
    left := fun {α β γ} h => ⟨val_inv α ▸ h.1.left, by ranks [h.collinear.facts, back α]⟩
    right := fun {α β γ} h => ⟨val_inv β ▸ h.1.right, by ranks [h.collinear.facts, back β]⟩
    assoc := Mul.assoc separated }, fun _ _ _ _ => Mul.unique separated⟩

end GenericTriples

/-- Once one more short tuple is fixed, a separated product gives a single-valued one. -/
theorem Separated.exists_singleValued [M.Short 900 S] {P : M.GenericProduct S} (separated : P.Separated)
    (deep : 0 < M.depth) :
    ∃ (N : Coloring Ω) (_ : N.Refines M) (_ : N.depth + 1 = M.depth) (T : Type) (_ : Coding Ω T) (_ : N.Short 800 T)
      (P' : N.GenericProduct T), P'.SingleValued := by
  obtain ⟨e⟩ := P.nonempty
  obtain ⟨W, codes⟩ := exists_code (Ω := Ω) e
  have : M.Determines W e := M.determines_of_codes codes
  have finer := M.fix_refines W deep
  have fixed : (M.fix W deep).Determines () e := determines_fix.2 (by determined)
  obtain ⟨T, coding, short, val, injective, invariantMap_val, range⟩ :=
    (M.fix W deep).exists_subsort 800 (fun x : S × S × S => P.Triple e x ∧ (M.fix W deep).rank x.1 = 1)
      (by unfold Triple; invariant [finer.invariant P.invariant_mul])
  have G : P.GenericTriples T (M.fix W deep) :=
    { e, finer, fixed, val, injective, invariantMap_val, range
      rank_lt x := by rw [rank_fix]; ranks only [P.rank_eq e] }
  obtain ⟨a, -, generic⟩ := M.exists_generic e () W
  have large : (M.fix W deep).rank a = 1 := by rw [rank_fix]; ranks [P.rank_eq e]
  exact ⟨_, finer, M.depth_fix W deep, T, coding, short, G.exists_singleValued separated (G.nonempty large)⟩

end GenericProduct

end PolynomialFactoring.Coloring
