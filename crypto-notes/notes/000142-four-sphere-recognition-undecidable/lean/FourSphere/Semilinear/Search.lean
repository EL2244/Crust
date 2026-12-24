import FourSphere.Semilinear.FirstOrder

/-!
# Algorithms by exhaustive search

Every semilinear set, semilinear map and rational point is named by a formula, and first-order sentences about them can
be decided. So if such objects with a first-order property always exist, then an algorithm finds them.
-/
noncomputable section

namespace FourSphere

open Complexity RealTuple

variable {α β E F : Type} [Coded α] [Coded β] [NormedAddCommGroup E] [NormedSpace ℝ E] [Coords E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Coords F]

/-! ## Rational points -/

theorem isRational_iff {c : ℝ} : IsRational c ↔ ∃ q : ℚ, c = q :=
  ⟨fun ⟨_, h⟩ => (Formula.exists_rat_holds ((h c).1 rfl)).imp fun _ => (h _).2, by rintro ⟨q, rfl⟩; semilinear⟩

/-- A nonempty semilinear set has a rational point. -/
theorem IsSemilinear.exists_isRational {S : Set E} (h : IsSemilinear S) (ne : S.Nonempty) : ∃ x ∈ S, IsRational x := by
  have vector (n) (S : Set (R n)) (h : IsSemilinear S) (ne : S.Nonempty) : ∃ x ∈ S, IsRational x := by
    obtain ⟨x, hx⟩ := ne
    induction n with
    | zero => exact ⟨0, Subsingleton.elim x 0 ▸ hx, by semilinear⟩
    | succ n ih =>
      obtain ⟨φ, hφ⟩ : IsSemilinear {t : ℝ | ∃ y : R n, (Fin.cons t y : R (n + 1)) ∈ S} := by semilinear
      obtain ⟨q, hq⟩ := Formula.exists_rat_holds ((hφ (x 0)).1 ⟨Fin.tail x, by rwa [Fin.cons_self_tail]⟩)
      obtain ⟨y, hy⟩ := (hφ _).2 hq
      obtain ⟨z, hz, rational⟩ := ih {y | (Fin.cons (q : ℝ) y : R (n + 1)) ∈ S} (by semilinear) y hy
      exact ⟨_, hz, by semilinear⟩
  obtain ⟨_, ⟨x, hx, rfl⟩, rational⟩ := vector _ (Coords.coord '' S) (by semilinear) (ne.image _)
  exact ⟨Coords.coord.symm (Coords.coord x), by simpa using hx, by semilinear⟩

/-! ## Names -/

/-- The set that a formula names. -/
def Formula.toSet (φ : Formula) : Set E := {x | φ.Holds (values x)}

/-- The map whose graph a formula names. -/
def Formula.toMap (φ : Formula) (x : E) : F := theUnique fun y => (x, y) ∈ φ.toSet

/-- The point that a formula names. -/
def Formula.toPoint (φ : Formula) : E := theUnique fun x => x ∈ φ.toSet

@[semilinear] theorem Formula.effective_toSet : Effective fun φ : Formula => (φ.toSet : Set E) :=
  ⟨fun φ => φ, by computable, fun _ _ => .rfl⟩

theorem Formula.eq_toMap {φ : Formula} {f : E → F} (h : ∀ p : E × F, f p.1 = p.2 ↔ φ.Holds (values p)) : f = φ.toMap :=
  funext fun x =>
    (theUnique_eq (P := fun y : F => (x, y) ∈ φ.toSet) ((h (x, f x)).1 rfl) fun y hy => ((h (x, y)).2 hy).symm).symm

theorem IsSemilinear.exists_formula {S : Set E} (h : IsSemilinear S) : ∃ φ : Formula, S = φ.toSet :=
  h.imp fun _ => Set.ext

theorem IsSemilinearMap.exists_formula {f : E → F} (h : IsSemilinearMap f) : ∃ φ : Formula, f = φ.toMap :=
  h.imp fun _ => Formula.eq_toMap

theorem IsRational.exists_formula {c : E} (h : IsRational c) : ∃ φ : Formula, c = φ.toPoint :=
  h.imp fun _ h => (theUnique_eq ((h c).1 rfl) fun y hy => ((h y).2 hy).symm).symm

theorem EffectiveMap.exists_formulas {f : α → E → F} (h : EffectiveMap f) :
    ∃ φ : α → Formula, TuringComputable φ ∧ ∀ a, f a = (φ a).toMap :=
  h.imp fun _ h => ⟨h.1, fun a => Formula.eq_toMap (h.2 a)⟩

/-! ## Search -/

/-- **Exhaustive search.** The unknown `b` is usually a tuple of formulas, read with `toSet`, `toMap` and `toPoint`. -/
theorem search [Listable β] (P : α → β → Prop) (test : IsDecidable {p : α × β | P p.1 p.2}) (ex : ∀ a, ∃ b, P a b) :
    ∃ b : α → β, TuringComputable b ∧ ∀ a, P a (b a) := test.exists_computable ex

/-- Exhaustive search for one map. -/
theorem search_map (P : α → (E → F) → Prop) (test : IsDecidable {p : α × Formula | P p.1 (Formula.toMap p.2)})
    (ex : ∀ a, ∃ f, IsSemilinearMap f ∧ P a f) : ∃ f : α → E → F, EffectiveMap f ∧ ∀ a, P a (f a) := by
  obtain ⟨φ, hφ, h⟩ := search (fun a (φ : Formula) => P a φ.toMap) test fun a => by
    obtain ⟨f, hf, h⟩ := ex a
    obtain ⟨φ, rfl⟩ := hf.exists_formula
    exact ⟨φ, h⟩
  exact ⟨_, by semilinear, h⟩

/-! ## Words in maps -/

/-- Finitely many semilinear maps form an effective family. -/
theorem EffectiveMap.of_finite [Finite β] {f : β → E → F} (h : ∀ b, IsSemilinearMap (f b)) : EffectiveMap f := by
  choose φ h using h
  exact ⟨fun b => φ b, by computable, h⟩

/-- The composition of a computable list of maps. -/
theorem EffectiveMap.foldr {f : β → E → E} (h : EffectiveMap f) {l : α → List β} (hl : TuringComputable l) :
    EffectiveMap fun a x => (l a).foldr f x := by
  obtain ⟨step, hstep, eq⟩ :=
    EffectiveMap.exists_formulas (f := fun (p : β × Formula) (x : E) => f p.1 (Formula.toMap p.2 x)) (by semilinear)
  obtain ⟨start, e⟩ := IsSemilinearMap.exists_formula (f := fun x : E => x) (by semilinear)
  have names (l : List β) (x : E) : l.foldr f x = Formula.toMap (l.foldr (fun b φ => step (b, φ)) start) x := by
    induction l with
    | nil => exact congrFun e x
    | cons b l ih => rw [List.foldr_cons, List.foldr_cons, ← eq, ih]
  simp only [names]
  semilinear

/-- The product of a computable list of permutations. -/
theorem EffectiveMap.list_prod {f : β → Equiv.Perm E} (h : EffectiveMap fun b => ⇑(f b)) {l : α → List β}
    (hl : TuringComputable l) : EffectiveMap fun a => ⇑((l a).map f).prod := by
  have (l : List β) : ⇑(l.map f).prod = fun x => l.foldr (fun b => ⇑(f b)) x := by
    induction l with
    | nil => rfl
    | cons b l ih => exact funext fun x => congrArg (f b) (congrFun ih x)
  simpa only [this] using h.foldr hl

end FourSphere
