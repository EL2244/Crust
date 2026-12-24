import Lueck.Betti.Complex

/-!
# The Betti numbers of the covers

A 3-cycle is a combination of whole pairs of pants in which the cuffs cancel, that is, a linear relation between the
equations. This gives the third Betti number. The 1-cocycles are counted as in a graph, and the second Betti number
follows by counting simplices.
-/

noncomputable section

open Module

namespace Lueck.System

open Vertex

variable {S Q : Type} [Finite S] [Group Q] (A : System S) (k : Type) [Field k] (φ : FreeGroup S →* Q)

/-- The simplices of the cover with sheets `Q`. -/
abbrev cover : DeltaSet := ordered (A.labels.map φ).cover (height ∘ Prod.snd)

/-! ## Cycles of dimension 3 -/

/-- Where the pants of an equation on a given sheet lie in the cover. -/
@[simp] def placeOn (x : Q × A.Equation) : Pants.Point → Q × A.Vertex
  | .inl y => (x.1, .inner x.2 y)
  | .inr (i, j) => ((A.terms φ x i).1, .outer (A.terms φ x i).2 j)

theorem lift_tetrahedron (g : Q) (ρ : A.Equation) (σ : Pants.Cell) (l : Fin 4) :
    ((A.labels.map φ).lift g (A.tetrahedron (ρ, σ))).1 l = A.placeOn φ (g, ρ) (Pants.vertices σ l) := by
  rw [Cocycle.lift_apply, Cocycle.map_label, label_eq ((A.tetrahedron (ρ, σ)).2.1.monotone l.zero_le)]
  rcases h : Pants.vertices σ l with _ | ⟨i, j⟩
  · simp [tetrahedron, h, step, not_isFar_inner]
  obtain ⟨_, first | first⟩ := Pants.eq_of_touches_cuff σ l i j h 0
  · simpa [first] using Pants.isLeft_vertices σ
  · simp [tetrahedron, h, first, step, IsFar, height, Vertex.letter, terms]

/-- The faces of the tetrahedra of the cover. -/
abbrev pantsFaces (x : (Q × A.Equation) × Pants.Cell) (i : Fin 4) : Fin 3 → Q × A.Vertex :=
  A.placeOn φ x.1 ∘ Pants.vertices x.2 ∘ i.succAbove

variable [Fintype Q] {A k φ}

/-- A combination of pairs of pants is a cycle if and only if it is a relation between the equations. -/
theorem mul_sign_mem_cyclesOf {y : Q × A.Equation → k} :
    (fun x => y x.1 * Pants.sign x.2) ∈ cyclesOf k (A.pantsFaces φ) ↔ y ∈ cyclesOf k (A.terms φ) := by
  -- The fluxes through the hollow tetrahedra are arbitrary.
  have onto : Function.Surjective fun (c : (Fin 3 → Q × A.Vertex) → k) (z : Q × A.Name) =>
      flux c fun j => (z.1, outer z.2 j) :=
    fun Φ => ⟨fun τ => match τ 0 with | (g, outer v j) => if j = 1 then Φ (g, v) else 0 | _ => 0, by simp [flux_eq]⟩
  rw [mem_cyclesOf, mem_cyclesOf, onto.forall]
  refine forall_congr' fun c => Eq.congr_left ((Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun x _ => ?_))
  simp only [mul_assoc, ← Finset.mul_sum]
  exact congrArg _ (Pants.sum_flux fun τ => c (A.placeOn φ x ∘ τ))

/-- The part of a 3-cycle in one pair of pants has its boundary on the cuffs, since different pairs share no other
triangles. -/
theorem isRelativeCycle {f : (Q × A.Equation) × Pants.Cell → k} (h : f ∈ cyclesOf k (A.pantsFaces φ))
    (x : Q × A.Equation) : Pants.IsRelativeCycle fun σ => f (x, σ) := by
  classical
  intro c hc
  let shadow : Q × A.Vertex → Pants.Inner ⊕ Fin 4
    | (_, .inner _ y) => .inl y
    | (_, outer _ j) => .inr j
    | _ => .inr 0
  let extension (τ : Fin 3 → Q × A.Vertex) := if ∃ y, τ 0 = (x.1, .inner x.2 y) then c (shadow ∘ τ) else 0
  have restrict (x' τ) : extension (A.placeOn φ x' ∘ τ) = if x' = x then c (Pants.shadow ∘ τ) else 0 := by
    have : shadow ∘ A.placeOn φ x' = Pants.shadow := funext fun | .inl _ | .inr _ => rfl
    cases h : τ 0 <;> simp [extension, ← Function.comp_assoc, this, h, Prod.ext_iff, hc, Pants.shadow]
  have zero := mem_cyclesOf.1 h extension
  rw [Fintype.sum_prod_type] at zero
  simpa [restrict, flux, Function.comp_assoc, -Fintype.sum_sum_type] using zero

variable (A k φ)

/-- **The 3-cycles are the relations between the equations.** -/
theorem finrank_cycles_three : finrank k (cyclesOf k ((A.cover φ).faces 2)) = finrank k (cyclesOf k (A.terms φ)) := by
  let tetrahedra : (Q × A.Equation) × Pants.Cell ≃ (A.cover φ).Simplex 3 := (Equiv.prodAssoc ..).trans <|
    .trans (.prodCongr (.refl Q) (.ofBijective _ A.bijective_tetrahedron)) (Cocycle.liftEquiv _)
  rw [finrank_cyclesOf_congr k ((A.cover φ).faces 2) (t' := A.pantsFaces φ) tetrahedra Subtype.val_injective
    fun _ _ => funext fun _ => (A.lift_tetrahedron φ ..).symm]
  exact LinearEquiv.finrank_eq
    { toFun f := ⟨fun x => f.1 (x, .inl 0), mul_sign_mem_cyclesOf.1 <| by
        simp only [← (isRelativeCycle f.2 _).eq_mul_sign]; exact f.2⟩
      invFun y := ⟨_, mul_sign_mem_cyclesOf.2 y.2⟩
      left_inv f := Subtype.ext (funext fun x => ((isRelativeCycle f.2 x.1).eq_mul_sign x.2).symm)
      right_inv y := by simp [Pants.sign]
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }

/-! ## Cocycles of dimension 1 -/

section

variable {A k} {u v w : A.Vertex}

omit [Fintype Q]

/-- The edge from `u` up to `v` that starts on the sheet `g`. -/
def edge (g : Q) (u v : A.Vertex) (h : u.height < v.height) : (A.cover φ).Simplex 1 :=
  Cocycle.lift _ g ⟨![u, v], by simpa [Fin.strictMono_iff_lt_succ],
    spans_iff.2 ((isFace_pair h).mono (by simp [Set.insert_subset_iff]))⟩

theorem add_edge {c : (A.cover φ).Simplex 1 → k} (hc : c ∈ cocycles k ((A.cover φ).faces 1)) (g : Q)
    (h : u.height < v.height) (h' : v.height < w.height) (face : A.IsFace {u, v, w}) :
    c (edge φ (g * φ (A.labels.label u v)) v w h') + c (edge φ g u v h) = c (edge φ g u w (h.trans h')) := by
  convert mem_cocycles_three.1 hc (Cocycle.lift _ g ⟨![u, v, w], by simp [Fin.strictMono_iff_lt_succ, h, h'],
    spans_iff.2 (face.mono (by simp [Set.insert_subset_iff]))⟩) <;> refine Subtype.ext (funext fun i => ?_) <;>
    fin_cases i <;> simp [edge, Fin.succAbove, mul_assoc, ← A.labels.mul_label (spans_iff.2 face)]

/-- Give each edge the difference of a `potential` between its ends, and add `jump g s` if it has the letter `s` and
starts on the sheet `g`. This function on the edges is a cocycle. -/
theorem potential_mem_cocycles (potential : Q × A.Vertex → k) (jump : Q → S → k) :
    (fun σ => potential (σ.1 1) - potential (σ.1 0) + (step (σ.1 0).2 (σ.1 1).2).elim 0 (jump (σ.1 0).1)) ∈
      cocycles k ((A.cover φ).faces 1) := by
  refine mem_cocycles_three.2 fun τ => ?_
  obtain ⟨g, σ, rfl⟩ := Cocycle.exists_lift _ τ
  have first : (σ.1 0).height < (σ.1 1).height := σ.2.1 (by decide)
  have second : (σ.1 1).height < (σ.1 2).height := σ.2.1 (by decide)
  have same := (spans_iff.1 σ.2.2).letter_eq _ ⟨0, rfl⟩ _ ⟨1, rfl⟩ _ ⟨2, rfl⟩
  obtain ⟨h, h'⟩ | ⟨h, h'⟩ : step (σ.1 0) (σ.1 1) = none ∧ step (σ.1 1) (σ.1 2) = step (σ.1 0) (σ.1 2) ∨
      step (σ.1 1) (σ.1 2) = none ∧ step (σ.1 0) (σ.1 1) = step (σ.1 0) (σ.1 2) := by
    grind [step, letter_eq_none]
  all_goals simp [Fin.succAbove, label_eq first.le, h, h']; ring

end

/-- **A 1-cocycle takes arbitrary values** on the lifts of the edges at the origin and of one edge for each letter, and
is determined by them. -/
theorem finrank_cocycles_one :
    finrank k (cocycles k ((A.cover φ).faces 1)) = Nat.card Q * Nat.card ({v : A.Vertex // v ≠ origin} ⊕ S) := by
  classical
  let basic : Q × ({v : A.Vertex // v ≠ origin} ⊕ S) → (A.cover φ).Simplex 1
    | (g, .inl v) => edge φ g origin v (height_pos v.2)
    | (g, .inr s) => edge φ g (start s) finish (by simp [height])
  let restrict := LinearMap.funLeft k k basic ∘ₗ (cocycles k ((A.cover φ).faces 1)).subtype
  suffices h : Function.Bijective restrict by
    have := Fintype.ofFinite ({v : A.Vertex // v ≠ origin} ⊕ S)
    rw [(LinearEquiv.ofBijective _ h).finrank_eq, finrank_pi, ← Nat.card_eq_fintype_card, Nat.card_prod]
  refine ⟨(injective_iff_map_eq_zero _).2 fun c zero => ?_, fun b => ?_⟩
  · have edges : ∀ u v h g, c.1 (edge φ g u v h) = 0 := by
      refine edge_induction (fun v h g => congrFun zero (g, .inl ⟨v, ne_of_apply_ne _ h.ne'⟩))
        (fun s _ g => congrFun zero (g, .inr s)) fun {u v w} h h' face first => ?_
      simp only [← add_edge φ c.2 _ h h' face, first, add_zero]
      exact (mul_right_surjective _).forall
    ext τ
    obtain ⟨g, σ, rfl⟩ := Cocycle.exists_lift _ τ
    refine .trans (congrArg (fun σ => c.1 (Cocycle.lift _ g σ)) ?_) (edges (σ.1 0) (σ.1 1) (σ.2.1 (by decide)) g)
    exact Subtype.ext (FinVec.etaExpand_eq σ.1).symm
  · let potential (x : Q × A.Vertex) := if h : x.2 = origin then 0 else b (x.1, .inl ⟨x.2, h⟩)
    refine ⟨⟨_, potential_mem_cocycles φ potential fun g s =>
      b (g, .inr s) - (potential (g * φ (.of s), finish) - potential (g, start s))⟩, ?_⟩
    ext ⟨g, v | s⟩
    · simp [restrict, basic, edge, A.presents.tree, potential, v.2, step, Vertex.letter]
    · simp [restrict, basic, edge, label_start, step, Vertex.letter, IsFar, height]

/-! ## The count -/

/-- The second and third Betti numbers of a cover differ from the number of independent solutions by fixed multiples of
the number of sheets. -/
theorem exists_betti_eq {i : ℕ} (hi : i ∈ [2, 3]) : ∃ χ : ℤ, ∀ (Q : Type) [Group Q] [Fintype Q] (φ : FreeGroup S →* Q),
    (A.cover φ).betti k i = finrank k (cocycles k (A.terms φ)) + χ * Nat.card Q := by
  let count (n : ℕ) : ℤ := Nat.card ((ordered A.complex height).Simplex n)
  obtain rfl | rfl : i = 2 ∨ i = 3 := by simpa using hi
  · refine ⟨Nat.card A.Equation - Nat.card A.Name + Nat.card ({v : A.Vertex // v ≠ origin} ⊕ S) - count 1 + count 2 -
      count 3, fun Q _ _ φ => ?_⟩
    rw [(A.cover φ).betti_eq_cycles k 1, finrank_cycles_three, finrank_cyclesOf, finrank_cyclesOf, finrank_cocycles_one,
      Cocycle.card_cover, Cocycle.card_cover, Cocycle.card_cover]
    simp only [Nat.card_prod, Nat.cast_mul, count]
    ring
  · refine ⟨Nat.card A.Equation - Nat.card A.Name, fun Q _ _ φ => ?_⟩
    have : IsEmpty ((A.cover φ).Simplex 4) := (Cocycle.liftEquiv _).symm.isEmpty
    rw [(A.cover φ).betti_eq_cycles k 2, finrank_cycles_three, finrank_cyclesOf,
      finrank_zero_of_subsingleton (M := cyclesOf k ((A.cover φ).faces 3)),
      Nat.card_of_isEmpty (α := (A.cover φ).Simplex 4)]
    push_cast [Nat.card_prod]
    ring

end Lueck.System
