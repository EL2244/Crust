import MirrorTheory.Systems.Glued
import Shared.Algebra.Graphs.Cycles
/-!
# From equations to rigid sets (Section 2.1)

One value determines all the others in its component, so the solutions of a system are the throws of any one solution, with
each component translated as a whole. Counting solutions is therefore computing a probability, which is equation (2.1).
-/
noncomputable section
open Finset
open Fintype (card)

namespace MirrorTheory
variable {G V E ι : Type}

@[simp] theorem Glued.mem_points [Fintype V] [DecidableEq ι] {X : Glued G V ι} {a : V} {j : ι} :
    a ∈ X.points j ↔ X.part a = j := by simp [Glued.points]

theorem Glued.sum_card_points [Fintype V] [Fintype ι] [DecidableEq ι] (X : Glued G V ι) : ∑ j, #(X.points j) = card V :=
  (card_eq_sum_card_fiberwise fun _ _ => mem_univ _).symm

namespace System
variable (S : System G V E)

section Components
variable [Fintype V]

@[simp] theorem mem_component {a b : V} : b ∈ S.component a ↔ S.toSimpleGraph.Reachable a b := by
  simp [component, SimpleGraph.reachable_comm (u := b)]

theorem mem_components {A : Finset V} : A ∈ S.components ↔ ∃ a, S.component a = A := by simp [components]

theorem sum_card_components : ∑ A ∈ S.components, #A = card V := by
  classical
  have : S.components = (Finpartition.ofSetoid S.toSimpleGraph.reachableSetoid).parts :=
    image_congr fun a _ => Finset.ext fun b => by simp only [mem_component, mem_filter_univ]; rfl
  rw [this, Finpartition.sum_card_parts, card_univ]

theorem card_le_maxSize {A : Finset V} (hA : A ∈ S.components) : #A ≤ S.maxSize := le_sup (f := (#·)) hA

end Components

variable [Group G]

/-- On each component, two solutions differ by a translation. -/
theorem ratio_eq {P Q : V → G} (hP : S.IsSolution P) (hQ : S.IsSolution Q) {a b : V} (h : S.toSimpleGraph.Reachable a b) :
    P a * (Q a)⁻¹ = P b * (Q b)⁻¹ :=
  S.apply_eq_of_reachable (f := fun a => P a * (Q a)⁻¹) (fun i => by rw [hP i, hQ i]; simp [mul_assoc]) h

/-- An acyclic system has a solution. A tuple is determined by the constants that it satisfies together with one value in each
component, and in a forest these are as many as the unknowns, so all constants occur. -/
theorem exists_solution [Fintype G] [Fintype V] [Fintype E] (acyclic : S.IsAcyclic) : ∃ P, S.IsSolution P := by
  classical
  choose root hroot using S.toSimpleGraph.connectedComponentMk_surjective
  let const (P : V → G) (i : E) : G := (P (S.head i))⁻¹ * P (S.tail i)
  have solves {P : V → G} {c : E → G} (h : const P = c) : (⟨S.toMultigraph, c⟩ : System G V E).IsSolution P :=
    fun i => by simp [Holds, ← h, const]
  have injective : Function.Injective fun P => (const P, P ∘ root) := fun P Q h => funext fun a => by
    obtain ⟨same, roots⟩ := Prod.mk.inj h
    rw [← mul_inv_eq_one, ratio_eq _ (solves same) (solves rfl) (SimpleGraph.ConnectedComponent.eq.1 (hroot _).symm),
      mul_inv_eq_one]
    exact congrFun roots _
  have bijective := (Fintype.bijective_iff_injective_and_card _).2
    ⟨injective, by simp [← Multigraph.isAcyclic_iff_card.1 acyclic, pow_add]⟩
  obtain ⟨P, hP⟩ := bijective.2 (S.const, 1)
  exact ⟨P, solves (Prod.mk.inj hP).1⟩

end System

variable [Group G]

/-- The rigid sets of `X` are the components of `S`, in the positions that some solution gives them. -/
structure Glued.Describes (X : Glued G V ι) (S : System G V E) : Prop where
  onto : X.part.Surjective
  part_eq_iff : ∀ a b, X.part a = X.part b ↔ S.toSimpleGraph.Reachable a b
  solution : S.IsSolution X.offset

theorem System.IsSolution.exists_describes [Fintype V] {S : System G V E} {P : V → G} (hP : S.IsSolution P) :
    ∃ (k : ℕ) (X : Glued G V (Fin k)), X.Describes S ∧ X.offset = P :=
  ⟨_, ⟨Fintype.equivFin _ ∘ S.toSimpleGraph.connectedComponentMk, P⟩,
    ⟨(Equiv.surjective _).comp SimpleGraph.connectedComponentMk_surjective,
      fun _ _ => (Equiv.injective _).eq_iff.trans SimpleGraph.ConnectedComponent.eq, hP⟩, rfl⟩

theorem System.exists_describes [Fintype G] [Fintype V] [Fintype E] (S : System G V E) (acyclic : S.IsAcyclic) :
    ∃ (k : ℕ) (X : Glued G V (Fin k)), X.Describes S :=
  let ⟨_, hP⟩ := S.exists_solution acyclic
  let ⟨k, X, h, _⟩ := hP.exists_describes
  ⟨k, X, h⟩

namespace Glued.Describes
variable {X : Glued G V ι} {S : System G V E}

/-- It is enough that every equation stays inside one set, and that every set is connected to a root. -/
theorem of_edges (root : ι → V) (part_root : ∀ j, X.part (root j) = j) (inside : ∀ i, X.part (S.tail i) = X.part (S.head i))
    (connected : ∀ a, S.toSimpleGraph.Reachable a (root (X.part a))) (solution : S.IsSolution X.offset) : X.Describes S :=
  ⟨fun j => ⟨_, part_root j⟩,
    fun a b => ⟨fun h => (connected a).trans (h ▸ (connected b).symm), S.apply_eq_of_reachable inside⟩, solution⟩

variable (h : X.Describes S)
include h

/-- The solutions are the throws. -/
theorem isSolution_iff {P : V → G} : S.IsSolution P ↔ ∃ g, X.throw g = P := by
  constructor
  · intro hP
    choose root hroot using h.onto
    refine ⟨fun j => P (root j) * (X.offset (root j))⁻¹, funext fun a => ?_⟩
    simp [Glued.throw, S.ratio_eq hP h.solution ((h.part_eq_iff _ a).1 (hroot _))]
  · rintro ⟨g, rfl⟩ i
    rw [System.Holds, Glued.throw, Glued.throw, h.solution i, (h.part_eq_iff _ _).2 (S.reachable_tail_head i), mul_assoc]

theorem identifies {a b : V} (part : X.part a = X.part b) (offset : X.offset a = X.offset b) : S.Identifies a b := fun P hP => by
  obtain ⟨g, rfl⟩ := h.isSolution_iff.1 hP
  rw [Glued.throw, Glued.throw, part, offset]

theorem nonDegenerate (hS : S.NonDegenerate) : X.NonDegenerate := fun a b part offset =>
  by_contra fun ne => hS a b ne (h.identifies part offset)

theorem nonDegenerate_iff [Nontrivial G] : S.NonDegenerate ↔ X.NonDegenerate := by
  classical
  refine ⟨h.nonDegenerate, fun hX a b ne same => ne (hX a b (by_contra fun apart => ?_) (same _ h.solution))⟩
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have := same _ (h.isSolution_iff.2 ⟨fun j => if j = X.part b then 1 else g, rfl⟩)
  simp [Glued.throw, apart, same _ h.solution, hg] at this

variable [Fintype V]

omit [Fintype V] in
theorem card_components [Fintype ι] : Nat.card S.toSimpleGraph.ConnectedComponent = card ι := by
  choose root hroot using h.onto
  have bijective : Function.Bijective fun j => S.toSimpleGraph.connectedComponentMk (root j) :=
    ⟨fun i j e => by simpa only [hroot] using (h.part_eq_iff _ _).2 (SimpleGraph.ConnectedComponent.eq.1 e),
      SimpleGraph.ConnectedComponent.ind fun a =>
        ⟨X.part a, SimpleGraph.ConnectedComponent.eq.2 ((h.part_eq_iff _ _).1 (hroot _))⟩⟩
  rw [← Nat.card_eq_of_bijective _ bijective, Nat.card_eq_fintype_card]

theorem isAcyclic_iff [Fintype E] [Fintype ι] : S.IsAcyclic ↔ card E + card ι = card V := by
  rw [Multigraph.isAcyclic_iff_card, h.card_components]

omit [Fintype V] in
/-- There is one solution for each throw. -/
theorem card_solutions_eq_throws [Fintype G] [Fintype ι] (Q : (V → G) → Prop) :
    Nat.card {P // S.IsSolution P ∧ Q P} = ((unif (ι → G)).pr fun g => Q (X.throw g)) * (card G : ℝ) ^ card ι := by
  classical
  have throws : Nat.card {g // Q (X.throw g)} = Nat.card {P // S.IsSolution P ∧ Q P} := by
    refine Nat.card_congr (.ofBijective (fun g => ⟨X.throw g, h.isSolution_iff.2 ⟨_, rfl⟩, g.2⟩) ⟨fun g g' e => ?_, ?_⟩)
    · exact Subtype.ext (funext (h.onto.forall.2 fun a => mul_right_cancel (congrFun (congrArg Subtype.val e) a)))
    · rintro ⟨P, hP, hQ⟩
      obtain ⟨g, rfl⟩ := h.isSolution_iff.1 hP
      exact ⟨⟨g, hQ⟩, rfl⟩
  have : (0 : ℝ) < card G := Nat.cast_pos.2 Fintype.card_pos
  rw [pr_unif', throws, Nat.card_eq_fintype_card (α := ι → G), Fintype.card_fun, Nat.cast_pow]
  field_simp

/-- **Equation (2.1),** for any condition `Q` on the solutions. -/
theorem card_solutions [Fintype G] [Fintype E] [Fintype ι] (acyclic : S.IsAcyclic) (Q : (V → G) → Prop) :
    Nat.card {P // S.IsSolution P ∧ Q P} =
      ((unif (ι → G)).pr fun g => Q (X.throw g)) * (card G : ℝ) ^ card V / (card G : ℝ) ^ card E := by
  have : (0 : ℝ) < card G := Nat.cast_pos.2 Fintype.card_pos
  rw [h.card_solutions_eq_throws, ← h.isAcyclic_iff.1 acyclic, pow_add]
  field_simp

/-- A lower bound on the probability is a lower bound on the number of solutions. An equation that closes a cycle removes no
solution, so the system need not be acyclic. -/
theorem le_card_solutions [Fintype G] [Fintype E] [Fintype ι] {Q : (V → G) → Prop} {x : ℝ}
    (le : x / (card G : ℝ) ^ card V ≤ (unif (ι → G)).pr fun g => Q (X.throw g)) :
    x / (card G : ℝ) ^ card E ≤ Nat.card {P // S.IsSolution P ∧ Q P} := by
  have pos : (0 : ℝ) < card G := Nat.cast_pos.2 Fintype.card_pos
  have count : card V ≤ card ι + card E := by simpa only [h.card_components, add_comm] using S.card_le_card_add
  rw [h.card_solutions_eq_throws, div_le_iff₀ (pow_pos pos _), mul_assoc, ← pow_add]
  exact ((div_le_iff₀ (pow_pos pos _)).1 le).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (Nat.one_le_cast.2 Fintype.card_pos) count) (Law.pr_nonneg _ _))

variable [DecidableEq ι]

theorem component_eq (a : V) : S.component a = X.points (X.part a) := by
  ext b
  rw [S.mem_component, mem_points, eq_comm, h.part_eq_iff]

theorem mem_components {A : Finset V} : A ∈ S.components ↔ ∃ j, X.points j = A := by
  simp only [S.mem_components, h.component_eq, h.onto.exists]

theorem card_le_maxSize (j : ι) : #(X.points j) ≤ S.maxSize := S.card_le_maxSize (h.mem_components.2 ⟨j, rfl⟩)

theorem points_injective : X.points.Injective := fun i j e => by
  obtain ⟨a, rfl⟩ := h.onto i
  exact mem_points.1 (e ▸ mem_points.2 rfl)

theorem sum_nontrivialComponents [Fintype ι] {M : Type} [AddCommMonoid M] (f : Finset V → M) :
    ∑ A ∈ S.nontrivialComponents, f A = ∑ j with 2 ≤ #(X.points j), f (X.points j) := by
  classical
  have : S.components = univ.image X.points := by ext; simp [h.mem_components]
  rw [System.nontrivialComponents, this, sum_filter, sum_filter, sum_image h.points_injective.injOn]

end Glued.Describes

theorem System.exists_glued [Fintype G] [Fintype V] [Fintype E] (S : System G V E) (acyclic : S.IsAcyclic)
    (hS : S.NonDegenerate) :
    ∃ (k : ℕ) (X : Glued G V (Fin k)), X.NonDegenerate ∧ X.part.Surjective ∧ (∀ j, X.points j ∈ S.components) ∧
      S.distinctSolutions = X.noCollision * (card G : ℝ) ^ card V / (card G : ℝ) ^ card E :=
  let ⟨k, X, h⟩ := S.exists_describes acyclic
  ⟨k, X, h.nonDegenerate hS, h.onto, fun j => h.mem_components.2 ⟨j, rfl⟩, h.card_solutions acyclic _⟩

end MirrorTheory
