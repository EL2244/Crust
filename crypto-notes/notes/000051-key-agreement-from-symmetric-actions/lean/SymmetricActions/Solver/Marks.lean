import SymmetricActions.Solver.Refinement
import SymmetricActions.Classes.Stable

/-! # Marks, guessed and free

The classical part of the solver. It knows which tuples of `x` have the color of which tuples of `x'`, and it has a list of
the symmetries of `x` that move few points. It marks a set of points of `x` together with a set of points of `x'`, and
remembers only which pairs of points the marks still allow. Between guesses it makes every mark that needs no guess
(Section 13.3, and case (2) of Proposition 14.8). -/

noncomputable section
namespace SymmetricActions.Solver
open Equiv Finset

variable {n k : ℕ}

/-! ## The algorithm -/

/-- Says whether a tuple of the first object and a tuple of the second have the same color. -/
abbrev Comparison (n k : ℕ) : Type := (Fin k → Fin n) → (Fin k → Fin n) → Bool

/-- A set of points of the first object, and its supposed image. -/
abbrev Mark (n : ℕ) : Type := Finset (Fin n) × Finset (Fin n)

/-- The pairs that are still allowed after one more mark. -/
def mark (allowed : Claim n) (m : Mark n) : Claim n := {z ∈ allowed | z.2 ∈ m.2 ↔ z.1 ∈ m.1}

section
variable (same : Comparison n k) (symmetries : Finset (Perm (Fin n))) (allowed : Claim n)

/-- The small partial maps that keep the marks and the colors. -/
def table : Finset (Claim n) :=
  {ρ ∈ univ.image (fun ρ : {ρ : Claim n // #ρ ≤ k} => ρ.1) |
    ρ ⊆ allowed ∧ ∀ u v : Fin k → Fin n, (∀ i, (u i, v i) ∈ ρ) → same u v = true}

/-- The possible images of each point, after refinement. -/
def candidates : Claim n := extensions (refinement k (table same allowed)) ∅

/-- It is new, and safe, to send `z.1` to `z.2`: whichever point really goes to `z.2`, a symmetry that keeps the marks
takes `z.1` to that point. -/
def IsFree (z : Fin n × Fin n) : Prop :=
  mark allowed ({z.1}, {z.2}) ≠ allowed ∧
    ∀ b, (b, z.2) ∈ candidates same allowed → ∃ g ∈ symmetries, g z.1 = b ∧ ∀ y ∈ allowed, (g y.1, y.2) ∈ allowed

/-- Makes one free mark, if there is one. -/
def markFreely : Claim n := (first (IsFree same symmetries allowed)).elim allowed fun z => mark allowed ({z.1}, {z.2})

/-- Makes free marks until there is none left. -/
def settle : Claim n := (markFreely same symmetries)^[#allowed] allowed

/-- Makes the guessed marks in order, and settles after each. -/
def follow (guessed : List (Mark n)) : Claim n := guessed.foldl (fun now m => settle same symmetries (mark now m)) allowed

theorem not_isFree_settle (z : Fin n × Fin n) : ¬IsFree same symmetries (settle same symmetries allowed) z := by
  have rests : markFreely same symmetries (settle same symmetries allowed) = settle same symmetries allowed :=
    iterate_rests_of_subset (f := markFreely same symmetries) (fun s => by
      unfold markFreely
      cases first (IsFree same symmetries s)
      exacts [Subset.refl _, filter_subset _ _]) allowed
  rcases first_cases (IsFree same symmetries (settle same symmetries allowed)) with ⟨-, none⟩ | ⟨y, eq, free⟩
  · exact none z
  · rw [markFreely, eq] at rests
    exact absurd rests free.1

end

/-! ## What it is given -/

/-- Correct inputs for the classical part. The colors of the tuples are invariant: every solution preserves them. -/
structure Input (n k : ℕ) (Color : Type) where
  pos : 0 < k
  /-- The symmetries of `x`. -/
  K : Subgroup (Perm (Fin n))
  /-- One solution. The others are `solution * g` with `g ∈ K`. -/
  solution : Perm (Fin n)
  color : (Fin k → Fin n) → Color
  same : Comparison n k
  same_iff : ∀ g ∈ K, ∀ u v, same u (fun i => (solution * g) (v i)) = true ↔ color v = color u
  symmetries : Finset (Perm (Fin n))
  symmetries_mem : ∀ g ∈ symmetries, g ∈ K
  mem_symmetries : ∀ g ∈ K, #g.support ≤ k → g ∈ symmetries

/-- The pairs that are allowed when each of these sets has been marked together with its image under `h`. -/
def allowedBy (h : Perm (Fin n)) (marks : List (Finset (Fin n))) : Finset (Fin n × Fin n) :=
  {z | ∀ M ∈ marks, h⁻¹ z.2 ∈ M ↔ z.1 ∈ M}

variable {Color : Type} (I : Input n k Color) {marks : List (Finset (Fin n))} {g h : Perm (Fin n)}

theorem mem_allowedBy {p q : Fin n} : (p, h q) ∈ allowedBy h marks ↔ ∀ M ∈ marks, q ∈ M ↔ p ∈ M := by simp [allowedBy]

theorem mark_allowedBy (M : Finset (Fin n)) : mark (allowedBy h marks) (M, M.image h) = allowedBy h (M :: marks) := by
  ext ⟨p, q⟩
  obtain ⟨q, rfl⟩ := h.surjective q
  simp only [mark, mem_filter, mem_allowedBy, h.injective.mem_finset_image, List.forall_mem_cons, and_comm]

namespace Input

/-- The small partial maps of the first object to itself that keep the marks and the colors. -/
def Keeps (marks : List (Finset (Fin n))) : PartialMaps n := fun F σ =>
  #F ≤ k ∧ (∀ M ∈ marks, ∀ p ∈ F, σ p ∈ M ↔ p ∈ M) ∧ ∀ u, (∀ i, u i ∈ F) → I.color (fun i => σ (u i)) = I.color u

theorem isGroupoid_keeps : IsGroupoid k (I.Keeps marks) where
  card_le h := h.1
  one le := ⟨le, fun _ _ _ _ => .rfl, fun _ _ => rfl⟩
  restrict h sub eq := ⟨(card_le_card sub).trans h.1, fun M hM p hp => eq p hp ▸ h.2.1 M hM p (sub hp), fun u hu => by
    simpa only [eq _ (hu _)] using h.2.2 u fun i => sub (hu i)⟩
  inv {F G σ} h onto := by
    have back (q) (hq : q ∈ G) : σ⁻¹ q ∈ F := onto _ (by simpa using hq)
    refine ⟨le_trans ?_ h.1, fun M hM q hq => by simpa using (h.2.1 M hM _ (back q hq)).symm,
      fun u hu => by simpa using (h.2.2 _ fun i => back _ (hu i)).symm⟩
    exact card_le_card_of_injOn _ back σ⁻¹.injective.injOn
  mul h h' into := ⟨h.1, fun M hM p hp => (h'.2.1 M hM _ (into p hp)).trans (h.2.1 M hM p hp),
    fun u hu => (h'.2.2 _ fun i => into _ (hu i)).trans (h.2.2 u hu)⟩

theorem view_table (hg : g ∈ I.K) :
    view (I.solution * g) (table I.same (allowedBy (I.solution * g) marks)) = I.Keeps marks := by
  have same := I.same_iff g hg
  generalize I.solution * g = h at same
  ext F σ
  refine mem_filter.trans (and_congr (by simp [card_agrees]) (and_congr ?_ ⟨fun all u hu => ?_, fun all u v huv => ?_⟩))
  · simp only [agrees, image_subset_iff, Perm.mul_apply, mem_allowedBy]
    exact ⟨fun all M hM p hp => all p hp M hM, fun all p hp M hM => all M hM p hp⟩
  · exact (same _ _).1 (all _ _ fun i => mem_agrees.2 ⟨hu i, rfl⟩)
  · obtain rfl : (fun i => h (σ (u i))) = v := funext fun i => (mem_agrees.1 (huv i)).2
    exact (same _ _).2 (all u fun i => (mem_agrees.1 (huv i)).1)

theorem exists_refined (hg : g ∈ I.K) (marks : List (Finset (Fin n))) : ∃ L : LocalSymmetries (Fin n) k,
    IsCoarsest (I.Keeps marks) L ∧ IsGroupoid k L.Holds ∧
      L.Holds = view (I.solution * g) (refinement k (table I.same (allowedBy (I.solution * g) marks))) := by
  have groupoid := I.isGroupoid_keeps (marks := marks)
  rw [← I.view_table hg] at groupoid ⊢
  exact exists_isCoarsest groupoid

/-- The local symmetries that the solver sees after these marks. -/
def refined (marks : List (Finset (Fin n))) : LocalSymmetries (Fin n) k := (I.exists_refined I.K.one_mem marks).choose

theorem isCoarsest_refined : IsCoarsest (I.Keeps marks) (I.refined marks) :=
  (I.exists_refined I.K.one_mem marks).choose_spec.1

theorem respects_refined {some : List (Finset (Fin n))} (sub : some ⊆ marks) : (I.refined marks).Respects some :=
  fun F σ holds M hM => (I.isCoarsest_refined.sound F σ holds).2.1 M (sub hM)

/-- More marks leave fewer local symmetries. -/
theorem refined_anti {more : List (Finset (Fin n))} (sub : marks ⊆ more) :
    ∀ F σ, (I.refined more).Holds F σ → (I.refined marks).Holds F σ :=
  I.isCoarsest_refined.complete _ fun F σ holds =>
    let ⟨small, _, colors⟩ := I.isCoarsest_refined.sound F σ holds
    ⟨small, I.respects_refined sub F σ holds, colors⟩

/-- The candidates for a point are the images of its class under any solution that agrees with the marks. -/
theorem candidates_eq (hg : g ∈ I.K) : PairsClasses (candidates I.same (allowedBy (I.solution * g) marks)) ∧
    ∀ p q, (p, (I.solution * g) q) ∈ candidates I.same (allowedBy (I.solution * g) marks) ↔
      q ∈ (I.refined marks).classOf p := by
  obtain ⟨L, coarsest, groupoid, eq⟩ := I.exists_refined hg marks
  have unique (F σ) : (I.refined marks).Holds F σ ↔ L.Holds F σ :=
    ⟨coarsest.complete _ I.isCoarsest_refined.sound F σ, I.isCoarsest_refined.complete _ coarsest.sound F σ⟩
  rw [candidates, ← show agrees (I.solution * g * 1) ∅ = ∅ from image_empty _]
  refine ⟨pairsClasses_extensions (eq ▸ groupoid), fun p q => ?_⟩
  rw [mem_extensions, ← eq]
  simp [LocalSymmetries.classOf, unique, and_comm]

/-! ## Free marks -/

/-- After a free mark, some solution still agrees with all the marks. -/
theorem exists_of_isFree (hg : g ∈ I.K) {z : Fin n × Fin n}
    (free : IsFree I.same I.symmetries (allowedBy (I.solution * g) marks) z) :
    ∃ g' ∈ I.K, mark (allowedBy (I.solution * g) marks) ({z.1}, {z.2}) = allowedBy (I.solution * g') ({z.1} :: marks) := by
  obtain ⟨a, b⟩ := z
  obtain ⟨b, rfl⟩ := (I.solution * g).surjective b
  obtain ⟨s, hs, sends, keeps⟩ := free.2 b (((I.candidates_eq hg).2 b b).2 (LocalSymmetries.self_mem_classOf I.pos))
  obtain rfl : s a = b := sends
  have unchanged : allowedBy (I.solution * g) marks = allowedBy (I.solution * (g * s)) marks := by
    ext ⟨p, q⟩
    obtain ⟨q, rfl⟩ := (I.solution * (g * s)).surjective q
    have := mem_allowedBy.1 (keeps (q, (I.solution * g) q) (mem_allowedBy.2 fun _ _ => .rfl))
    exact (mem_allowedBy (h := I.solution * g) (q := s q)).trans
      ((forall₂_congr fun M hM => by rw [this M hM]).trans mem_allowedBy.symm)
  exact ⟨g * s, I.K.mul_mem hg (I.symmetries_mem s hs), by rw [← mark_allowedBy, unchanged, image_singleton]; rfl⟩

/-- The solver overlooks no free mark. -/
theorem exists_isFree (hg : g ∈ I.K) (free : (I.refined marks).HasFreeMark I.K marks) :
    ∃ z, IsFree I.same I.symmetries (allowedBy (I.solution * g) marks) z := by
  obtain ⟨a, large, transitive⟩ := free
  refine ⟨(a, (I.solution * g) a), fun eq => ?_, fun b hb => ?_⟩
  · obtain ⟨_, hb, ne⟩ := exists_mem_ne large a
    obtain ⟨s, -, rfl, -, keeps⟩ := transitive _ hb
    have allowed : (a, (I.solution * g) (s a)) ∈ allowedBy (I.solution * g) marks :=
      mem_allowedBy.2 fun M hM => keeps M hM a
    rw [← eq] at allowed
    exact ne (by simpa using (mem_filter.1 allowed).2)
  · rw [LocalSymmetries.classOf_eq (((I.candidates_eq hg).2 b a).1 hb)] at transitive
    obtain ⟨s, hs, sends, small, keeps⟩ := transitive b (LocalSymmetries.self_mem_classOf I.pos)
    refine ⟨s, I.mem_symmetries s hs small, sends, fun y hy => ?_⟩
    simp only [allowedBy, mem_filter, mem_univ, true_and] at hy ⊢
    exact fun M hM => (hy M hM).trans (keeps M hM _).symm

end Input
end SymmetricActions.Solver
