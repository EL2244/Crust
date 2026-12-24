import SubgroupMembership.Decidable.PathProblem
import SubgroupMembership.Decidable.Saturation

/-!
# The theorem of Kapovich, Weidmann and Myasnikov

The right-angled Artin group of a chordal graph has decidable subgroup membership. The paper cites this, and we prove it
in the language of drawings, without graphs of groups.

To decide whether a path spells a given word, draw that word as well, cut all arrows into single letters, and saturate
(`Saturation.lean`). If this identifies the start of the word with the start of the path, there is such a path. If it does
not, the saturated drawing extends to an action (`Extension.lean`), and the action shows that there is none.
-/

noncomputable section

namespace SubgroupMembership

open Classical Complexity
open FreeGroup (evalWord)
open PresentedGroup (of)

namespace Chordal

variable {V : Type} {Γ : SimpleGraph V}

/-! ## Cutting arrows into letters -/

variable (V) in
/-- The pair `(w, q)` names the point from which the word `w` leads to the point `q` of the given drawing. -/
abbrev Point : Type := List (V × Bool) × ℕ

/-- A letter as a vector. -/
def vector (l : V × Bool) : V → ℤ := Pi.single l.1 (cond l.2 1 (-1))

/-- The arrows that spell a word letter by letter, and end at `q`. -/
def spell (q : ℕ) : List (V × Bool) → Arrows V (Point V)
  | [] => []
  | l :: w => ((l :: w, q), vector l, (w, q)) :: spell q w

/-- Each arrow is replaced by its spelling, whose start is tied to the tail of the arrow. -/
def subdivide (arrows : List (ℕ × List (V × Bool) × ℕ)) : Arrows V (Point V) :=
  arrows.flatMap fun e => (([], e.1), 0, e.2) :: spell e.2.2 e.2.1

theorem contains_subdivide {R} {arrows : List (ℕ × List (V × Bool) × ℕ)} :
    Contains R (subdivide arrows) ↔ ∀ e ∈ arrows, R ([], e.1) 0 e.2 ∧ Contains R (spell e.2.2 e.2.1) := by
  simp only [Contains, subdivide, List.forall_mem_flatMap, List.forall_mem_cons]

theorem Near.isClique {u v : V} (h : Near Γ u v) : Γ.IsClique ({u, v} : Finset V) := by
  rw [Finset.coe_pair, SimpleGraph.isClique_pair]
  exact h.resolve_left

/-! ## Vectors as group elements -/

variable [Fintype V]

variable (Γ) in
/-- The product of the generators, in a fixed order, with the exponents `x`. -/
def power (x : V → ℤ) : ArtinGroup Γ := (Finset.univ.toList.map fun v => of v ^ x v).prod

@[simp] theorem power_zero : power Γ 0 = 1 := by simp [power]

theorem power_vector (l : V × Bool) : power Γ (vector l) = cond l.2 (of l.1) (of l.1)⁻¹ := by
  rw [power, List.prod_map_eq_pow_single l.1 _ fun v ne _ => by simp [vector, ne],
    List.count_eq_one_of_mem (Finset.nodup_toList _) (by simp)]
  obtain ⟨v, _ | _⟩ := l <;> simp [vector]

theorem power_add {C : Finset V} {x y : V → ℤ} (clique : Γ.IsClique C) (hx : Supported C x) (hy : Supported C y) :
    power Γ (x + y) = power Γ x * power Γ y := by
  have commute (u v : V) : Commute ((of u : ArtinGroup Γ) ^ y u) (of v ^ x v) := by
    by_cases hu : u ∈ C
    case neg => simp [hy u hu]
    by_cases hv : v ∈ C
    case neg => simp [hx v hv]
    rcases eq_or_ne u v with rfl | ne
    exacts [.zpow_zpow (.refl _) .., .zpow_zpow (ArtinGroup.commute (clique hu hv ne)) ..]
  unfold power
  induction Finset.univ.toList (α := V) with
  | nil => simp
  | cons u vs ih =>
    have past := Commute.list_prod_right (vs.map fun v => of v ^ x v) _ (List.forall_mem_map.2 fun v _ => commute u v)
    simp only [List.map_cons, List.prod_cons, ih]
    simp only [Pi.add_apply, zpow_add, mul_assoc, past.left_comm]

/-- An extension to all the vertices is an action of the group. -/
theorem Extension.exists_action {Q : Type} {R : Q → (V → ℤ) → Q → Prop} (A : Extension Γ R Finset.univ) :
    ∃ ρ : RightAction (ArtinGroup Γ) A.Ω, ∀ z (l : V × Bool),
      act ρ z (cond l.2 (of l.1) (of l.1)⁻¹) = A.move z (vector l) := by
  have add {u v} (near : Near Γ u v) (j k : ℤ) := A.move_add (Finset.subset_univ _) near.isClique
    (.single (v := u) (by simp) j) (.single (v := v) (by simp) k)
  let π (v : V) : Equiv.Perm A.Ω :=
    { toFun z := A.move z (Pi.single v 1)
      invFun z := A.move z (Pi.single v (-1))
      left_inv z := by simp only [← add (.refl v), ← Pi.single_add]; simp [A.move_zero]
      right_inv z := by simp only [← add (.refl v), ← Pi.single_add]; simp [A.move_zero] }
  refine ⟨ArtinGroup.lift (fun v => .op (π v)) fun u v adj => MulOpposite.unop_injective (Equiv.ext fun z => ?_), ?_⟩
  · exact ((add (.inr adj) 1 1 z).symm.trans (by rw [add_comm])).trans (add (Near.symm (.inr adj)) 1 1 z)
  · rintro z ⟨v, _ | _⟩ <;> simp only [act, Bool.cond_true, Bool.cond_false, map_inv, ArtinGroup.lift_of] <;> rfl

/-! ## Paths and saturation -/

variable {arrows : List (ℕ × List (V × Bool) × ℕ)} {p q : ℕ} {w : List (V × Bool)}

/-- Saturation draws an arrow only where there is a path. This holds for every graph. -/
theorem path_of_identifies (h : Identifies Γ (spell q w ++ subdivide arrows) ([], p) (w, q)) :
    Path (drawingOf of arrows) p (evalWord of w : ArtinGroup Γ) q := by
  let R (a : Point V) (x : V → ℤ) (b : Point V) : Prop := (∃ C : Finset V, Γ.IsClique C ∧ Supported C x) ∧
    Path (drawingOf of arrows) a.2 ((evalWord of a.1)⁻¹ * power Γ x * evalWord of b.1) b.2
  have zero : ∃ C : Finset V, Γ.IsClique C ∧ Supported C 0 := ⟨∅, by simp, .zero⟩
  have sat : IsSaturated Γ R := by
    refine ⟨fun {a x b} ⟨⟨C, clique, hx⟩, path⟩ => ⟨⟨C, clique, hx.neg⟩, ?_⟩,
      fun clique hx hy first second => ⟨⟨_, clique, hx.add hy⟩, ?_⟩⟩
    · have : power Γ (-x) = (power Γ x)⁻¹ := eq_inv_of_mul_eq_one_left (by simp [← power_add clique hx.neg hx])
      simpa [this, mul_assoc] using path.symm
    · simpa [power_add clique hx hy, mul_assoc] using first.2.trans second.2
  have spelled (q w) : Contains R (spell q w) := by
    induction w with
    | nil => exact nofun
    | cons l w ih =>
      exact List.forall_mem_cons.2 ⟨⟨⟨_, (Near.refl l.1).isClique, .single (by simp) _⟩,
        by simpa [power_vector, -Bool.cond_eq_ite] using Path.refl q⟩, ih⟩
  have given : Contains R (subdivide arrows) := contains_subdivide.2 fun e he =>
    ⟨⟨zero, .arrow ⟨e.2.1, he, by simp⟩⟩, spelled _ _⟩
  simpa using (h R sat (fun a => ⟨zero, by simpa using Path.refl a.2⟩) (List.forall_mem_append.2 ⟨spelled q w, given⟩)).2

/-- Over a chordal graph, saturation finds every path. -/
theorem identifies_of_path (chordal : IsChordal Γ) (path : Path (drawingOf of arrows) p (evalWord of w : ArtinGroup Γ) q) :
    Identifies Γ (spell q w ++ subdivide arrows) ([], p) (w, q) := by
  intro R sat refl contains
  obtain ⟨query, given⟩ := List.forall_mem_append.1 contains
  obtain ⟨A⟩ := nonempty_extension chordal sat refl Finset.univ
  obtain ⟨ρ, letter⟩ := A.exists_action
  have same (a b : Point V) : A.place a = A.place b ↔ R a 0 b := by
    simpa only [A.move_zero] using A.move_place (Finset.subset_univ ∅) (by simp) .zero a b
  have spelled {q w} (h : Contains R (spell q w)) : act ρ (A.place (w, q)) (evalWord of w) = A.place ([], q) := by
    induction w with
    | nil => exact act_one
    | cons l w ih =>
      obtain ⟨first, rest⟩ := List.forall_mem_cons.1 h
      have step := (A.move_place (x := vector l) (Finset.subset_univ _) (Near.refl l.1).isClique
        (.single (by simp) _) (l :: w, q) (w, q)).2 first
      rw [FreeGroup.evalWord_cons, act_mul, letter, step, ih rest]
  have follows := path.act_eq (ρ := ρ) (fun p => A.place ([], p)) <| by
    rintro p _ q ⟨w, mem, rfl⟩
    obtain ⟨tied, rest⟩ := contains_subdivide.1 given _ mem
    exact (same _ _).2 tied ▸ spelled rest
  exact (same _ _).1 (by simpa using congrArg (act ρ · (evalWord of w)⁻¹) (follows.trans (spelled query).symm))

end Chordal

open Chordal in
/-- **The right-angled Artin group of a chordal graph has a decidable path problem.** -/
theorem IsChordal.hasDecidablePaths {V : Type} [Finite V] {Γ : SimpleGraph V} (chordal : IsChordal Γ) :
    HasDecidablePaths (ArtinGroup Γ) := by
  intro n x
  have := Fintype.ofFinite V
  have : Coded V := .comap _ (Fintype.equivFin V).injective
  -- write the given elements as words in the vertices
  obtain ⟨τ, _, eq⟩ : ∃ τ : Word n → List (V × Bool), TuringComputable τ ∧ ∀ w, evalWord of (τ w) = evalWord x w := by
    choose u hu using fun l : Fin n × Bool =>
      (FreeGroup.mem_closure_range_iff (f := of) (g := cond l.2 (x l.1) (x l.1)⁻¹)).1 (by simp)
    exact ⟨fun w => w.flatMap fun l => u l, by computable, List.rec rfl fun l w ih => by simp [hu, ih]⟩
  have drawing (arrows : List (Arrow n)) :
      drawingOf x arrows = drawingOf of (arrows.map fun e => (e.1, τ e.2.1, e.2.2)) := by
    ext ⟨p, g, q⟩
    simp only [drawingOf, Set.mem_ofPred_eq, List.mem_map]
    exact ⟨fun ⟨w, mem, h⟩ => ⟨τ w, ⟨_, mem, rfl⟩, (eq w).trans h⟩,
      by rintro ⟨_, ⟨e, mem, ⟨⟩⟩, h⟩; exact ⟨e.2.1, mem, (eq _).symm.trans h⟩⟩
  have : TuringComputable fun s : ℕ × List (V × Bool) => spell s.1 s.2 :=
    .list_rec (fun q l w rest => ((l :: w, q), vector l, (w, q)) :: rest) (fun _ _ _ => rfl)
      (by unfold spell; computable) (by computable)
  refine (isDecidable_identifies (Q := Point V) Γ).of_reduces
    ⟨fun s => (spell s.2.2.2 (τ s.2.2.1) ++ subdivide (s.1.map fun e => (e.1, τ e.2.1, e.2.2)),
      ([], s.2.1), (τ s.2.2.1, s.2.2.2)), by unfold subdivide; computable, fun s => ?_⟩
  simp only [pathProblem, Set.mem_ofPred_eq, drawing, ← eq]
  exact ⟨identifies_of_path chordal, path_of_identifies⟩

end SubgroupMembership
