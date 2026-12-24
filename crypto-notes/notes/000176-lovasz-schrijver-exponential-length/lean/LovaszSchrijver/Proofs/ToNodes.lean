import LovaszSchrijver.Proofs.Rectangles
import Shared.ProofSystems.Derivation.Basic

/-!
# From lines to nodes (Section 3.3)

A derivation in LS_bc gives a sequence of nodes of the same length. A clause becomes a leaf, and a line derived by a cut
or by branching becomes a union node. Nonlinear lines are skipped. To see past them, we keep a pool of products, one for
each line, such that every line is a nonnegative combination of the pool. A linear line that is derived as a product or a
sum is a combination of products of earlier lines, which makes it a conical node.
-/

noncomputable section

namespace LSLowerBound
open ProofSystems BranchAndCut Finset Classical
variable {V X Y W : Type} {point : X → Y → W → Bool} {l : Line W} {pool pool' : Finset (Summand X Y)}

/-- The slacks in the product are those of nodes in the list. -/
def Summand.Uses (j : Summand X Y) (nodes : List (Node X Y)) : Prop :=
  j.left ∈ Node.one :: nodes ∧ j.right ∈ Node.one :: nodes

theorem Summand.Uses.mono {j : Summand X Y} {nodes more : List (Node X Y)} (h : j.Uses nodes) (sub : nodes ⊆ more) :
    j.Uses more :=
  ⟨List.cons_subset_cons _ sub h.1, List.cons_subset_cons _ sub h.2⟩

/-! ## Combinations of a pool of products -/

/-- In its context, the line is a nonnegative combination of the products in the pool. -/
def Generated (point : X → Y → W → Bool) (pool : Finset (Summand X Y)) (l : Line W) : Prop :=
  ∃ F ∈ PointedCone.hull ℝ (Summand.value '' (pool : Set (Summand X Y))),
    ∀ x y, point x y ∈ l.points → l.f (point x y) = F x y

namespace Generated

theorem mono (h : Generated point pool l) (sub : pool ⊆ pool') : Generated point pool' l :=
  h.imp fun _ => .imp_left (Submodule.span_mono (Set.image_mono (coe_subset.2 sub)) ·)

theorem of_eq {j : Summand X Y} (eq : ∀ x y, point x y ∈ l.points → l.f (point x y) = j.value x y) :
    Generated point (insert j pool) l :=
  ⟨j.value, PointedCone.subset_hull ⟨j, by simp, rfl⟩, eq⟩

/-- The Sum rule needs no new product. -/
theorem sum {terms : List (ℝ × Line W)} (h : ∀ t ∈ terms, (0 ≤ t.1 ∧ t.2.Serves l) ∧ Generated point pool t.2)
    (is : l.Is fun x => (terms.map fun t => t.1 * t.2.f x).sum) : Generated point pool l := by
  choose! F mem eq using fun t ht => (h t ht).2
  refine ⟨(terms.map fun t => t.1 • F t).sum,
    list_sum_mem (List.forall_mem_map.2 fun t ht => PointedCone.smul_mem _ (h t ht).1.1 (mem t ht)), fun x y inside => ?_⟩
  simp only [is inside, Pi.list_sum_apply, List.map_map]
  exact congrArg _ (List.map_congr_left fun t ht => congrArg _ (eq t ht x y ((h t ht).1.2.mem_points inside)))

/-- A linear line that is a combination of products of earlier nodes is a conical node. -/
theorem conical (h : Generated point pool l) {g : Node X Y} (hg : Represents point g l) (violates : V → X → Y → Prop)
    {m : ℕ} (few : #pool ≤ m) {nodes : List (Node X Y)} (uses : ∀ j ∈ pool, j.Uses nodes) :
    Node.Infers violates m nodes g := by
  obtain ⟨F, hF, eq⟩ := h
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' _).1 hF
  let scaled (j : Summand X Y) : Summand X Y :=
    { j with α := fun x => c j * j.α x, α_nonneg := fun x => mul_nonneg (c j).2 (j.α_nonneg x) }
  refine .conical (pool.toList.map scaled) (by simpa using few)
    (List.forall_mem_map.2 fun j hj => uses j (mem_toList.1 hj)) fun x y fails => ?_
  have mem := hg.mem_points fails
  simp [hg.slack_eq mem, eq x y mem, scaled, Summand.value, mul_assoc, ← Nonneg.coe_smul]

end Generated

/-! ## The nodes of a derivation -/

namespace SplitsVariables
variable [Finite X] [Finite Y] (split : SplitsVariables point)

/-- The node of a linear line. A nonlinear line gets a node that never fails. -/
def node (l : Line W) : Node X Y := if linear : l.Linear then (split.exists_represents linear).choose else .one

theorem represents (linear : l.Linear) : Represents point (split.node l) l := by
  rw [node, dite_eq_left linear]
  exact (split.exists_represents linear).choose_spec

/-- A product of at most two linear lines is a product of two slacks. -/
theorem factors {ps : List (Line W)} (two : ps.length ≤ 2) (h : ∀ p ∈ ps, p.Linear ∧ p.Serves l) :
    ∃ g ∈ Node.one :: ps.map split.node, ∃ g' ∈ Node.one :: ps.map split.node,
      ∀ x y, point x y ∈ l.points → (ps.map (·.f (point x y))).prod = g.slack x y * g'.slack x y := by
  have slack {x y} (mem : point x y ∈ l.points) (p) (hp : p ∈ ps) : (split.node p).slack x y = p.f (point x y) :=
    (split.represents (h p hp).1).slack_eq ((h p hp).2.mem_points mem)
  have one (x : X) (y : Y) : Node.one.slack x y = 1 := sub_zero 1
  match ps, two with
  | [], _ => exact ⟨.one, by simp, .one, by simp, by simp [one]⟩
  | [p], _ => exact ⟨split.node p, by simp, .one, by simp, fun x y mem => by simp [one, slack mem]⟩
  | [p, q], _ => exact ⟨split.node p, by simp, split.node q, by simp, fun x y mem => by simp [slack mem]⟩

variable [DecidableEq W] {Φ : CNF W} {violates : V → X → Y → Prop}
  (leaves : ∀ C ∈ Φ, ∃ u, ∀ x y, ¬C.Holds (point x y) → violates u x y)
include leaves

/-- Each step gives a leaf, a union node, or a combination of the pool and one more product of its premises. -/
theorem step {ps : List (Line W)} (rule : Infers Φ ps l) (generated : ∀ p ∈ ps, Generated point pool p) (m : ℕ) :
    (l.Linear ∧ Node.Infers violates m (ps.map split.node) (split.node l)) ∨
      ∃ j : Summand X Y, j.Uses (ps.map split.node) ∧ Generated point (insert j pool) l := by
  cases rule with
  | @clause _ C hC is =>
    have linear : l.Linear := ⟨_, clause_affine C, is⟩
    obtain ⟨u, hu⟩ := leaves C hC
    refine .inl ⟨linear, .leaf u fun x y fails => hu x y fun holds => ?_⟩
    obtain ⟨mem, neg⟩ := (split.represents linear).fails_iff.1 fails
    exact neg.not_ge ((clause_nonneg holds).trans_eq (is mem).symm)
  | product ws _ f two premises affine is =>
    obtain ⟨α, β, hα, hβ, literals⟩ := split.literals ws
    obtain ⟨g, hg, g', hg', factors⟩ := split.factors two premises
    obtain ⟨squared, square⟩ := split.affine affine
    refine .inr ⟨⟨α, β, hα, hβ, g, g', squared⟩, ⟨hg, hg'⟩, .of_eq fun x y mem => ?_⟩
    simp only [is mem, literals, factors x y mem, Summand.value, square, mul_assoc]
  | sum terms premises is =>
    have := Generated.sum (fun t ht => ⟨premises t ht, generated _ (List.mem_map_of_mem ht)⟩) is
    exact .inr ⟨⟨0, 0, by simp, by simp, .one, .one, .one⟩, ⟨.head _, .head _⟩, this.mono (subset_insert _ _)⟩
  | cut linear hp hq servesP servesQ implied =>
    refine .inl ⟨linear, .union (.head _) (.tail _ (.head _)) fun x y fails => ?_⟩
    obtain ⟨mem, neg⟩ := (split.represents linear).fails_iff.1 fails
    simp only [(split.represents hp).fails_iff, (split.represents hq).fails_iff, servesP.mem_points mem,
      servesQ.mem_points mem, true_and]
    by_contra! holds
    exact neg.not_ge (implied _ mem holds.1 holds.2)
  | branch v linear free zero one =>
    refine .inl ⟨linear, .union (.head _) (.tail _ (.head _)) fun x y fails => ?_⟩
    obtain ⟨mem, neg⟩ := (split.represents linear).fails_iff.1 fails
    have fails {p : Line W} {b} (h : p.IsCase l v b) (value : point x y v = b) : (split.node p).Fails x y :=
      (split.represents (h.linear free linear)).fails_iff.2 ((h.covers mem value).imp_right (·.trans_lt neg))
    cases value : point x y v
    exacts [.inl (fails zero value), .inr (fails one value)]

/-- The nodes of a derivation are derived from one another, and its lines are generated by a small pool. -/
theorem derivation [Nonempty V] {lines : List (Line W)} (h : Derivation (Infers Φ) lines) {m : ℕ}
    (short : lines.length ≤ m) :
    Derivation (Node.Infers violates m) (lines.map split.node) ∧ ∃ pool : Finset (Summand X Y), #pool ≤ lines.length ∧
      (∀ j ∈ pool, j.Uses (lines.map split.node)) ∧ ∀ l ∈ lines, Generated point pool l := by
  induction h with
  | nil => exact ⟨.nil, ∅, by simp⟩
  | @cons earlier ps l _ rule sub ih =>
    obtain ⟨nodes, pool, few, uses, generated⟩ := ih (Nat.le_of_succ_le short)
    have few' (j) : #(insert j pool) ≤ (l :: earlier).length := (card_insert_le _ _).trans (Nat.succ_le_succ few)
    have sub' := List.map_subset split.node sub
    suffices Derivation (Node.Infers violates m) ((l :: earlier).map split.node) ∧
        ∃ j : Summand X Y, j.Uses ((l :: earlier).map split.node) ∧ Generated point (insert j pool) l from
      let ⟨nodes', j, hj, hl⟩ := this
      ⟨nodes', insert j pool, few' j, (forall_mem_insert _ _ _).2 ⟨hj, fun i hi => (uses i hi).mono (by simp)⟩,
        List.forall_mem_cons.2 ⟨hl, fun p hp => (generated p hp).mono (subset_insert _ _)⟩⟩
    obtain ⟨linear, infers⟩ | ⟨j, hj, hl⟩ := split.step leaves rule (fun p hp => generated p (sub hp)) m
    · -- The line itself joins the pool.
      refine ⟨nodes.cons infers sub', ⟨1, 1, by simp, by simp, split.node l, .one, .one⟩, by simp [Summand.Uses],
        .of_eq fun x y mem => ?_⟩
      simp [← (split.represents linear).slack_eq mem, Summand.value, Node.slack, Node.one]
    · refine ⟨nodes.cons ?_ (List.Subset.refl _), j, (hj.mono sub').mono (by simp), hl⟩
      by_cases linear : l.Linear
      · exact hl.conical (split.represents linear) violates ((few' j).trans short)
          ((forall_mem_insert _ _ _).2 ⟨hj.mono sub', uses⟩)
      · exact .leaf (Classical.arbitrary V) (by simp [node, linear, Node.Fails, Node.one, zero_le_one.not_gt])

/-- A refutation gives a sequence of nodes, of the same length, one of which fails everywhere. -/
theorem refutation (split : SplitsVariables point) [Nonempty V] {lines : List (Line W)} (h : Refutation Φ lines) {m : ℕ}
    (short : lines.length ≤ m) :
    ∃ nodes, Derivation (Node.Infers violates m) nodes ∧ nodes.length ≤ m ∧ ∃ g ∈ nodes, ∀ x y, g.Fails x y :=
  ⟨_, (split.derivation leaves h.1 short).1, by simpa using short, _, List.mem_map_of_mem h.2, fun _ _ =>
    (split.represents ⟨_, .const (-1), fun _ _ => rfl⟩).fails_iff.2 (by simp [contradiction, Line.points])⟩

end SplitsVariables
end LSLowerBound
