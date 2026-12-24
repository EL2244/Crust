import AaronsonAmbainis.Basics.Degree
import AaronsonAmbainis.Basics.Trees
import AaronsonAmbainis.DisjointSupports

/-!
# Functions of a pair of oracles

Two functions on `Ω × Ω` with disjoint supports have a tree that finds one that vanishes. Running it on `(H, H)` gives a set
`C` of oracles that are still possible, such that one of the functions vanishes on all of `C × C`.
-/

noncomputable section
namespace AaronsonAmbainis
open scoped Real

variable {Ω : ProductSpace} {U V β : Type} {A B : ℕ}

/-- The product space `Ω × Ω`. -/
abbrev ProductSpace.pairs (Ω : ProductSpace) : ProductSpace where
  Coord := Ω.Coord × Bool
  Value p := Ω.Value p.1
  marginal p := Ω.marginal p.1

/-- The point `(x, y)`. -/
def pair (x y : Ω) : Ω.pairs := fun p => if p.2 then y p.1 else x p.1

/-- The first member of a pair if `side` is false, and the second if it is true. -/
def member (side : Bool) (z : Ω.pairs) : Ω := fun i => z (i, side)

theorem DegreeAtMost.member [AddCommMonoid V] {f : Ω → V} (h : DegreeAtMost A f) (side : Bool) :
    DegreeAtMost A fun z : Ω.pairs => f (member side z) :=
  h.substitute (Ω' := Ω.pairs) _ (·, side) fun _ _ _ eq => eq

/-- Running a tree on `(H, H)`, and keeping the oracles that agree with `H` wherever either copy was queried. -/
theorem QueryTree.exists_diagonal (t : QueryTree Ω.pairs β) :
    ∃ t' : QueryTree Ω (Set Ω), ∀ H, t'.queries H ≤ t.queries (pair H H) ∧ H ∈ t'.eval H ∧
      ∀ x ∈ t'.eval H, ∀ y ∈ t'.eval H, t.eval (pair x y) = t.eval (pair H H) := by
  induction t with
  | output b => exact ⟨output Set.univ, by simp⟩
  | read S next ih =>
    choose t' cost possible same using ih
    have mem (p : S) : p.1.1 ∈ S.image Prod.fst := Finset.mem_image_of_mem _ p.2
    refine ⟨read (S.image Prod.fst) fun answers =>
      (t' fun p => answers ⟨_, mem p⟩).map ({z : Ω | ∀ i : S.image Prod.fst, z i = answers i} ∩ ·), fun H => ?_⟩
    have answers {x y : Ω} (hx : ∀ i : S.image Prod.fst, x i = H i) (hy : ∀ i : S.image Prod.fst, y i = H i) :
        S.restrict (pair x y) = fun p : S => H p.1.1 :=
      funext fun p => by simp only [Finset.restrict, pair, hx ⟨_, mem p⟩, hy ⟨_, mem p⟩, ite_self]
    simp only [queries, eval, queries_map, eval_map, answers (fun _ => rfl) fun _ => rfl]
    refine ⟨Nat.add_le_add Finset.card_image_le (cost _ H), ⟨fun _ => rfl, possible _ H⟩, fun x hx y hy => ?_⟩
    rw [answers hx.1 hy.1]
    exact same _ H x hx.2 y hy.2

variable [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]

/-- The tree for two functions with disjoint supports, with the functions in the cheaper order. -/
theorem find_vanishing_min {a : Ω → U} {b : Ω → V} (ha : DegreeAtMost A a) (hb : DegreeAtMost B b)
    (disjoint : ∀ x, a x = 0 ∨ b x = 0) :
    ∃ t : QueryTree Ω Bool, t.DepthAtMost (π ^ 2 / 2 * min (A ^ 2 * B : ℝ) (A * B ^ 2)) ∧
      ∀ x, if t.eval x then b x = 0 else a x = 0 := by
  obtain h | h := min_choice (A ^ 2 * B : ℝ) (A * B ^ 2) <;> rw [h]
  · obtain ⟨t, depth, correct⟩ := find_vanishing Ω U V a b A B ha hb disjoint
    exact ⟨t, fun x => (depth x).trans_eq (by ring), correct⟩
  · obtain ⟨t, depth, correct⟩ := find_vanishing Ω V U b a B A hb ha fun x => (disjoint x).symm
    refine ⟨t.map (!·), fun x => t.queries_map _ x ▸ (depth x).trans_eq (by ring), fun x => ?_⟩
    cases h : t.eval x <;> simpa [h] using correct x

/-- A tree narrows the oracle `H` down to a set `C` such that, unless `α` vanishes at `(H, H)`, `β` vanishes on `C × C`. -/
theorem exists_tree_for_pairs {α : Ω.pairs → U} {β : Ω.pairs → V} (hα : DegreeAtMost A α) (hβ : DegreeAtMost B β)
    (disjoint : ∀ z, α z = 0 ∨ β z = 0) :
    ∃ t : QueryTree Ω (Set Ω), t.DepthAtMost (π ^ 2 / 2 * min (A ^ 2 * B : ℝ) (A * B ^ 2)) ∧
      ∀ H, H ∈ t.eval H ∧ (α (pair H H) ≠ 0 → ∀ x ∈ t.eval H, ∀ y ∈ t.eval H, β (pair x y) = 0) := by
  obtain ⟨t, depth, correct⟩ := find_vanishing_min hα hβ disjoint
  choose t' cost possible same using t.exists_diagonal
  refine ⟨t', fun H => (Nat.cast_le.2 (cost H)).trans (depth _), fun H => ⟨possible H, fun nonzero x hx y hy => ?_⟩⟩
  have output : t.eval (pair H H) = true := by
    by_contra h
    exact nonzero (by simpa only [ite_eq_right h] using correct (pair H H))
  simpa only [same H x hx y hy, ite_eq_left output] using correct (pair x y)

end AaronsonAmbainis
