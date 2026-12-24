import AESIndependence.Columns.Graph

/-!
# Orienting the edges

Steps 2 and 3 of Lemma 9.3. Where the paper lists an orientation case by case, we use Robbins's theorem: a graph without
a bridge can be oriented so that it is strongly connected. Parallel edges are given the same direction.
-/

noncomputable section
namespace AESIndependence.Columns
open Relation

variable {P I : Type} {ends : Bool → P → I}

/-- The graph is strongly connected when an edge with the ends `k` may be walked towards the side `s` if `R k s`. -/
def Strong (ends : Bool → P → I) (R : (Bool → I) → Bool → Prop) : Prop :=
  ∀ A : Bool → I → Prop, (∀ p s, R (ends · p) s → A (!s) (ends (!s) p) → A s (ends s p)) → AllOrNone ends A

/-- The edges with the ends `k` can be made one-way. Otherwise each direction is the only way out of some set, and the
two sets form a cut across which these edges are a bridge. -/
theorem Strong.one_way {R : (Bool → I) → Bool → Prop} (strong : Strong ends R) (bridgeless : Bridgeless ends)
    (walkable : ∀ k, ∃ s, R k s) (k : Bool → I) : ∃ s, Strong ends fun k' t => R k' t ∧ (k' = k → t = s) := by
  let Closed (A : Bool → I → Prop) := ∀ p s, (ends · p) ≠ k → R (ends · p) s → A (!s) (ends (!s) p) → A s (ends s p)
  have trivial {A : Bool → I → Prop} (closed : Closed A) (both : ∀ s, A (!s) (k (!s)) → A s (k s)) : AllOrNone ends A :=
    strong A fun p s => by
      by_cases e : (ends · p) = k
      exacts [by subst e; exact fun _ => both s, closed p s e]
  by_cases used : ∀ p, (ends · p) ≠ k
  · exact ⟨true, fun A closed => strong A fun p s h => closed p s ⟨h, fun e => absurd e (used p)⟩⟩
  obtain ⟨p₀, rfl⟩ : ∃ p, (ends · p) = k := by simpa using used
  by_contra neither
  have exit (s : Bool) : ∃ A, Closed A ∧ A s (ends s p₀) ∧ ¬A (!s) (ends (!s) p₀) := by
    by_contra none
    refine neither ⟨s, fun A closed => strong A fun p t allowed => ?_⟩
    by_cases kept : (ends · p) = (ends · p₀) → t = s
    · exact closed p t ⟨allowed, kept⟩
    obtain ⟨e, ne⟩ := Classical.not_imp.1 kept
    obtain rfl : t = !s := Bool.eq_not.2 ne
    rw [Bool.not_not, show ends s p = ends s p₀ from congrFun e s, show ends (!s) p = ends (!s) p₀ from congrFun e (!s)]
    exact fun inside => by_contra fun outside =>
      none ⟨A, fun p s ne h => closed p s ⟨h, fun e => absurd e ne⟩, inside, outside⟩
  obtain ⟨A, closedA, inA, (outA : ¬A false (ends false p₀))⟩ := exit true
  obtain ⟨B, closedB, inB, (outB : ¬B true (ends true p₀))⟩ := exit false
  have disjoint (s : Bool) (p : P) : ¬(A s (ends s p) ∧ B s (ends s p)) := fun both => outA
    (trivial (A := fun s u => A s u ∧ B s u) (fun p s ne h => And.imp (closedA p s ne h) (closedB p s ne h))
      (by simp [outA, outB]) s false p p₀ both).1
  have cover (s : Bool) (p : P) : A s (ends s p) ∨ B s (ends s p) :=
    trivial (A := fun s u => A s u ∨ B s u) (fun p s ne h => Or.imp (closedA p s ne h) (closedB p s ne h))
      (by simp [inA, inB]) true s p₀ p (.inl inA)
  refine outA (bridgeless (ends · p₀) A (fun p ne => ?_) true false p₀ p₀ inA)
  obtain ⟨t, allowed⟩ := walkable (ends · p)
  have forward := closedA p t ne allowed
  have backward (h : A t (ends t p)) : A (!t) (ends (!t) p) :=
    (cover _ p).resolve_right fun h' => disjoint t p ⟨h, closedB p t ne allowed h'⟩
  rintro (_ | _) (_ | _) <;> cases t <;> first | exact id | exact forward | exact backward

/-- **Robbins's theorem.** -/
theorem Bridgeless.exists_strong [Fintype I] (h : Bridgeless ends) [Nonempty I] :
    ∃ o : (Bool → I) → Bool, Strong ends fun k s => s = o k := by
  classical
  suffices ∀ done : Finset (Bool → I), ∃ o : (Bool → I) → Bool, Strong ends fun k s => k ∈ done → s = o k by
    simpa using this .univ
  intro done
  induction done using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => true, fun A closed => h Classical.ofNonempty A fun p _ s s' => ?_⟩
    have := closed p s' (by simp)
    cases s <;> cases s' <;> first | exact id | exact this
  | insert k done new ih =>
    obtain ⟨o, strong⟩ := ih
    obtain ⟨s, strong⟩ := strong.one_way h (fun k => ⟨o k, fun _ => rfl⟩) k
    refine ⟨Function.update o k s, fun A closed => strong A fun p t ⟨old, now⟩ => closed p t fun mem => ?_⟩
    by_cases e : (ends · p) = k
    · rw [e, Function.update_self, now e]
    · rw [Function.update_of_ne e, old ((Finset.mem_insert.1 mem).resolve_left e)]

/-- An orientation, with the edge `p` pointing to the side `side p`, in which a walk leads from every edge to every
edge. -/
structure Orientation (ends : Bool → P → I) where
  side : P → Bool
  parallel : ∀ p q, (∀ s, ends s p = ends s q) → side p = side q
  walk : ∀ p q, TransGen (fun p q => side q = (!side p) ∧ ends (side p) q = ends (side p) p) p q

/-- **Lemma 9.3, steps 2 and 3.** -/
theorem Bridgeless.nonempty_orientation [Fintype I] [Nonempty P] (h : Bridgeless ends) :
    Nonempty (Orientation ends) := by
  have : Nonempty I := .map (ends true) ‹_›
  obtain ⟨o, strong⟩ := h.exists_strong
  let side (p : P) := o (ends · p)
  let Next (p q : P) := side q = (!side p) ∧ ends (side p) q = ends (side p) p
  refine ⟨side, fun p q e => congrArg o (funext e), fun p q => ?_⟩
  let Reached (s : Bool) (u : I) := ∃ r, ReflTransGen Next p r ∧ side r = s ∧ ends s r = u
  have extend (q : P) : Reached (!side q) (ends (!side q) q) → TransGen Next p q := fun ⟨r, walk, towards, e⟩ =>
    .tail' walk ⟨by rw [towards, Bool.not_not], by rw [towards, e]⟩
  refine extend q (strong Reached ?_ (side p) _ p q ⟨p, .refl, rfl, rfl⟩)
  rintro r _ rfl reached
  exact ⟨r, (extend r reached).to_reflTransGen, rfl, rfl⟩

end AESIndependence.Columns
