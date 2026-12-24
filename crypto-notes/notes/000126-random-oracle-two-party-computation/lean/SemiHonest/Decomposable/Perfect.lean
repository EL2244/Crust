import SemiHonest.NoOracle.Perfect
import SemiHonest.Deterministic.Trees

/-!
# The tables with perfectly private protocols are the decomposable ones

This is the theorem of Kushilevitz and Beaver. The parties can follow the cuts of a decomposable table, with one bit for each.
Conversely, a perfectly private protocol says nothing on a rectangle that has no safe cut, so that rectangle holds a single value.
-/

noncomputable section
namespace SemiHonest
open Classical Deterministic Communication.Protocol

variable {X Y O : Type} {f : X → Y → O} {I I' : Set X} {J : Set Y} {T T' : Tree X Y O}

/-! ## Following the cuts -/

/-- On the rectangle `I × J`, the tree computes `f` and separates no two adjacent cells. -/
structure CutsSafely (f : X → Y → O) (I : Set X) (J : Set Y) (T : Tree X Y O) : Prop where
  computes : ∀ x ∈ I, ∀ y ∈ J, T.run x y = f x y
  rows : ∀ x ∈ I, ∀ x' ∈ I, ∀ y ∈ J, f x y = f x' y → T.transcript x y = T.transcript x' y
  columns : ∀ y ∈ J, ∀ y' ∈ J, ∀ x ∈ I, f x y = f x y' → T.transcript x y = T.transcript x y'

theorem CutsSafely.swap (h : CutsSafely f I J T) : CutsSafely (flip f) J I T.swap :=
  ⟨fun y hy x hx => (run_swap ..).trans (h.computes x hx y hy), by simpa only [transcript_swap, flip] using h.columns,
    by simpa only [transcript_swap, flip] using h.rows⟩

/-- Alice says on which side of a safe cut her row lies. -/
theorem CutsSafely.union (safe : ∀ x ∈ I, ∀ x' ∈ I', ∀ y ∈ J, f x y ≠ f x' y) (h : CutsSafely f I J T)
    (h' : CutsSafely f I' J T') : CutsSafely f (I ∪ I') J (.alice (· ∈ I) (cond · T T')) := by
  obtain ⟨_, _, _⟩ := h
  obtain ⟨_, _, _⟩ := h'
  constructor <;> simp only [run, transcript, Set.mem_union] <;> grind

theorem CutsSafely.exists_perfect (h : CutsSafely f .univ .univ T) :
    ∃ P : Protocol X Y O O, P.Perfect f ∧ P.messages ≤ 2 * T.cost + 1 := by
  have together : ∀ i e e', Adjacent .univ f i e e' → ¬Separates T e e' := by
    rintro (_ | _) ⟨x, y⟩ ⟨x', y'⟩ ⟨-, -, ⟨⟩, value⟩ split
    · exact split (h.columns _ trivial _ trivial _ trivial value)
    · exact split (h.rows _ trivial _ trivial _ trivial value)
  obtain ⟨P, no, correct, privacy, -, few⟩ := exists_of_trees (dom := .univ) (f := f) (b := 0) (fun _ => T) (fun _ => le_rfl)
    (fun _ e _ => h.computes _ trivial _ trivial) fun i e e' adjacent => (Law.pr_eq_zero _ fun _ => together i e e' adjacent).le
  exact ⟨P, ⟨no, by simpa using privacy.toSecure correct⟩, by simpa using Nat.cast_le.1 few⟩

/-- The rectangle can be cut up safely, with at most one bit for each of its rows and columns. -/
def HasSafeTree (f : X → Y → O) (I : Set X) (J : Set Y) : Prop := ∃ T, CutsSafely f I J T ∧ T.cost ≤ I.ncard + J.ncard

theorem HasSafeTree.swap : HasSafeTree f I J → HasSafeTree (flip f) J I :=
  fun ⟨T, safe, few⟩ => ⟨T.swap, safe.swap, by rwa [cost_swap, add_comm]⟩

theorem HasSafeTree.union [Finite X] (safe : ∀ x ∈ I, ∀ x' ∈ I', ∀ y ∈ J, f x y ≠ f x' y) (h : HasSafeTree f I J)
    (h' : HasSafeTree f I' J) : HasSafeTree f (I ∪ I') J := by
  obtain whole | part := Set.eq_or_ssubset_of_subset (Set.subset_union_left : I ⊆ I ∪ I')
  · rwa [← whole]
  obtain whole | part' := Set.eq_or_ssubset_of_subset (Set.subset_union_right : I' ⊆ I ∪ I')
  · rwa [← whole]
  obtain ⟨T, h, few⟩ := h
  obtain ⟨T', h', few'⟩ := h'
  have := Set.ncard_strictMono part
  have := Set.ncard_strictMono part'
  exact ⟨_, h.union safe h', by simp only [cost, Bool.cond_true, Bool.cond_false]; omega⟩

theorem Decomposable.exists_perfect [Finite X] [Finite Y] (h : Decomposable f) :
    ∃ P : Protocol X Y O O, P.Perfect f ∧ P.messages ≤ 2 * (Nat.card X + Nat.card Y) + 1 := by
  have follow {I J} (h : DecomposableOn f I J) : HasSafeTree f I J := by
    induction h with
    | constant o same => exact ⟨.output o, ⟨fun x hx y hy => (same x hx y hy).symm, by intros; rfl, by intros; rfl⟩, Nat.zero_le _⟩
    | rows safe _ _ ih ih' => exact ih.union safe ih'
    | columns safe _ _ ih ih' => exact (ih.swap.union safe ih'.swap).swap
  obtain ⟨T, safe, few⟩ := follow h
  rw [Set.ncard_univ, Set.ncard_univ] at few
  exact safe.exists_perfect.imp fun P h => ⟨h.1, by omega⟩

/-! ## Finding the cuts -/

theorem linked_or_cut (f : X → Y → O) (I : Set X) (J : Set Y) :
    Linked f I J I ∨ ∃ A B, A ⊂ I ∧ B ⊂ I ∧ A ∪ B = I ∧ ∀ x ∈ A, ∀ x' ∈ B, ∀ y ∈ J, f x y ≠ f x' y := by
  refine or_iff_not_imp_right.2 fun none => ⟨subset_rfl, fun S safe x hx x' hx' inside => not_not.1 fun outside => none ?_⟩
  exact ⟨I ∩ {a | S a}, I \ {a | S a}, (Set.ssubset_iff_of_subset fun _ => And.left).2 ⟨x', hx', fun h => outside h.2⟩,
    (Set.ssubset_iff_of_subset fun _ => And.left).2 ⟨x, hx, fun h => h.2 inside⟩, Set.inter_union_sdiff _ _,
    fun a ha a' ha' y hy equal => ha'.2 (safe a ha.1 a' ha'.1 y hy equal ha.2)⟩

theorem Protocol.Perfect.decomposableOn [Finite X] [Finite Y] [Nonempty X] [Nonempty Y] {P : Protocol X Y O O}
    (h : P.Perfect f) (I : Set X) (J : Set Y) : DecomposableOn f I J := by
  induction size : I.ncard + J.ncard using Nat.strongRecOn generalizing I J with | ind n ih =>
  subst size
  obtain rows | ⟨A, B, left, right, union, safe⟩ := linked_or_cut f I J
  · obtain columns | ⟨A, B, left, right, union, safe⟩ := linked_or_cut (flip f) J I
    · have same : ConstantOn f I J := rows.constantOn subset_rfl (fun _ _ _ => id)
        (h.eq_of_linked (I := fun _ => I) (J := fun _ => J) (fun _ => rows) fun _ => columns)
      exact .constant (f (epsilon (· ∈ I)) (epsilon (· ∈ J))) fun x hx y hy =>
        same x hx _ (epsilon_spec ⟨x, hx⟩) y hy _ (epsilon_spec ⟨y, hy⟩)
    · have smaller {C} (part : C ⊂ J) := ih _ (Nat.add_lt_add_left (Set.ncard_strictMono part) _) I C rfl
      exact union ▸ .columns safe (smaller left) (smaller right)
  · have smaller {C} (part : C ⊂ I) := ih _ (Nat.add_lt_add_right (Set.ncard_strictMono part) _) C J rfl
    exact union ▸ .rows safe (smaller left) (smaller right)

theorem perfect_iff_decomposable : PerfectIffDecomposable := fun _ _ _ _ _ _ _ _ =>
  ⟨fun ⟨_, perfect⟩ => perfect.decomposableOn _ _, fun h => h.exists_perfect.imp fun _ => And.left⟩

end SemiHonest
