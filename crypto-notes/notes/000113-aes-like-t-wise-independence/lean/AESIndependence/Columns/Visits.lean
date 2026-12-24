import AESIndependence.Columns.Euler
import AESIndependence.Columns.Graph

/-!
# Cutting the columns into visits

Step 1 of Lemma 9.3. We cut each vertex of the column graph into visits of two edges, so that the graph stays without a
bridge. The visits are those of Euler tours. If the degree is odd, a perfect matching is set aside first, and each of
its edges joins one visit at either end.
-/

noncomputable section
namespace AESIndependence.Columns
open Equiv Finset

variable {P C : Type} {col : Bool → P → C}

/-- A way to cut the vertices into visits of at most `d` edges, such that the graph of the visits has no bridge. -/
structure Visits (col : Bool → P → C) (d : ℕ) where
  (I : Type) [fintype : Fintype I]
  ends : Bool → P → I
  inside : ∀ s u, ∃ c, ∀ p, ends s p = u → col s p = c
  small : ∀ s u, ∃ B : Finset P, #B ≤ d ∧ ∀ p, ends s p = u → p ∈ B
  bridgeless : Bridgeless ends

attribute [instance] Visits.fintype

/-- Euler tours of the edges `E`. The edge `p` is walked towards the side `side p`, and is followed by `next p`. Every
vertex is entered at least twice. -/
structure Tours (col : Bool → P → C) (E : Finset P) where
  side : P → Bool
  next : Perm P
  next_mem : ∀ p, next p ∈ E ↔ p ∈ E
  turn : ∀ p ∈ E, side (next p) ≠ side p ∧ col (side p) (next p) = col (side p) p
  whole : ∀ S, Invariant next S → ∀ p ∈ E, ∀ q ∈ E, ∀ s, side p = s → side q = s → col s p = col s q → S p → S q
  twice : ∀ s c p, ∃ q ≠ p, q ∈ E ∧ side q = s ∧ col s q = c

variable [DecidableEq P] {E : Finset P}

namespace Tours

variable (T : Tours col E) [Nonempty P]

/-- The visit at the end `s` of the edge `p`. A visit is named by the edge along which the tour enters it. -/
def visit (s : Bool) (p : P) : P :=
  if p ∈ E then if T.side p = s then p else T.next.symm p else (T.twice s (col s p) Classical.ofNonempty).choose

theorem visit_spec (s : Bool) (p : P) : T.visit s p ∈ E ∧ T.side (T.visit s p) = s ∧ col s (T.visit s p) = col s p := by
  unfold visit
  split_ifs with mem towards
  · exact ⟨mem, towards, rfl⟩
  · obtain ⟨p, rfl⟩ := T.next.surjective p
    rw [T.next_mem] at mem
    obtain rfl : T.side p = s := (Bool.eq_not.2 (T.turn p mem).1.symm).trans (Bool.eq_not.2 (Ne.symm towards)).symm
    rw [symm_apply_apply]
    exact ⟨mem, rfl, (T.turn p mem).2.symm⟩
  · exact (T.twice s (col s p) _).choose_spec.2

theorem visit_next {p : P} (mem : p ∈ E) (s : Bool) : T.visit s (T.next p) = if s = T.side p then p else T.next p := by
  rw [visit, ite_eq_left ((T.next_mem p).2 mem), symm_apply_apply, Bool.eq_not.2 (T.turn p mem).1]
  cases s <;> cases T.side p <;> rfl

/-- No two edges of the tours join the same two visits, for they would form a whole tour. -/
theorem not_parallel {p q : P} (hp : p ∈ E) (hq : q ∈ E) (h : ∀ s, T.visit s (T.next p) = T.visit s (T.next q)) :
    p = q := by
  have first := h (T.side p)
  have second := h (T.side q)
  rw [T.visit_next hp, T.visit_next hq, ite_eq_left rfl] at first second
  by_cases same : T.side p = T.side q
  · rwa [ite_eq_left same] at first
  rw [ite_eq_right same] at first
  rw [ite_eq_right (Ne.symm same)] at second
  obtain ⟨r, ne, mem, towards, column⟩ := T.twice (T.side p) (col (T.side p) p) p
  have pair : Invariant T.next fun r => r = p ∨ r = q := fun r =>
    (or_congr (first ▸ T.next.injective.eq_iff) (second ▸ T.next.injective.eq_iff)).trans or_comm
  obtain rfl := (T.whole _ pair p hp r mem _ rfl towards column.symm (.inl rfl)).resolve_left ne
  exact absurd towards.symm same

/-- A cut that meets the tours in at most one edge does not meet them at all, and so it does not divide a column. -/
theorem bridgeless [Fintype P] (h : Bridgeless col) : Bridgeless T.visit := fun k A uncut => by
  let S (p : P) : Prop := p ∈ E ∧ A (T.side p) p
  have step (p : P) (away : p ∈ E → (T.visit · (T.next p)) ≠ k) : S (T.next p) ↔ S p := by
    simp only [S, T.next_mem]
    refine and_congr_right fun mem => ?_
    have := Iff.intro (uncut _ (away mem) (T.side (T.next p)) (T.side p)) (uncut _ (away mem) _ _)
    rwa [T.visit_next mem, T.visit_next mem, ite_eq_left rfl, ite_eq_right (T.turn p mem).1] at this
  have invariant : Invariant T.next S := by
    by_cases met : ∃ q ∈ E, (T.visit · (T.next q)) = k
    · obtain ⟨q, hq, rfl⟩ := met
      exact invariant_of_all_but_one q fun p ne => step p fun hp e => ne (T.not_parallel hp hq (congrFun e))
    · exact fun p => step p fun hp e => met ⟨p, hp, e⟩
  let B (s : Bool) (c : C) : Prop := ∃ p, col s p = c ∧ A s (T.visit s p)
  have columns (s : Bool) (p : P) : B s (col s p) ↔ A s (T.visit s p) := by
    refine ⟨fun ⟨q, same, hq⟩ => ?_, fun hp => ⟨p, rfl, hp⟩⟩
    obtain ⟨⟨mem, towards, column⟩, mem', towards', column'⟩ := T.visit_spec s q, T.visit_spec s p
    simpa only [towards'] using (T.whole S invariant _ mem _ mem' s towards towards'
      (by rw [column, column', same]) ⟨mem, by rwa [towards]⟩).2
  simpa only [AllOrNone, columns] using h (fun s => col s (k s)) B fun p ne => by
    simpa only [columns] using uncut p fun e => ne (e ▸ funext fun s => (T.visit_spec s p).2.2.symm)

end Tours

variable [Fintype P] [Fintype C] [DecidableEq C]

/-- Half of the edges at each vertex are walked towards one side, and half towards the other. -/
theorem IsRegular.nonempty_tours {n : ℕ} (h : IsRegular col E (n + n)) (two : 2 ≤ n) : Nonempty (Tours col E) := by
  obtain ⟨T, sub, forward⟩ := h.exists_subgraph (Nat.le_add_left n n)
  obtain ⟨side, half⟩ : ∃ side : P → Bool, ∀ t s c, #{p | p ∈ E ∧ side p = t ∧ col s p = c} = n := by
    refine ⟨fun p => p ∈ T, fun t s c => ?_⟩
    cases t
    · exact .trans (congrArg card (by ext; simp [and_assoc])) ((h.sdiff forward sub s c).trans (by omega))
    · exact .trans (congrArg card (by ext p; have := @sub p; simp; tauto)) (forward s c)
  let vertex (f : P → Bool) (p : P) : Option (Bool × C) := if p ∈ E then some (f p, col (f p) p) else none
  have eq_none (f p) : vertex f p = none ↔ p ∉ E := by simp [vertex]
  have eq_some (f p s c) : vertex f p = some (s, c) ↔ p ∈ E ∧ f p = s ∧ col s p = c := by
    simp only [vertex]; grind
  clear_value vertex
  obtain ⟨π, continues, whole⟩ := exists_euler_tours (vertex side) (vertex fun p => !side p) <| by
    rintro (_ | ⟨s, c⟩)
    · simp only [eq_none]
    · simp only [eq_some, Bool.not_eq_eq_eq_not, half]
  refine ⟨side, π, fun p => not_iff_not.1 (by rw [← eq_none, continues, eq_none]), fun p mem => ?_,
    fun S invariant p hp q hq s towards towards' same => whole S invariant p q
      (((eq_some ..).2 ⟨hp, towards, same⟩).trans ((eq_some ..).2 ⟨hq, towards', rfl⟩).symm), fun s c p => ?_⟩
  · obtain ⟨-, back, column⟩ := (eq_some ..).1 ((continues p).trans ((eq_some ..).2 ⟨mem, rfl, rfl⟩))
    exact ⟨by simp [← back], column⟩
  · obtain ⟨q, mem, ne⟩ := exists_mem_ne (lt_of_lt_of_eq two (half s s c).symm) p
    exact ⟨q, ne, (mem_filter.1 mem).2⟩

/-- **Lemma 9.3, step 1.** -/
theorem IsRegular.nonempty_visits {a : ℕ} [Nonempty P] (h : IsRegular col univ a) (bridgeless : Bridgeless col) :
    Nonempty (Visits col (2 + a % 2)) := by
  by_cases few : a ≤ 3
  · exact ⟨⟨C, col, fun _ c => ⟨c, fun _ => id⟩,
      fun s c => ⟨_, (h s c).trans_le (by omega), fun p hp => by simpa using hp⟩, bridgeless⟩⟩
  obtain ⟨E, sub, even⟩ := h.exists_subgraph (k := a / 2 + a / 2) (by omega)
  obtain ⟨T⟩ := even.nonempty_tours (by omega)
  refine ⟨⟨P, T.visit, fun s u => ⟨col s u, fun p e => e ▸ (T.visit_spec s p).2.2.symm⟩, fun s u => ?_,
    T.bridgeless bridgeless⟩⟩
  refine ⟨{u, T.next u} ∪ {p ∈ univ \ E | col s p = col s u},
    (card_union_le _ _).trans (Nat.add_le_add card_le_two ((h.sdiff even sub s _).trans_le (by omega))), ?_⟩
  rintro p rfl
  by_cases mem : p ∈ E
  · by_cases towards : T.side p = s <;> simp [Tours.visit, mem, towards]
  · simp [mem, (T.visit_spec s p).2.2]

end AESIndependence.Columns
