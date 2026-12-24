import Shared.Algebra.Graphs.Matchings

/-!
# Regular bipartite graphs

The column graph has the positions as its edges. We describe such a graph by `ends s p`, the end of the edge `p` on the
side `s`. If it is regular, it has regular subgraphs of every smaller degree. If it is also connected, it has no bridge.
-/

noncomputable section
namespace AESIndependence.Columns
open Finset

variable {P C : Type} (ends : Bool → P → C)

/-- The set `A` of vertices has all the ends of all the edges, or none. -/
def AllOrNone (A : Bool → C → Prop) : Prop := ∀ s s' p q, A s (ends s p) → A s' (ends s' q)

/-- The edges that satisfy `E` connect the graph: one of them crosses every proper cut. -/
def Linked (E : P → Prop) : Prop :=
  ∀ A : Bool → C → Prop, (∀ p, E p → ∀ s s', A s (ends s p) → A s' (ends s' p)) → AllOrNone ends A

/-- The graph stays connected when all the edges between two of its vertices are removed. -/
def Bridgeless : Prop := ∀ k : Bool → C, Linked ends fun p => (ends · p) ≠ k

variable [DecidableEq C]

/-- Every vertex lies on `n` of the edges `E`. -/
def IsRegular (E : Finset P) (n : ℕ) : Prop := ∀ s c, #{p ∈ E | ends s p = c} = n

namespace IsRegular

variable {ends} {E T : Finset P} {n k : ℕ}

theorem card_filter_mem (h : IsRegular ends E n) (s : Bool) (A : Finset C) : #{p ∈ E | ends s p ∈ A} = #A * n := by
  rw [← sum_card_fiberwise_eq_card_filter, sum_congr rfl fun c _ => h s c, sum_const, smul_eq_mul]

theorem exists_edge (h : IsRegular ends E n) (pos : 0 < n) (s : Bool) (c : C) : ∃ p ∈ E, ends s p = c :=
  (card_pos.1 (pos.trans_eq (h s c).symm)).imp fun _ => mem_filter.1

variable [DecidableEq P]

theorem sdiff (h : IsRegular ends E n) (h' : IsRegular ends T k) (sub : T ⊆ E) : IsRegular ends (E \ T) (n - k) :=
  fun s c => by
    rw [← h s c, ← h' s c, ← card_sdiff_of_subset (filter_subset_filter _ sub)]
    congr 1; ext; simp only [mem_filter, mem_sdiff]; tauto

variable [Fintype C]

/-- By Hall's theorem, a regular bipartite graph has a perfect matching. -/
theorem exists_matching (h : IsRegular ends E n) (pos : 0 < n) : ∃ M ⊆ E, IsRegular ends M 1 := by
  have degree (s : Bool) (c : C) : #{p : E | ends s p = c} = n := by
    rw [← h s c, card_filter, card_filter, ← sum_coe_sort E]
  obtain ⟨edge, left, right⟩ := Bipartite.exists_matching_of_regular (fun p : E => ends true p)
    (fun p : E => ends false p) pos (fun c => (degree true c).ge) fun c => (degree false c).le
  refine ⟨univ.image fun c => edge c, image_subset_iff.2 fun c _ => (edge c).2, fun s c => ?_⟩
  have side : Function.Injective fun c => ends s (edge c) := fun c c' e => by
    cases s
    exacts [right e, by simpa only [left] using e]
  obtain ⟨c, rfl⟩ := Finite.surjective_of_injective side c
  refine card_eq_one.2 ⟨edge c, eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨mem_image_of_mem _ (mem_univ c), rfl⟩, ?_⟩⟩
  simp only [mem_filter, mem_image]
  rintro _ ⟨⟨c', -, rfl⟩, e⟩
  rw [side e]

theorem exists_subgraph (h : IsRegular ends E n) (le : k ≤ n) : ∃ T ⊆ E, IsRegular ends T k := by
  induction le generalizing E with
  | refl => exact ⟨E, Subset.refl _, h⟩
  | step _ ih =>
    obtain ⟨M, sub, matching⟩ := h.exists_matching (Nat.succ_pos _)
    exact (ih (h.sdiff matching sub)).imp fun T hT => ⟨hT.1.trans sdiff_subset, hT.2⟩

/-- The edges between two vertices can form a cut only if their number is a multiple of the degree. But then the two
vertices are the whole graph. -/
theorem bridgeless [Fintype P] [Nontrivial C] (h : IsRegular ends univ n) (linked : Linked ends fun _ => True) :
    Bridgeless ends := fun k A uncut => linked A fun p _ s s' inside => by
  classical
  by_contra outside
  obtain rfl : (ends · p) = k := by_contra fun ne => outside (uncut p ne s s' inside)
  let Z : Finset P := {q | (ends · q) = (ends · p)}
  have mem_Z {q : P} : q ∈ Z ↔ ∀ s, ends s q = ends s p := by simp only [Z, mem_filter, mem_univ, true_and, funext_iff]
  have multiple (s : Bool) : n ∣ #{q | A s (ends s q)} :=
    ⟨#{c | A s c}, by simpa [mul_comm] using h.card_filter_mem s {c | A s c}⟩
  have count : #{q | A s (ends s q)} = #{q | A s' (ends s' q)} + #Z := by
    simp only [Z, card_filter, ← sum_add_distrib]
    refine sum_congr rfl fun q _ => ?_
    by_cases e : (ends · q) = (ends · p)
    · rw [ite_eq_left e, show ends s q = ends s p from congrFun e s, show ends s' q = ends s' p from congrFun e s',
        ite_eq_left inside, ite_eq_right outside]
    · rw [ite_eq_right e, add_zero]
      exact if_congr ⟨uncut q e s s', uncut q e s' s⟩ rfl rfl
  have many : n ≤ #Z :=
    Nat.le_of_dvd (card_pos.2 ⟨p, mem_Z.2 fun _ => rfl⟩) ((Nat.dvd_add_right (multiple s')).1 (count ▸ multiple s))
  have fills (s : Bool) : Z = ({q | ends s q = ends s p} : Finset P) :=
    eq_of_subset_of_card_le (fun q hq => mem_filter.2 ⟨mem_univ _, mem_Z.1 hq s⟩) ((h s _).trans_le many)
  obtain ⟨c, other⟩ := exists_ne (ends s p)
  obtain ⟨q, -, rfl⟩ := h.exists_edge (h s (ends s p) ▸ card_pos.2 ⟨p, by simp⟩) s c
  exact other (linked (fun s c => c = ends s p)
    (fun q _ t t' e => mem_Z.1 (fills t ▸ mem_filter.2 ⟨mem_univ _, e⟩) t') s s p q rfl)

end IsRegular
end AESIndependence.Columns
