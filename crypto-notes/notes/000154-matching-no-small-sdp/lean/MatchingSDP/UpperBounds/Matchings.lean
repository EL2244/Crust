import MatchingSDP.UpperBounds.DynamicPrograms
import Shared.Algebra.Graphs.Basic

/-!
# A formulation of size `2^n n²` for perfect matching

The paper cites Edmonds' description of the polytope. A bound `2^O(n)` also follows from the obvious dynamic program: to
pair off a set of vertices, choose one edge and pair off the rest.
-/

namespace MatchingSDP

open Finset Classical
open SimpleGraph (isMatching_iff isPerfectMatching_iff)

theorem incidence_insert {ι : Type} {S : Set ι} {i : ι} (h : i ∉ S) :
    incidence (insert i S) = incidence {i} + incidence S :=
  Set.indicator_union_of_disjoint (Set.disjoint_singleton_left.2 h) 1

variable {V : Type} (Γ : SimpleGraph V)

/-- `M` is a matching that covers exactly the vertices of `S`. -/
def PairsOff (S : Finset V) (M : Set (Sym2 V)) : Prop := Γ.IsMatching M ∧ ∀ v, v ∈ S ↔ ∃ e ∈ M, v ∈ e

variable {Γ} {S : Finset V} {M : Set (Sym2 V)} {e : Sym2 V}

theorem PairsOff.insert (h : PairsOff Γ S M) (edge : e ∈ Γ.edgeSet) (new : ∀ v ∈ e, v ∉ S) :
    PairsOff Γ (S ∪ e.toFinset) (insert e M) := by
  rw [PairsOff, isMatching_iff] at h ⊢
  obtain ⟨⟨sub, disjoint⟩, covers⟩ := h
  exact ⟨⟨Set.insert_subset edge sub, by grind⟩, by grind [Sym2.mem_toFinset]⟩

theorem PairsOff.erase (h : PairsOff Γ S M) (mem : e ∈ M) : PairsOff Γ (S \ e.toFinset) (M \ {e}) := by
  rw [PairsOff, isMatching_iff] at h ⊢
  obtain ⟨⟨sub, disjoint⟩, covers⟩ := h
  exact ⟨⟨fun _ hf => sub hf.1, by grind⟩, by grind [Sym2.mem_toFinset]⟩

variable (Γ)

/-- A state is a set of vertices to be paired off, and a transition removes the two ends of an edge. -/
noncomputable def matchingProgram :
    DynamicProgram (Finset V) {a : Finset V × Sym2 V // a.2 ∈ Γ.edgeSet ∧ ∀ v ∈ a.2, v ∉ a.1} (Sym2 V → ℝ) where
  solutions S := incidence '' {M | PairsOff Γ S M}
  final := ∅
  source := fun ⟨(S, e), _⟩ => S ∪ e.toFinset
  target := fun ⟨(S, _), _⟩ => S
  gain := fun ⟨(_, e), _⟩ => incidence {e}
  rank S := #S
  rank_final := rfl
  rank_lt := by
    rintro ⟨⟨S, e⟩, _, new⟩
    obtain ⟨v, hv⟩ : ∃ v, v ∈ e := e.ind fun u v => ⟨u, Sym2.mem_mk_left u v⟩
    exact card_lt_card ⟨subset_union_left, fun sub => new v hv (sub (by simp [hv]))⟩
  zero_mem := ⟨∅, by simp [PairsOff, isMatching_iff], Set.indicator_empty _⟩
  add_mem := by
    rintro ⟨⟨S, e⟩, edge, new⟩ _ ⟨M, hM, rfl⟩
    obtain ⟨v, hv⟩ : ∃ v, v ∈ e := e.ind fun u v => ⟨u, Sym2.mem_mk_left u v⟩
    exact ⟨_, PairsOff.insert hM edge new, incidence_insert fun mem => new v hv ((hM.2 v).2 ⟨e, mem, hv⟩)⟩
  split := by
    rintro S _ ⟨M, hM, rfl⟩
    obtain rfl | ⟨e, mem⟩ := M.eq_empty_or_nonempty
    · exact .inl ⟨ext fun v => by simpa using hM.2 v, Set.indicator_empty _⟩
    refine .inr ⟨⟨(S \ e.toFinset, e), (isMatching_iff.1 hM.1).1 mem, by simp +contextual⟩, ?_, _,
      ⟨_, PairsOff.erase hM mem, rfl⟩, ?_⟩
    · exact sdiff_union_of_subset fun v hv => (hM.2 v).2 ⟨e, mem, Sym2.mem_toFinset.1 hv⟩
    · exact (incidence_insert (by simp)).symm.trans (by simp [mem])

theorem hasLinearFormulation_perfectMatchingPolytope {n r : ℕ} (Γ : SimpleGraph (Fin n))
    (size : 2 ^ n * (n * n) ≤ r) : HasLinearFormulation (perfectMatchingPolytope Γ) r := by
  have pairs : Fintype.card (Sym2 (Fin n)) ≤ n * n := by
    simpa using Fintype.card_le_of_surjective _ (Sym2.mk_surjective (α := Fin n))
  have := (matchingProgram Γ).hasLinearFormulation univ
    ((Fintype.card_subtype_le _).trans (le_trans (by simpa using pairs) size))
  simpa [matchingProgram, PairsOff, perfectMatchingPolytope, polytope, isPerfectMatching_iff] using this

end MatchingSDP
