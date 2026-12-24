import AdditiveBases.Consequences.Subspaces
/-!
# 1. Where the question comes from

Reversing an edge lowers one out-degree by 1 and raises another. So the possible changes in the out-degrees are the subset sums
of one vector for each edge, and the vectors of a spanning tree span all the changes with sum zero.
-/
namespace AdditiveBases
open Finset Submodule

section Reversal
variable {V E R : Type*} [DecidableEq V] [CommRing R] {tail head : E → V}

variable (R tail head) in
/-- The change in the out-degrees when the edge `e` is reversed. -/
def reversal (e : E) : V → R := Pi.single (head e) 1 - Pi.single (tail e) 1

/-- The edges of a connected graph span the vectors with coordinate sum zero. -/
theorem mem_span_reversal [Fintype V] {T : Set E}
    (connected : (SimpleGraph.fromEdgeSet ((fun e => s(tail e, head e)) '' T)).Connected) {f : V → R} (zero : ∑ x, f x = 0) :
    f ∈ span R (reversal R tail head '' T) := by
  -- A walk moves one unit from its end to its start.
  have move (x y : V) : Pi.single x 1 - Pi.single y 1 ∈ span R (reversal R tail head '' T) := by
    obtain ⟨walk⟩ := connected x y
    induction walk with
    | nil => simp
    | @cons x y z adjacent _ ih =>
      rw [← sub_add_sub_cancel _ (Pi.single y 1)]
      refine add_mem ?_ ih
      obtain ⟨⟨e, he, ends⟩, -⟩ := (SimpleGraph.fromEdgeSet_adj _).1 adjacent
      have edge : reversal R tail head e ∈ span R (reversal R tail head '' T) := subset_span ⟨e, he, rfl⟩
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := Sym2.eq_iff.1 ends
      exacts [sub_mem_comm_iff.1 edge, edge]
  obtain ⟨root⟩ := connected.nonempty
  have expand : ∑ x, f x • (Pi.single x 1 - Pi.single root 1 : V → R) = f := by
    simp only [smul_sub, sum_sub_distrib, ← sum_smul, zero, zero_smul, sub_zero, ← pi_eq_sum_univ']
  exact expand ▸ sum_mem fun x _ => smul_mem _ _ (move x root)

end Reversal

theorem orientations : Orientations := by
  classical
  intro p V E _ _ ends hp T disjoint connected d total
  have : Fact p.Prime := ⟨hp⟩
  have := Fintype.ofFinite E
  -- Start from any orientation.
  obtain ⟨tail, head, rfl⟩ : ∃ tail head : E → V, ends = fun e => s(tail e, head e) := by
    choose tail head h using fun e => Sym2.exists.1 (⟨_, rfl⟩ : ∃ z, ends e = z)
    exact ⟨tail, head, funext h⟩
  -- The change that it needs has sum zero, so reversing some set `U` of edges makes it.
  let W : Submodule (ZMod p) (V → ZMod p) := LinearMap.ker (∑ x, LinearMap.proj x)
  have mem {f : V → ZMod p} : f ∈ W ↔ ∑ x, f x = 0 := by simp [W]
  have change : d - ∑ e, Pi.single (tail e) 1 ∈ W := by
    simp only [mem, Pi.sub_apply, sum_sub_distrib, total, Finset.sum_apply]
    rw [sum_comm]
    simp
  obtain ⟨U, -, sum⟩ := mem_subsetSums_of_spanning (v := reversal (ZMod p) tail head) (fun e _ => by simp [mem, reversal])
    (fun i f hf => mem_span_reversal (connected i) (mem.1 hf)) (fun _ => subset_univ _) disjoint change
  let tail' (e : E) := if e ∈ U then head e else tail e
  have degrees : d = ∑ e, Pi.single (tail' e) 1 := by
    rw [← eq_sub_iff_add_eq.1 sum, ← Fintype.sum_ite_mem U, ← sum_add_distrib]
    exact sum_congr rfl fun e _ => by by_cases h : e ∈ U <;> simp [tail', h, reversal]
  refine ⟨tail', fun e => by by_cases h : e ∈ U <;> simp [tail', h], fun x => ?_⟩
  simp [degrees, Pi.single_apply, Fintype.card_subtype, eq_comm (a := x)]

end AdditiveBases
