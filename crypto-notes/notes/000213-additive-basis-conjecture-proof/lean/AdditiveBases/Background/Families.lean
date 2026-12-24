import AdditiveBases.Definitions
/-!
# Multisets as families

The statements speak of multisets, and the proofs of families `v : E → Γ`. The multiset of the `v e` with `e ∈ T` is
`T.val.map v`.
-/
namespace AdditiveBases
open Finset Module
variable {E α Γ : Type*} [AddCommGroup Γ]

/-- Every multiset can be numbered. -/
theorem exists_family (B : Multiset α) : ∃ (k : ℕ) (v : Fin k → α), B = univ.val.map v :=
  Quotient.inductionOn B fun l => ⟨l.length, l.get, by simp⟩

/-- Submultisets come from sets of indices. -/
theorem exists_subset_of_le {v : E → α} {T : Finset E} {B : Multiset α} (h : B ≤ T.val.map v) :
    ∃ U ⊆ T, B = U.val.map v := by
  classical
  induction T using Finset.induction_on generalizing B with
  | empty => exact ⟨∅, subset_rfl, Multiset.le_zero.1 h⟩
  | insert e T he ih =>
    rw [insert_val_of_notMem he, Multiset.map_cons, ← Multiset.erase_le_iff_le_cons] at h
    obtain ⟨U, hU, eq⟩ := ih h
    by_cases used : v e ∈ B
    · refine ⟨insert e U, insert_subset_insert e hU, ?_⟩
      rw [insert_val_of_notMem fun h => he (hU h), Multiset.map_cons, ← eq, Multiset.cons_erase used]
    · exact ⟨U, hU.trans (subset_insert e T), by rwa [Multiset.erase_of_notMem used] at eq⟩

theorem sum_singleton_eq_map (v : E → α) (T : Finset E) : ∑ e ∈ T, {v e} = T.val.map v :=
  Multiset.bind_singleton T.val v

theorem pool_eq_map {R : Type*} [CommRing R] {n k : ℕ} (b : Fin k → Basis (Fin n) R (Fin n → R)) :
    pool b = univ.val.map fun e : Fin k × Fin n => b e.1 e.2 := by
  rw [← sum_singleton_eq_map, Fintype.sum_prod_type, pool]

/-! ## Counting the members outside a set -/

open Classical in
theorem outside_map (H : Set α) (v : E → α) (T : Finset E) : outside H (T.val.map v) = #{e ∈ T | v e ∉ H} :=
  Multiset.countP_map _ _ _

open Classical in
theorem outside_sum {ι : Type*} (H : Set α) (A : ι → Multiset α) (s : Finset ι) :
    outside H (∑ i ∈ s, A i) = ∑ i ∈ s, outside H (A i) :=
  map_sum (Multiset.countPAddMonoidHom (· ∉ H)) A s

theorem outside_le_outside_erase [DecidableEq α] (H : Set α) (B : Multiset α) (g : α) :
    outside H B ≤ outside H (B.erase g) + 1 := by
  classical
  refine (Multiset.countP_le_of_le _ (Multiset.le_cons_erase B g)).trans ?_
  rw [Multiset.countP_cons]
  exact Nat.add_le_add_left (by split <;> omega) _

/-- If `H` contains the members indexed by `S`, only the others can lie outside it. -/
theorem outside_le_card_compl [Fintype E] [DecidableEq E] {H : Set α} {v : E → α} {S : Finset E}
    (h : ∀ e ∈ S, v e ∈ H) : outside H (univ.val.map v) ≤ #Sᶜ := by
  classical
  rw [outside_map]
  exact card_le_card fun e he => mem_compl.2 fun hS => (mem_filter.1 he).2 (h e hS)

/-! ## Subset sums -/

/-- Σ(T), the subset sums of the members indexed by `T`. -/
def subsetSums (v : E → Γ) (T : Finset E) : Set Γ := {g | ∃ U ⊆ T, ∑ e ∈ U, v e = g}

variable {v : E → Γ} {S T T' : Finset E}

theorem isAdditiveBasis_map : IsAdditiveBasis (T.val.map v) ↔ ∀ g, g ∈ subsetSums v T := by
  refine forall_congr' fun g => ⟨fun ⟨B, le, sum⟩ => ?_, fun ⟨U, hU, sum⟩ => ?_⟩
  · obtain ⟨U, hU, rfl⟩ := exists_subset_of_le le
    exact ⟨U, hU, sum⟩
  · exact ⟨U.val.map v, Multiset.map_le_map (val_le_iff.2 hU), sum⟩

/-- Subset sums of disjoint sets can be added. -/
theorem add_mem_subsetSums {g h : Γ} (hg : g ∈ subsetSums v T) (hh : h ∈ subsetSums v T') (disjoint : Disjoint T T')
    (hT : T ⊆ S) (hT' : T' ⊆ S) : g + h ∈ subsetSums v S := by
  classical
  obtain ⟨U, hU, rfl⟩ := hg
  obtain ⟨U', hU', rfl⟩ := hh
  exact ⟨U ∪ U', union_subset (hU.trans hT) (hU'.trans hT'), sum_union (disjoint.mono hU hU')⟩

/-- A subset sum in the quotient by `H` is a subset sum up to an error in `H`. -/
theorem exists_sub_mem_of_mem_subsetSums {H : AddSubgroup Γ} {g : Γ} (h : ↑g ∈ subsetSums (fun e => (v e : Γ ⧸ H)) T) :
    ∃ s ∈ subsetSums v T, g - s ∈ H := by
  obtain ⟨U, hU, sum⟩ := h
  exact ⟨_, ⟨U, hU, rfl⟩, QuotientAddGroup.eq_iff_sub_mem.1 ((map_sum (QuotientAddGroup.mk' H) v U).trans sum).symm⟩

theorem IsAdditiveBasis.mono {B B' : Multiset Γ} (h : IsAdditiveBasis B) (le : B ≤ B') : IsAdditiveBasis B' :=
  fun g => (h g).imp fun _ hU => ⟨hU.1.trans le, hU.2⟩

/-! ## Bases -/

/-- Over Z_q, a set that spans a module generates it as a group. -/
theorem closure_eq_top_of_span {q : ℕ} {V : Type*} [AddCommGroup V] [Module (ZMod q) V] {A : Set V}
    (spans : Submodule.span (ZMod q) A = ⊤) : AddSubgroup.closure A = ⊤ := by
  rw [← Submodule.span_int_eq_addSubgroupClosure, ← Submodule.restrictScalars_span ℤ (ZMod q) ZMod.intCast_surjective, spans]
  rfl

/-- The columns of an invertible matrix form a basis, so the statements cover the paper's notion of a basis. -/
theorem exists_basis_of_isUnit {R : Type*} [CommRing R] {n : ℕ} {M : Matrix (Fin n) (Fin n) R} (h : IsUnit M) :
    ∃ b : Basis (Fin n) R (Fin n → R), ∀ i j, b j i = M i j := by
  obtain ⟨M, rfl⟩ := h
  exact ⟨(Pi.basisFun R (Fin n)).map (Matrix.toLin'OfInv M.inv_mul M.mul_inv), fun i j => by simp [Matrix.toLin'OfInv]⟩

end AdditiveBases
