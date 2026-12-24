import Shared.Complexity.PolyTime.Search.Elimination
import Shared.LinearAlgebra.Definitions.Matrices

/-! The rank of a matrix, a factorization through that rank, and the reduced echelon form of a subspace. -/

noncomputable section

namespace Complexity

universe u v

open Matrix

section Echelon
variable {κ K : Type} [Fintype κ] [LinearOrder κ] [Field K] (V : Submodule K (κ → K))

/-- Some vector of `V` has its first nonzero entry at `j`. -/
def IsPivot (j : κ) : Prop := ∃ v ∈ V, ∀ i ≤ j, v i = if i = j then 1 else 0

theorem isPivot_of_ne_zero {v : κ → K} {j : κ} (hv : v ∈ V) (zero : ∀ i < j, v i = 0) (ne : v j ≠ 0) : IsPivot V j := by
  refine ⟨(v j)⁻¹ • v, V.smul_mem _ hv, fun i hi => ?_⟩
  rcases hi.eq_or_lt with rfl | lt
  · simp [ne]
  · simp [zero i lt, lt.ne]

/-- The entries at the pivots can be prescribed freely. -/
theorem exists_eq_on_pivots (t : κ → K) : ∃ v ∈ V, ∀ i, IsPivot V i → v i = t i := by
  suffices ∀ s : Finset κ, ∃ v ∈ V, ∀ i ∈ s, IsPivot V i → v i = t i by simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on_max with
  | empty => exact ⟨0, V.zero_mem, by simp⟩
  | insert j s lt ih =>
    obtain ⟨v, hv, eq⟩ := ih
    by_cases h : IsPivot V j
    · obtain ⟨w, hw, first⟩ := h
      refine ⟨v + (t j - v j) • w, V.add_mem hv (V.smul_mem _ hw), fun i hi pivot => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · simp [first]
      · simp [first i (lt i hi).le, (lt i hi).ne, eq i hi pivot]
    · exact ⟨v, hv, fun i hi pivot => eq i ((Finset.mem_insert.1 hi).resolve_left fun e => h (e ▸ pivot)) pivot⟩

/-- The entries at the pivots determine the vector. -/
theorem eq_of_eq_on_pivots {v w : κ → K} (hv : v ∈ V) (hw : w ∈ V) (h : ∀ i, IsPivot V i → v i = w i) : v = w := by
  funext j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    by_contra ne
    exact ne (h j (isPivot_of_ne_zero V (V.sub_mem hv hw) (fun i lt => sub_eq_zero.2 (ih i lt)) (sub_ne_zero.2 ne)))

/-- The reduced echelon form of `V`. The row with the pivot `j` has the index `j`, and the other rows are zero. -/
def echelon : Matrix κ κ K := Matrix.of fun j => (exists_eq_on_pivots V fun i => if i = j then 1 else 0).choose

theorem echelon_mem (j : κ) : echelon V j ∈ V := (exists_eq_on_pivots V _).choose_spec.1

theorem echelon_pivot (j : κ) {i : κ} (h : IsPivot V i) : echelon V j i = if i = j then 1 else 0 :=
  (exists_eq_on_pivots V fun i => if i = j then 1 else 0).choose_spec.2 i h

theorem echelon_of_not_isPivot {j : κ} (h : ¬IsPivot V j) : echelon V j = 0 :=
  eq_of_eq_on_pivots V (echelon_mem V j) V.zero_mem fun _ hi => (echelon_pivot V j hi).trans (ite_eq_right fun e => h (by subst e; exact hi))

theorem echelon_of_lt {i j : κ} (lt : i < j) : echelon V j i = 0 := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_contra ne
    have pivot := isPivot_of_ne_zero V (echelon_mem V j) (fun k hk => ih k hk (hk.trans lt)) ne
    exact ne ((echelon_pivot V j pivot).trans (ite_eq_right lt.ne))

/-- Without its zero rows, `echelon V` is in reduced row echelon form. -/
theorem isReducedRowEchelon_echelon :
    ((echelon V).submatrix (Subtype.val : {j // IsPivot V j} → κ) id).IsReducedRowEchelon := by
  have one (j : {j // IsPivot V j}) : echelon V j j = 1 := (echelon_pivot V j j.2).trans (ite_eq_left rfl)
  have lead (j : {j // IsPivot V j}) :
      ((echelon V).submatrix (Subtype.val : {j // IsPivot V j} → κ) id).IsLeadingEntry j j :=
    ⟨fun _ => echelon_of_lt V, ne_zero_of_eq_one (one j)⟩
  refine ⟨fun i j lt k zero => ?_, fun j c h => ?_, fun i j c lt h => ?_⟩
  · exact echelon_of_lt V (lt_of_le_of_lt (not_lt.1 fun h => (lead i).2 (zero i h)) lt)
  · exact (lead j).unique h ▸ one j
  · obtain rfl := (lead j).unique h
    exact (echelon_pivot V i j.2).trans (ite_eq_right (Subtype.coe_lt_coe.2 lt).ne')

theorem sum_smul_echelon {v : κ → K} (hv : v ∈ V) : ∑ j, v j • echelon V j = v :=
  eq_of_eq_on_pivots V (V.sum_mem fun j _ => V.smul_mem _ (echelon_mem V j)) hv fun i hi => by
    simp [echelon_pivot V _ hi]

theorem span_echelon : Submodule.span K (Set.range fun j => echelon V j) = V :=
  le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 (echelon_mem V))) fun v hv =>
    (Submodule.mem_span_range_iff_exists_fun K).2 ⟨v, sum_smul_echelon V hv⟩

theorem echelon_injective : Function.Injective (echelon : Submodule K (κ → K) → _) := fun V W h => by
  rw [← span_echelon V, h, span_echelon]
end Echelon

variable {α : Type u} {e : α → Tree} {ι κ μ K : α → Type} [∀ a, Coded (ι a)] [∀ a, Coded (κ a)] [∀ a, Coded (μ a)]
  [∀ a, Coded (K a)] [∀ a, Fintype (ι a)] [∀ a, Fintype (κ a)] [∀ a, Fintype (μ a)] [∀ a, Field (K a)]
  {A : ∀ a, Matrix (ι a) (κ a) (K a)} {v : ∀ a, ι a → κ a → K a}

@[ptime] theorem PTime.matrixRank (hK : PField e K) (hκ : Listed e κ) (hA : PTime e A) : PTime e fun a => (A a).rank :=
  (PTime.finrankSpan hK (PTime.transpose hκ hA).rows).congr fun a => by rw [Matrix.rank, Matrix.range_mulVecLin]; rfl

/-- A matrix is factored through any listed type that has at least as many elements as its rank. -/
theorem PTime.exists_factorization (hK : PField e K) (hκ : Listed e κ) (hμ : Listed e μ) (hA : PTime e A)
    (le : ∀ a, (A a).rank ≤ Fintype.card (μ a)) :
    ∃ (P : ∀ a, Matrix (ι a) (μ a) (K a)) (Q : ∀ a, Matrix (μ a) (κ a) (K a)),
      PTime e P ∧ PTime e Q ∧ ∀ a, P a * Q a = A a := by
  classical
  obtain ⟨s, hs, h⟩ := PTime.exists_independent_spanning (v := fun a j i => A a i j) hK (PTime.transpose hκ hA).rows
  have := hA.rows.listed
  have := hK.add
  let P (a) : Matrix (ι a) (μ a) (K a) := Matrix.of fun i k =>
    ((Complexity.sorted (s a))[(Complexity.allOf (μ a)).idxOf k]?).elim 0 fun j => A a i j
  have hP : PTime e P := by polytime
  obtain ⟨Q, hQ, solves⟩ := PTime.exists_mul_eq hK hμ hκ hP hA
  refine ⟨P, Q, hP, hQ, fun a => solves a ?_⟩
  have card : (s a).card ≤ Fintype.card (μ a) := le_trans (le_of_eq <| by
    rw [Matrix.rank, Matrix.range_mulVecLin]
    change _ = Module.finrank (K a) (Submodule.span (K a) (Set.range fun j i => A a i j))
    rw [← (h a).2, Set.image_eq_range, finrank_span_eq_card (h a).1]; simp) (le a)
  have sub : (fun j i => A a i j) '' s a ⊆ Set.range fun k i => P a i k := by
    rintro _ ⟨j, hj, rfl⟩
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem (mem_sorted.2 hj)
    have lt : t < (Complexity.allOf (μ a)).length := by simpa using (length_sorted (s a) ▸ ht).trans_le card
    refine ⟨(Complexity.allOf (μ a))[t], funext fun i => ?_⟩
    simp only [P, Matrix.of_apply, nodup_allOf.idxOf_getElem, List.getElem?_eq_getElem ht, Option.elim_some]
  choose c hc using fun j => (Submodule.mem_span_range_iff_exists_fun (K a)).1
    (Submodule.span_mono sub ((h a).2.ge (Submodule.subset_span (Set.mem_range_self j))))
  exact ⟨Matrix.of fun k j => c j k, Matrix.ext fun i j => by simpa [Matrix.mul_apply, mul_comm] using congrFun (hc j) i⟩

/-- Finds a vector of a span with prescribed entries at some positions, if there is one. -/
theorem PTime.exists_interpolation {p : ∀ a, κ a → Prop} {t : ∀ a, κ a → K a} (hK : PField e K) (hv : PTime e v)
    (hp : PDec (ext e κ) fun x => p x.1 x.2) (ht : PTime e t) : ∃ w : ∀ a, κ a → K a, PTime e w ∧ ∀ a,
      w a ∈ Submodule.span (K a) (Set.range (v a)) ∧
      ((∃ w ∈ Submodule.span (K a) (Set.range (v a)), ∀ j, p a j → w j = t a j) → ∀ j, p a j → w a j = t a j) := by
  classical
  have ⟨_, _, _, _⟩ := hK
  have := ht.listed
  have hι := hv.listed
  obtain ⟨c, hc, h⟩ := PTime.exists_mulVec_eq (A := fun a => Matrix.of fun (j : {j // p a j}) i => v a i j.1)
    (b := fun a j => t a j.1) hK hι (by polytime) (by polytime)
  have eq (a) (c : ι a → K a) (j) (hj : p a j) :
      (∑ i, c i • v a i) j = ((Matrix.of fun (j : {j // p a j}) i => v a i j.1) *ᵥ c) ⟨j, hj⟩ := by
    simp [mulVec, dotProduct, mul_comm]
  refine ⟨fun a => ∑ i, c a i • v a i, by polytime, fun a =>
    ⟨(Submodule.mem_span_range_iff_exists_fun (K a)).2 ⟨_, rfl⟩, fun ⟨w, hw, agree⟩ j hj => ?_⟩⟩
  obtain ⟨d, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (K a)).1 hw
  exact (eq a _ j hj).trans (congrFun (h a ⟨d, funext fun j => (eq a d j.1 j.2).symm.trans (agree j.1 j.2)⟩) _)

/-- The reduced echelon form of a span, for any computed order of the coordinates. -/
@[ptime] protected theorem PTime.echelon [∀ a, LinearOrder (κ a)] (hK : PField e K) (hκ : Listed e κ)
    (hle : PDec (ext (ext e κ) fun p => κ p.1) fun p => p.2 ≤ p.1.2) (hv : PTime e v) :
    PTime e fun a => echelon (Submodule.span (K a) (Set.range (v a))) := by
  have ⟨_, _, _, _⟩ := hK
  have unit : PTime (ext e κ) fun p i => if i = p.2 then (1 : K p.1) else 0 := by polytime
  obtain ⟨w, hw, h⟩ := PTime.exists_interpolation (p := fun (x : Σ a, κ a) i => i ≤ x.2) (hK.pull _ Complexity.ptree_ext)
    hv.weaken hle unit
  have pivot : PDec (ext e κ) fun p => IsPivot (Submodule.span (K p.1) (Set.range (v p.1))) p.2 :=
    PDec.congr (p := fun p : Σ a, κ a => ∀ i, i ≤ p.2 → w p i = if i = p.2 then 1 else 0)
      (.all (hκ.pull _ Complexity.ptree_ext) (hle.imp (.eq hw.unlam unit.unlam))) fun p => by
        exact ⟨(h p).2, fun eq => ⟨_, (h p).1, eq⟩⟩
  obtain ⟨r, hr, h⟩ := PTime.exists_interpolation
    (p := fun (x : Σ a, κ a) i => IsPivot (Submodule.span (K x.1) (Set.range (v x.1))) i)
    (hK.pull _ Complexity.ptree_ext) hv.weaken (pivot.pull _ (Complexity.ptree_ext.ext_map κ)) unit
  refine (PTime.matrixOf (.lam (f := fun a j => r ⟨a, j⟩) hκ hr)).congr fun a => funext fun j => ?_
  exact eq_of_eq_on_pivots _ (echelon_mem _ j) (h ⟨a, j⟩).1 fun i hi =>
    (echelon_pivot _ j hi).trans ((h ⟨a, j⟩).2 (exists_eq_on_pivots _ _) i hi).symm

end Complexity
