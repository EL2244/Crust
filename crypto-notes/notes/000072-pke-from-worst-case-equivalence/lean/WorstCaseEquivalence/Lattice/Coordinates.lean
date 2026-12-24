import WorstCaseEquivalence.Lattice.Projection
import Shared.Complexity.PermGroups.LocalSearch
import Shared.Complexity.PolyTime.Search.Determinant

/-!
# A basis of the component (Lemma 7.5)

The basis `b₁, …, b_d` consists of matrices `E g`. Its members occupy `d` of the `n²` slots of a cell. They are chosen
greedily, as long as the Gram determinant stays nonzero, and the inverse of the Gram matrix gives the dual basis.
-/

noncomputable section
namespace WorstCaseEquivalence
open Complexity Equiv Matrix Module

variable {n : ℕ}

/-- An element of the group for some of the slots of a cell, and the dual basis. -/
structure Coordinates (n : ℕ) where
  slot : Fin (n ^ 2) → Option (Perm (Fin n))
  dual : Fin (n ^ 2) → Square ℚ n

instance : Coded (Coordinates n) := .comap (fun B => (B.slot, B.dual)) fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl

/-- The matrix in a slot. It is zero if the slot is empty. -/
def slotMatrix (o : Option (Perm (Fin n))) : Square ℤ n := of fun i j => if o.map (· j) = some i then 1 else 0

@[simp] theorem slotMatrix_none : slotMatrix (n := n) none = 0 := rfl

@[simp] theorem slotMatrix_some (g : Perm (Fin n)) : slotMatrix (some g) = permMatrix ℤ g :=
  Matrix.ext fun i j => (if_congr (Option.some_inj.trans eq_comm) rfl rfl).trans (permMatrix_apply g i j).symm

namespace Coordinates
variable (B : Coordinates n)

/-- The slots that are occupied. -/
def used : Finset (Fin (n ^ 2)) := {i | B.slot i ≠ none}

/-- The permutation matrix whose product with `E` is `bᵢ`. -/
def basis (i : Fin (n ^ 2)) : Square ℚ n := castMatrix ℚ (slotMatrix (B.slot i))

/-- The coordinate `ηᵢ` of the projection of a matrix `η`. -/
def coord (i : Fin (n ^ 2)) : Square ℚ n →ₗ[ℚ] ℚ := traceLinearMap (Fin n) ℚ ℚ ∘ₗ LinearMap.mulLeft ℚ (B.dual i)

theorem coord_apply (i : Fin (n ^ 2)) (η : Square ℚ n) : B.coord i η = (B.dual i * η).trace := rfl

theorem basis_unused {i : Fin (n ^ 2)} (h : i ∉ B.used) : B.basis i = 0 := by simp_all [used, basis]

/-- The matrices `E * B.basis i` of the occupied slots are a basis of the component, and `B.dual` is its dual basis. -/
structure IsBasis (G : Subgroup (Perm (Fin n))) (E : Square ℚ n) : Prop where
  isComponent : IsComponent G E
  mem : ∀ i, ∀ g ∈ B.slot i, g ∈ G
  dual_mem : ∀ i, B.dual i ∈ component G E
  coord_basis : ∀ i, ∀ j ∈ B.used, B.coord i (E * B.basis j) = if i = j then 1 else 0
  spans : component G E ≤ Submodule.span ℚ (Set.range fun i => E * B.basis i)

namespace IsBasis
variable {B} {G : Subgroup (Perm (Fin n))} {E : Square ℚ n} (hB : B.IsBasis G E)
include hB

theorem slot_mem (i : Fin (n ^ 2)) : slotMatrix (B.slot i) ∈ groupAlgebra ℤ G := by
  cases h : B.slot i
  · exact zero_mem _
  · simpa using groupAlgebra.perm_mem (hB.mem i _ h)

theorem basis_mem (i : Fin (n ^ 2)) : B.basis i ∈ groupAlgebra ℚ G := groupAlgebra.map_mem (Int.castRingHom ℚ) (hB.slot_mem i)

theorem sum_mem (c : Fin (n ^ 2) → ℚ) : ∑ i, c i • B.basis i ∈ groupAlgebra ℚ G :=
  Subalgebra.sum_mem _ fun i _ => Subalgebra.smul_mem _ (hB.basis_mem i) _

theorem coord_projection (i : Fin (n ^ 2)) (η : Square ℚ n) : B.coord i (componentProjection G E η) = B.coord i η :=
  hB.isComponent.trace_mul_projection (hB.dual_mem i) η

theorem coord_sum (c : Fin (n ^ 2) → ℚ) (i : Fin (n ^ 2)) : B.coord i (∑ j, c j • B.basis j) = if i ∈ B.used then c i else 0 := by
  have value (j) : B.coord i (B.basis j) = if i = j then if j ∈ B.used then 1 else 0 else 0 := by
    by_cases h : j ∈ B.used
    · rw [← hB.coord_projection, hB.isComponent.projection_of_mem (hB.basis_mem j), hB.coord_basis i j h, ite_eq_left h]
    · simp [B.basis_unused h, h]
  simp [value]

/-- The projection of `η` is `∑ ηᵢ bᵢ`, and the empty slots have coordinate zero. -/
theorem expand (η : Square ℚ n) :
    componentProjection G E η = E * ∑ i, B.coord i η • B.basis i ∧ ∀ i ∉ B.used, B.coord i η = 0 := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 (hB.spans (componentProjection_mem η))
  simp only [← Matrix.mul_smul, ← Finset.mul_sum] at hc
  have value (i) : B.coord i η = if i ∈ B.used then c i else 0 := by
    rw [← hB.coord_projection, ← hc, ← hB.isComponent.projection_of_mem (hB.sum_mem c), hB.coord_projection, hB.coord_sum]
  refine ⟨hc.symm.trans (congrArg _ (Finset.sum_congr rfl fun i _ => ?_)), fun i h => (value i).trans (ite_eq_right h)⟩
  by_cases h : i ∈ B.used <;> simp [value, h, B.basis_unused]

theorem card_used : B.used.card = finrank ℚ (component G E) := by
  have expand : componentProjection G E = ∑ i, (B.coord i).smulRight (E * B.basis i) :=
    LinearMap.ext fun η => by simp [(hB.expand η).1, Finset.mul_sum]
  have rank := trace_of_projection (c := 1) (componentProjection_mem (G := G) (E := E))
    fun X hX => by rw [one_smul, hB.isComponent.projection_eq_self hX]
  have value (i) : B.coord i (E * B.basis i) = if i ∈ B.used then 1 else 0 := by
    by_cases h : i ∈ B.used <;> simp [hB.coord_basis, h, B.basis_unused]
  simpa [expand, LinearMap.trace_smulRight, value] using rank

end IsBasis
end Coordinates

/-! ## The greedy choice -/

section Greedy
variable (E : Square ℚ n) (b : Fin (n ^ 2) → Option (Perm (Fin n)))

private def vector (i : Fin (n ^ 2)) : Square ℚ n := E * castMatrix ℚ (slotMatrix (b i))

/-- The Gram matrix, with ones on the diagonal at the empty slots. -/
private def gram : Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) ℚ :=
  of fun i j => (vector E b j * (vector E b i)ᵀ).trace + if i = j ∧ b j = none then 1 else 0

private theorem det_gram_ne_zero_iff :
    (gram E b).det ≠ 0 ↔ ∀ c : Fin (n ^ 2) → ℚ, ∑ j, c j • vector E b j = 0 → ∀ i, b i ≠ none → c i = 0 := by
  have product (c i) :
      (gram E b *ᵥ c) i = ((∑ j, c j • vector E b j) * (vector E b i)ᵀ).trace + if b i = none then c i else 0 := by
    simp [gram, mulVec, dotProduct, mul_add, Finset.sum_add_distrib, Finset.sum_mul, trace_sum, ite_and, mul_comm]
  have empty {i} (h : b i = none) : vector E b i = 0 := by simp [vector, h]
  rw [Ne, ← exists_mulVec_eq_zero_iff]
  refine ⟨fun h c hc i hi => by_contra fun ne => h ⟨fun j => if b j = none then 0 else c j, fun zero => ?_, funext fun k => ?_⟩,
    fun h ⟨c, ne, hc⟩ => ne (funext fun i => ?_)⟩
  · exact ne ((ite_eq_right hi).symm.trans (congrFun zero i))
  · rw [product, (Finset.sum_congr rfl fun j _ => by by_cases h : b j = none <;> simp [h, empty]).trans hc]
    simp +contextual
  have row (i) := (product c i).symm.trans (congrFun hc i)
  by_cases hi : b i = none
  · simpa [hi, empty] using row i
  refine h c (eq_zero_of_trace_mul_transpose ?_) i hi
  rw [transpose_sum, Finset.mul_sum, trace_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : b j = none
  · simp [empty hj]
  · rw [transpose_smul, Matrix.mul_smul, trace_smul]
    exact smul_eq_zero_of_right _ (by simpa [hj] using row j)

variable {E b}

/-- If `g` cannot be put in an empty slot, then `E g` is in the span of the basis. -/
private theorem mem_span_of_maximal {g : Perm (Fin n)} (regular : (gram E b).det ≠ 0)
    (maximal : ∀ i, b i = none → (gram E (Function.update b i (some g))).det = 0) :
    E * permMatrix ℚ g ∈ Submodule.span ℚ (Set.range (vector E b)) := by
  rw [det_gram_ne_zero_iff] at regular
  by_cases full : ∀ i, b i ≠ none
  · have independent := Fintype.linearIndependent_iff.2 fun c hc i => regular c hc i (full i)
    rw [independent.span_eq_top_of_card_eq_finrank' (by simp [finrank_matrix, sq])]
    trivial
  obtain ⟨i, hi⟩ := not_forall_not.1 full
  by_contra outside
  refine (det_gram_ne_zero_iff _ _).2 (fun c hc j hj => ?_) (maximal i hi)
  have split (j) : c j • vector E (Function.update b i (some g)) j =
      (if j = i then c i • (E * permMatrix ℚ g) else 0) + c j • vector E b j := by
    by_cases h : j = i <;> simp [vector, h, hi, castMatrix_permMatrix]
  simp only [split, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hc
  have zero : c i = 0 := by_contra fun ne => outside <| by
    rw [← Submodule.smul_mem_iff _ ne, eq_neg_of_add_eq_zero_left hc]
    exact neg_mem ((Submodule.mem_span_range_iff_exists_fun ℚ).2 ⟨c, rfl⟩)
  by_cases h : j = i
  · rwa [h]
  · exact regular c (by simpa [zero] using hc) j (by simpa [h] using hj)

variable (E b) in
private def coordinatesOf : Coordinates n :=
  ⟨b, fun i => ∑ j, ((gram E b).adjugate i j / (gram E b).det) • (vector E b j)ᵀ⟩

private theorem isBasis_coordinatesOf {G : Subgroup (Perm (Fin n))} {Γ : Finset (Perm (Fin n))} (hE : IsComponent G E)
    (hΓ : Spans Γ G) (mem : ∀ i, ∀ g ∈ b i, g ∈ Γ) (regular : (gram E b).det ≠ 0)
    (maximal : ∀ g ∈ Γ, ∀ i, b i = none → (gram E (Function.update b i (some g))).det = 0) : (coordinatesOf E b).IsBasis G E where
  isComponent := hE
  mem i g h := hΓ.subset g (mem i g h)
  dual_mem i := by
    dsimp only [coordinatesOf]
    refine sum_mem fun j _ => Submodule.smul_mem _ _ (hE.transpose_mem_component ?_)
    cases h : b j with
    | none => simp [vector, h]
    | some g => exact ⟨_, groupAlgebra.perm_mem (hΓ.subset g (mem j g h)), by simp [vector, h, castMatrix_permMatrix]⟩
  coord_basis i k hk := by
    have hk : b k ≠ none := (Finset.mem_filter.1 hk).2
    have entry (j) : ((vector E b j)ᵀ * vector E b k).trace = gram E b j k := (trace_mul_comm ..).trans (by simp [gram, hk])
    show ((coordinatesOf E b).dual i * vector E b k).trace = _
    simp only [coordinatesOf, Finset.sum_mul, Matrix.smul_mul, trace_sum, trace_smul, entry, smul_eq_mul, div_mul_eq_mul_div]
    rw [← Finset.sum_div, ← Matrix.mul_apply, adjugate_mul, Matrix.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ regular,
      Matrix.one_apply]
  spans := by
    rw [component, ← hΓ.span_eq, Submodule.map_le_iff_le_comap, Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    exact mem_span_of_maximal regular (maximal g.1 g.2)

end Greedy

section Computing
variable {α : Type} {e : α → Tree} {n : α → ℕ} {E : ∀ a, Square ℚ (n a)} {b : ∀ a, Fin (n a ^ 2) → Option (Perm (Fin (n a)))}

theorem btime_slotMatrix {o : ∀ a, Option (Perm (Fin (n a)))} {i j : ∀ a, Fin (n a)} (ho : PTime e o) (hi : PTime e i)
    (hj : PTime e j) : BTime e fun a => slotMatrix (o a) (i a) (j a) := by
  simp only [slotMatrix, of_apply]
  polytime

theorem btime_trace_mul {X Y : ∀ a, Square ℚ (n a)} (hn : PTime e n) (hX : PTime e X) (hY : PTime e Y) :
    BTime e fun a => (X a * Y a).trace :=
  BTime.sumRat (f := fun a i => (X a * Y a) i i) (.univ (.fin hn))
    (btime_ratMatrix_entry (ptime_ratMatrix_mul (.fin hn) hX hY).weaken .var .var)

private theorem ptime_vector (hn : PTime e n) (hE : PTime e E) (hb : PTime e b) : PTime e fun a => vector (E a) (b a) :=
  .lam (by polytime) <| ptime_ratMatrix_mul (by polytime) hE.weaken <| ptime_ratMatrix (by polytime) (by polytime) <|
    .intCastRat (btime_slotMatrix (by polytime) (by polytime) (by polytime))

private theorem ptime_gram (hn : PTime e n) (hE : PTime e E) (hb : PTime e b) : PTime e fun a => gram (E a) (b a) := by
  obtain ⟨v, hv, eq⟩ : ∃ v : ∀ a, Fin (n a ^ 2) → Square ℚ (n a), PTime e v ∧ ∀ a, vector (E a) (b a) = v a :=
    ⟨_, ptime_vector hn hE hb, fun _ => rfl⟩
  refine ptime_ratMatrix (by polytime) (by polytime) ?_
  simp only [gram, of_apply, eq]
  exact .addRat (btime_trace_mul (by polytime) (by polytime) (by polytime)) (by polytime)

private theorem btime_det {m : α → ℕ} {A : ∀ a, Square ℚ (m a)} (hA : PTime e A) : BTime e fun a => (A a).det :=
  BTime.detRat hA.rows.listed (btime_ratMatrix_entries hA)

private theorem ptime_coordinatesOf (hn : PTime e n) (hE : PTime e E) (hb : PTime e b) :
    PTime e fun a => coordinatesOf (E a) (b a) := by
  suffices ∀ (A : ∀ a, Square ℚ (n a ^ 2)) (v : ∀ a, Fin (n a ^ 2) → Square ℚ (n a)), PTime e A → PTime e v →
      PTime e fun a i => ∑ j, ((A a).adjugate i j / (A a).det) • (v a j)ᵀ from
    hb.pair (this _ _ (ptime_gram hn hE hb) (ptime_vector hn hE hb))
  intro A v hA hv
  have entries := btime_ratMatrix_entries hA
  have adjugate : PTime e fun a => (A a).adjugate := ptime_ratMatrix (by polytime) (by polytime) <| by
    simp only [adjugate_apply]
    exact BTime.detRat (by polytime) (by simp only [updateRow_apply, Pi.single_apply]; polytime)
  refine .lam (by polytime) (ptime_ratMatrix (by polytime) (by polytime) ?_)
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact .sumRat (by polytime)
    (.mulRat (.divRat (btime_ratMatrix_entry adjugate.weaken.weaken.weaken.weaken (by polytime) (by polytime))
      (btime_det (by polytime))) (btime_ratMatrix_entry (by polytime) (by polytime) (by polytime)))

/-- **Lemma 7.5.** A basis of the component that consists of matrices `E g`, and its dual basis, are found in polynomial time. -/
theorem exists_coordinates {Γ : ∀ a, Finset (Perm (Fin (n a)))} (hn : PTime e n) (hΓ : PTime e Γ) (hE : PTime e E) :
    ∃ B : ∀ a, Coordinates (n a), PTime e B ∧ ∀ a G, Spans (Γ a) G → IsComponent G (E a) → (B a).IsBasis G (E a) := by
  classical
  obtain ⟨regular, test, iff⟩ : ∃ regular : ∀ a, (Fin (n a ^ 2) → Option (Perm (Fin (n a)))) → Prop,
      (PDec (ext e fun a => Fin (n a ^ 2) → Option (Perm (Fin (n a)))) fun p => regular p.1 p.2) ∧
        ∀ a b, regular a b ↔ (gram (E a) b).det ≠ 0 :=
    ⟨fun a b => (gram (E a) b).det ≠ 0, PDec.ne (β := fun _ => ℚ) (btime_det (ptime_gram hn.weaken hE.weaken .var)) (.const 0),
      fun _ _ => .rfl⟩
  obtain ⟨b, hb, spec⟩ := SmallIf.local_search (e := e) (P := fun a b => (∀ i, ∀ g ∈ b i, g ∈ Γ a) ∧ regular a b)
    (.of_bounded (by polytime)) (fun _ _ => none)
    (fun a b => (((Γ a) ×ˢ Finset.univ.filter fun i => b i = none).image fun p => Function.update b p.2 (some p.1)).filter
      fun b' => regular a b')
    (fun a b => (Finset.univ.filter fun i => b i = none).card) (by polytime) (by polytime) (by polytime)
    (fun a => ⟨by simp, (iff ..).2 ((det_gram_ne_zero_iff ..).2 (by simp))⟩) fun a b h b' hb' => by
      obtain ⟨hb', regular⟩ := Finset.mem_filter.1 hb'
      obtain ⟨⟨g, i⟩, mem, rfl⟩ := Finset.mem_image.1 hb'
      obtain ⟨hg, hi⟩ := Finset.mem_product.1 mem
      refine ⟨⟨fun j => ?_, regular⟩, lt_of_le_of_lt (Finset.card_le_card fun j => ?_) (Finset.card_erase_lt_of_mem hi)⟩
      · by_cases eq : j = i
        · simpa [eq] using hg
        · simpa [eq] using h.1 j
      · by_cases eq : j = i <;> simp [eq]
  refine ⟨_, ptime_coordinatesOf hn hE hb, fun a G spans component => ?_⟩
  refine isBasis_coordinatesOf component spans (spec a).1.1 ((iff ..).1 (spec a).1.2) fun g hg i hi => by_contra fun ne => ?_
  exact Finset.filter_eq_empty_iff.1 (spec a).2 (Finset.mem_image.2 ⟨(g, i), by simp [hg, hi], rfl⟩) ((iff ..).2 ne)

end Computing
end WorstCaseEquivalence
