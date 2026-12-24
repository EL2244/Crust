import EKEM.Scheme.KeyEncoding
import Shared.Complexity.Math.Counting

/-! # The normal form of the second code

Outside the pivots `P` there are `w` other indices, the paper's set `N`, and then the `w` indices of the second block.
The matrix `(0, -1; 1, 0)` in the definition of a valid key says that a codeword with `x = 0` on `P` has the second
block `(z_N, -x_N)`. So the second block can be read from the rest of the word. -/

noncomputable section
namespace EKEM
open Matrix Module Finset

/-- A possible set of pivots. -/
structure PivotSet (P : Finset (Fin R)) : Prop where
  card : #P = half
  lt : ∀ i ∈ P, i.val < half + w

/-- The `k`-th index that is not a pivot. -/
def other (P : Finset (Fin R)) (k : Fin w) : Fin R := Pᶜ.sort.getD k (k.natAdd _)

/-- The second block `(z_N, -x_N)`. -/
def normalBlock (P : Finset (Fin R)) : Word →ₗ[F] Block :=
  (LinearMap.funLeft F F (other P) ∘ₗ isLinear_zPart.mk' _).prod
    (-LinearMap.funLeft F F (other P) ∘ₗ isLinear_xPart.mk' _)

theorem normalBlock_apply (P c) : normalBlock P c = (fun k => zPart c (other P k), fun k => -xPart c (other P k)) := rfl

/-- The codewords with `x = 0` on `P` have the second block `(z_N, -x_N)`. -/
def IsNormal (P : Finset (Fin R)) (X : Padded) : Prop :=
  ∀ c ∈ X, (∀ i ∈ P, xPart c.1 i = 0) → block₂ c.1 = normalBlock P c.1

namespace PivotSet
variable {P : Finset (Fin R)} (h : PivotSet P) {T : Matrix (Fin R) (Fin R) F}
include h

theorem card_compl : #Pᶜ = w + w := by rw [Finset.card_compl, h.card, Fintype.card_fin, R]; omega

/-- The indices outside `P`, in order. -/
def outside : Fin (w + w) ↪o Fin R := Pᶜ.orderEmbOfFin h.card_compl

theorem notMem_iff {i : Fin R} : i ∉ P ↔ ∃ k, h.outside k = i :=
  mem_compl.symm.trans (Set.ext_iff.1 (Pᶜ.range_orderEmbOfFin h.card_compl) i).symm

theorem card_below (k : Fin (w + w)) : #{l ∈ Pᶜ | l < h.outside k} = k :=
  Complexity.card_filter_lt_orderEmbOfFin _ k

theorem outside_castAdd (k : Fin w) : h.outside (k.castAdd w) = other P k := by
  rw [outside, orderEmbOfFin_apply, other, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [length_sort, h.card_compl]; omega)]
  rfl

theorem outside_natAdd (k : Fin w) : h.outside (k.natAdd w) = k.natAdd _ := by
  obtain ⟨j, hj⟩ := (h.notMem_iff (i := k.natAdd _)).1 fun mem => by simpa using h.lt _ mem
  have count := h.card_below j
  have below : {l ∈ Pᶜ | l < h.outside j} = Iio (k.natAdd (half + w)) \ P := by ext; simp [hj, and_comm]
  have all : P ⊆ Iio (k.natAdd (half + w)) := fun i hi => mem_Iio.2 (Fin.lt_def.2 (Nat.lt_add_right _ (h.lt i hi)))
  rw [below, card_sdiff_of_subset all, Fin.card_Iio, h.card] at count
  exact (congrArg _ (Fin.ext (by simp only [Fin.val_natAdd] at count ⊢; omega))).trans hj

theorem other_lt (k : Fin w) : (other P k).val < half + w := by
  have : h.outside (k.castAdd w) < h.outside (Fin.natAdd w ⟨0, k.pos⟩) := h.outside.lt_iff_lt.2 k.2
  rwa [h.outside_castAdd, h.outside_natAdd] at this

theorem card_between (j i : Fin (w + w)) : #{l ∈ Pᶜ | h.outside j ≤ l ∧ l < h.outside i} = i - j := by
  rw [← Fin.card_Ico j i, ← card_map h.outside.toEmbedding]
  refine congrArg _ (ext fun l => ?_)
  simp only [mem_filter, mem_compl, h.notMem_iff, mem_map, mem_Ico]
  exact ⟨by rintro ⟨⟨k, rfl⟩, hk⟩; exact ⟨k, by simpa using hk, rfl⟩,
    by rintro ⟨k, hk, rfl⟩; exact ⟨⟨k, rfl⟩, h.outside.le_iff_le.2 hk.1, h.outside.lt_iff_lt.2 hk.2⟩⟩

theorem dotProduct_eq {x : Fin R → F} (zero : ∀ i ∈ P, x i = 0) (z : Fin R → F) :
    x ⬝ᵥ z = ∑ k, x (other P k) * z (other P k) + ∑ k : Fin w, x (k.natAdd _) * z (k.natAdd _) := by
  simp only [← h.outside_castAdd, ← h.outside_natAdd]
  rw [← Fin.sum_univ_add fun k => x (h.outside k) * z (h.outside k)]
  exact (Fintype.sum_of_injective _ h.outside.injective _ _
    (fun i hi => mul_eq_zero_of_left (zero i (not_not.1 (mt h.notMem_iff.1 hi))) _) fun _ => rfl).symm

theorem exists_vector (u v : Fin w → F) :
    ∃ x : Fin R → F, (∀ i ∈ P, x i = 0) ∧ (∀ k, x (other P k) = u k) ∧ ∀ k : Fin w, x (k.natAdd _) = v k := by
  refine ⟨Function.extend h.outside (Fin.append u v) 0,
    fun i hi => Function.extend_apply' _ _ _ fun mem => h.notMem_iff.2 mem hi, fun k => ?_, fun k => ?_⟩
  · rw [← h.outside_castAdd, h.outside.injective.extend_apply, Fin.append_left]
  · rw [← h.outside_natAdd, h.outside.injective.extend_apply, Fin.append_right]

/-- The block that is read does not depend on the old second block. -/
theorem normalBlock_eq (c : Word) (y : Block) : normalBlock P (positions c, block₁ c, y) = normalBlock P c := by
  simp only [normalBlock_apply, xPart_of_lt c y (h.other_lt _), zPart_of_lt c y (h.other_lt _)]

omit h in
/-- The matrix `(0, -1; 1, 0)`, block by block. -/
def _root_.EKEM.HasCorner (P : Finset (Fin R)) (T : Matrix (Fin R) (Fin R) F) : Prop :=
  ∀ k l : Fin w, T (other P k) (other P l) = 0 ∧ T (k.natAdd _) (l.natAdd _) = 0 ∧
    T (k.natAdd _) (other P l) = if k = l then 1 else 0

theorem outside_iff (skew : Tᵀ = -T) :
    (∀ i ∉ P, ∀ j ∉ P, j < i → T i j = if #{l ∈ Pᶜ | j ≤ l ∧ l < i} = w then 1 else 0) ↔ HasCorner P T := by
  simp only [h.notMem_iff, forall_exists_index, forall_apply_eq_imp_iff, h.card_between, h.outside.lt_iff_lt, HasCorner,
    ← h.outside_castAdd, ← h.outside_natAdd]
  constructor
  · intro below k l
    have near (i j : Fin (w + w)) (hi : i.val - j < w) (hj : j.val - i < w) : T (h.outside i) (h.outside j) = 0 := by
      rcases lt_trichotomy i j with lt | rfl | lt
      · rw [skew_apply skew, below j i lt, ite_eq_right hj.ne, neg_zero]
      · exact skew_diagonal skew _
      · rw [below i j lt, ite_eq_right hi.ne]
    exact ⟨near _ _ (by grind) (by grind), near _ _ (by grind) (by grind),
      (below _ _ (by grind)).trans (if_congr (by grind) rfl rfl)⟩
  · intro corner i j lt
    induction i using Fin.addCases <;> induction j using Fin.addCases
    · rw [(corner _ _).1, ite_eq_right (by grind)]
    · exact absurd lt (by grind)
    · exact (corner _ _).2.2.trans (if_congr (by grind) rfl rfl)
    · rw [(corner _ _).2.1, ite_eq_right (by grind)]

theorem isNormal_iff (skew : Tᵀ = -T) (t : Fin R → F) : IsNormal P (graph T t) ↔ HasCorner P T := by
  have row {x : Fin R → F} (zero : ∀ i ∈ P, x i = 0) (j) : (x ᵥ* T) j = _ := h.dotProduct_eq zero (T · j)
  constructor
  · intro normal k l
    have test (u v : Fin w → F) : v l = ∑ k, u k * T (other P k) (other P l) + ∑ k, v k * T (k.natAdd _) (other P l) ∧
        ∑ k, u k * T (other P k) (l.natAdd _) + ∑ k, v k * T (k.natAdd _) (l.natAdd _) = -u l := by
      obtain ⟨x, zero, hu, hv⟩ := h.exists_vector u v
      have eq := normal _ (graphWord_mem T t x) (by simpa [graphWord] using zero)
      have first := (xPart_natAdd _ l).trans (congrArg (·.1 l) eq)
      have second := (zPart_natAdd _ l).trans (congrArg (·.2 l) eq)
      simp only [graphWord, normalBlock_apply, xPart_parts_symm, zPart_parts_symm, row zero, hu, hv] at first second
      exact ⟨first, second⟩
    exact ⟨by simpa [Pi.single_apply] using (test (Pi.single k 1) 0).1.symm,
      by simpa [Pi.single_apply] using (test 0 (Pi.single k 1)).2,
      by simpa [Pi.single_apply, eq_comm (a := l)] using (test 0 (Pi.single k 1)).1.symm⟩
  · intro corner c hc zero
    have above (k l) : T (other P k) (Fin.natAdd _ l) = -if l = k then 1 else 0 := by
      rw [skew_apply skew, (corner _ _).2.2]
    refine Prod.ext ?_ (funext fun k => (zPart_natAdd _ k).symm.trans ?_) <;>
      rw [normalBlock_apply, (mem_graph.1 hc).1] <;> simp [row zero, corner _ _, above]

end PivotSet

theorem PublicKey.Valid.pivotSet {pk : PublicKey} (h : pk.Valid) : PivotSet pk.P := ⟨h.card_pivots, h.lt⟩

theorem PublicKey.Valid.isNormal {pk : PublicKey} (h : pk.Valid) : IsNormal pk.P (graph pk.T pk.t) :=
  (h.pivotSet.isNormal_iff h.skew _).2 ((h.pivotSet.outside_iff h.skew).1 h.outside)

end EKEM
