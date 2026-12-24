import EKEX.Basic
import Shared.Algebra.Codes.Dual
import Shared.LinearAlgebra.Subspaces

/-! # The echelon basis

With its pivots on the diagonal, the echelon basis of a code is a projection onto the code. It is built by inserting one
vector at a time, which is also how a circuit will compute it. -/

noncomputable section
namespace EKEX
open Matrix
open LinearCode (ofGenerator_le row_mem_ofGenerator)
variable {p : ℕ} [Modulus p] {I κ : Type} [Coordinates I] {E E' : Matrix I I (ZMod p)} {C D : Code p I} {v y z : I → ZMod p}

theorem vecMul_mem_of_rows {I : Type} [Fintype κ] {G : Matrix κ I (ZMod p)} {C : Code p I} (h : ∀ k, G k ∈ C) (a : κ → ZMod p) :
    a ᵥ* G ∈ C := ofGenerator_le.2 h (LinearCode.mem_ofGenerator.2 ⟨a, rfl⟩)

/-- The first nonzero entry of `v` is at `j`. -/
def LeadsAt (v : I → ZMod p) (j : I) : Prop := v j ≠ 0 ∧ ∀ k, position k < position j → v k = 0

theorem LeadsAt.unique {i j : I} (hi : LeadsAt v i) (hj : LeadsAt v j) : i = j :=
  Coordinates.position_injective (le_antisymm (not_lt.1 fun h => hj.1 (hi.2 j h)) (not_lt.1 fun h => hi.1 (hj.2 i h)))

theorem exists_leadsAt (h : v ≠ 0) : ∃ j, LeadsAt v j := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  obtain ⟨j, hj, least⟩ := (Finset.univ.filter (v · ≠ 0)).exists_min_image position ⟨i, by simpa using hi⟩
  exact ⟨j, by simpa using hj, fun k hk => by_contra fun h => not_lt.2 (least k (by simpa using h)) hk⟩

namespace IsEchelon
variable (h : IsEchelon E) {i j : I}
include h

theorem row_eq_zero (hi : E i i = 0) : E i = 0 := (h i).resolve_right fun h => by simp [hi] at h

theorem column (hj : E j j ≠ 0) (i : I) : E i j = if i = j then 1 else 0 := by
  obtain ⟨one, -, others⟩ := (h j).resolve_left fun h => hj (congrFun h j)
  split_ifs with e
  exacts [e ▸ one, others i e]

theorem triangular (lt : position j < position i) : E i j = 0 := (h i).elim (congrFun · j) (·.2.1 j lt)

theorem vecMul_eq_zero (hv : ∀ j, E j j ≠ 0 → v j = 0) : v ᵥ* E = 0 :=
  funext fun k => Finset.sum_eq_zero fun j _ => by by_cases e : E j j = 0 <;> simp [h.row_eq_zero, hv, e]

theorem vecMul_pivot (hj : E j j ≠ 0) (v : I → ZMod p) : (v ᵥ* E) j = v j := by simp [vecMul, dotProduct, h.column hj]

theorem vecMul_eq_row (hv : ∀ j, E j j ≠ 0 → v j = if i = j then 1 else 0) : v ᵥ* E = E i := by
  have := h.vecMul_eq_zero (v := v - Pi.single i 1) fun j hj => by simp [hv j hj, Pi.single_apply, eq_comm]
  rwa [sub_vecMul, sub_eq_zero, single_one_vecMul] at this

theorem vecMul_of_mem (hv : v ∈ LinearCode.ofGenerator E) : v ᵥ* E = v :=
  (ofGenerator_le (C := E.vecMulLinear.eqLocus .id)).2 (fun i => h.vecMul_eq_row fun _ hj => h.column hj i) hv

theorem pivot_iff : E j j ≠ 0 ↔ ∃ v ∈ LinearCode.ofGenerator E, LeadsAt v j := by
  refine ⟨fun hj => ⟨E j, row_mem_ofGenerator E j, hj, fun _ => h.triangular⟩, fun ⟨v, hv, ne, before⟩ hj => ne ?_⟩
  rw [← h.vecMul_of_mem hv]
  refine Finset.sum_eq_zero fun i _ => ?_
  rcases lt_trichotomy (position i) (position j) with lt | e | lt
  · simp [before i lt]
  · simp [Coordinates.position_injective e, hj]
  · simp [h.triangular lt]

theorem unique (h' : IsEchelon E') (e : LinearCode.ofGenerator E = .ofGenerator E') : E = E' := by
  have same j : E j j ≠ 0 ↔ E' j j ≠ 0 := by rw [h.pivot_iff, h'.pivot_iff, e]
  exact funext fun i => (h'.vecMul_of_mem (e ▸ row_mem_ofGenerator E i)).symm.trans
    (h'.vecMul_eq_row fun j hj => h.column ((same j).2 hj) i)

end IsEchelon

open Classical in
/-- One step of Gauss–Jordan elimination. What is left of `v` after reduction is scaled, becomes the row of its first nonzero
entry, and clears that column in the other rows. -/
def insertRow (E : Matrix I I (ZMod p)) (v : I → ZMod p) : Matrix I I (ZMod p) :=
  let rest := v - v ᵥ* E
  let scale := fun j => if LeadsAt rest j then (rest j)⁻¹ else 0
  of fun i k => E i k + (scale - E *ᵥ scale) i * rest k

/-- After an insertion the matrix is still in echelon form, and spans the old rows together with `v`. -/
theorem IsEchelon.insertRow (h : IsEchelon E) (v : I → ZMod p) : IsEchelon (insertRow E v) ∧
    ∀ C : Code p I, (∀ i, insertRow E v i ∈ C) ↔ (∀ i, E i ∈ C) ∧ v ∈ C := by
  have reduced j (hj : E j j ≠ 0) : (v - v ᵥ* E) j = 0 := sub_eq_zero.2 (h.vecMul_pivot hj v).symm
  have mem (C : Code p I) : (∀ i, E i ∈ C) ∧ v ∈ C ↔ (∀ i, E i ∈ C) ∧ v - v ᵥ* E ∈ C :=
    and_congr_right fun rows => ⟨fun hv => C.sub_mem hv (vecMul_mem_of_rows rows v),
      fun hv => by simpa using C.add_mem hv (vecMul_mem_of_rows rows v)⟩
  simp only [mem, EKEX.insertRow]
  generalize v - v ᵥ* E = r at reduced
  by_cases zero : r = 0
  · simp only [zero, Pi.zero_apply, mul_zero, add_zero, Submodule.zero_mem, and_true]
    exact ⟨h, fun _ => Iff.rfl⟩
  obtain ⟨j, hj⟩ := exists_leadsAt zero
  have leads k : LeadsAt r k ↔ k = j := ⟨(·.unique hj), (· ▸ hj)⟩
  have free : E j = 0 := h.row_eq_zero (not_not.1 fun e => hj.1 (reduced j e))
  generalize e : (of _ : Matrix I I (ZMod p)) = N
  have row i : N i = E i + (((if i = j then 1 else 0) - E i j) * (r j)⁻¹) • r := by
    ext k
    simp [← e, leads, mulVec, dotProduct, sub_mul]
    split_ifs with e <;> simp [e]
  have new : N j = (r j)⁻¹ • r := by simp [row, free]
  constructor
  · intro i
    by_cases e : i = j
    · subst e
      exact .inr ⟨by simp [new, hj.1], fun k lt => by simp [new, hj.2 k lt], fun k ne => by simp [row, ne, hj.1]⟩
    by_cases pivot : E i i = 0
    · exact .inl (by simp [row, e, h.row_eq_zero pivot])
    refine .inr ⟨by simp [row, reduced i pivot, h.column pivot i], fun k lt => ?_,
      fun k ne => by simp [row, reduced i pivot, h.column pivot k, ne]⟩
    rcases lt_or_ge (position j) (position i) with early | late
    · simp [row, e, h.triangular lt, h.triangular early]
    · simp [row, h.triangular lt, hj.2 k (lt.trans_le late)]
  · refine fun C => ⟨fun rows => ?_, fun ⟨rows, hr⟩ i => row i ▸ C.add_mem (rows i) (C.smul_mem _ hr)⟩
    have hr : r ∈ C := by simpa [new, smul_smul, hj.1] using C.smul_mem (r j) (rows j)
    exact ⟨fun i => by rw [eq_sub_of_add_eq (row i).symm]; exact C.sub_mem (rows i) (C.smul_mem _ hr), hr⟩

/-- Gauss–Jordan elimination of the rows of `G`. -/
def eliminate [Fintype κ] (G : Matrix κ I (ZMod p)) : Matrix I I (ZMod p) :=
  (Finset.univ : Finset κ).toList.foldl (fun E k => insertRow E (G k)) 0

theorem eliminate_spec [Fintype κ] (G : Matrix κ I (ZMod p)) :
    IsEchelon (eliminate G) ∧ LinearCode.ofGenerator (eliminate G) = .ofGenerator G := by
  have loop (L : List κ) : ∀ E, IsEchelon E → IsEchelon (L.foldl (fun E k => insertRow E (G k)) E) ∧
      ∀ C : Code p I, (∀ i, L.foldl (fun E k => insertRow E (G k)) E i ∈ C) ↔ (∀ i, E i ∈ C) ∧ ∀ k ∈ L, G k ∈ C := by
    induction L with
    | nil => exact fun E h => ⟨h, by simp⟩
    | cons k L ih =>
      intro E h
      obtain ⟨next, span⟩ := h.insertRow (G k)
      exact ⟨(ih _ next).1, fun C => by rw [List.foldl_cons, (ih _ next).2, span, List.forall_mem_cons, and_assoc]⟩
  obtain ⟨done, span⟩ := loop Finset.univ.toList 0 fun _ => .inl rfl
  refine ⟨done, eq_of_forall_ge_iff fun C => ?_⟩
  rw [ofGenerator_le, ofGenerator_le, eliminate, span]
  exact ⟨fun h k => h.2 k (by simp), fun h => ⟨fun _ => C.zero_mem, fun k _ => h k⟩⟩

/-! ## The echelon basis of a code -/

theorem echelon_spec (C : Code p I) : IsEchelon (echelon C) ∧ LinearCode.ofGenerator (echelon C) = C := by
  letI := Fintype.ofFinite C
  obtain ⟨h, span⟩ := eliminate_spec (of fun c : C => c.1)
  exact Classical.epsilon_spec (p := fun E => IsEchelon E ∧ LinearCode.ofGenerator E = C) ⟨_, h, span.trans <|
    le_antisymm (ofGenerator_le.2 fun c => c.2) fun c hc => row_mem_ofGenerator (of fun c : C => c.1) ⟨c, hc⟩⟩

theorem isEchelon_echelon (C : Code p I) : IsEchelon (echelon C) := (echelon_spec C).1
@[simp] theorem ofGenerator_echelon (C : Code p I) : LinearCode.ofGenerator (echelon C) = C := (echelon_spec C).2

theorem IsEchelon.echelon_eq (h : IsEchelon E) : echelon (.ofGenerator E) = E :=
  (isEchelon_echelon _).unique h (ofGenerator_echelon _)

theorem echelon_ofGenerator [Fintype κ] (G : Matrix κ I (ZMod p)) : echelon (.ofGenerator G) = eliminate G :=
  (eliminate_spec G).2 ▸ (eliminate_spec G).1.echelon_eq

theorem echelon_injective : (echelon : Code p I → _).Injective := Function.LeftInverse.injective ofGenerator_echelon

theorem echelon_row_mem (C : Code p I) (i : I) : echelon C i ∈ C := ofGenerator_le.1 (ofGenerator_echelon C).le i
theorem vecMul_echelon_mem (C : Code p I) (v : I → ZMod p) : v ᵥ* echelon C ∈ C := vecMul_mem_of_rows (echelon_row_mem C) v

theorem mem_iff_vecMul_echelon : v ∈ C ↔ v ᵥ* echelon C = v :=
  ⟨fun h => (isEchelon_echelon C).vecMul_of_mem (by simpa using h), fun h => h ▸ vecMul_echelon_mem C v⟩

theorem le_iff_echelon : C ≤ D ↔ ∀ i, echelon C i ∈ D := by rw [← ofGenerator_le, ofGenerator_echelon]

@[simp] theorem echelon_mul_self (C : Code p I) : echelon C * echelon C = echelon C :=
  funext fun i => mem_iff_vecMul_echelon.1 (echelon_row_mem C i)

theorem mem_dual_iff_echelon : z ∈ C.dual ↔ echelon C *ᵥ z = 0 :=
  ⟨fun h => funext fun i => h _ (echelon_row_mem C i),
    fun h c hc => by rw [← mem_iff_vecMul_echelon.1 hc, ← dotProduct_mulVec, h, dotProduct_zero]⟩

theorem echelon_mulVec_eq_iff : echelon C *ᵥ y = echelon C *ᵥ z ↔ y - z ∈ C.dual := by
  rw [mem_dual_iff_echelon, mulVec_sub, sub_eq_zero]

/-- The pivots are the places at which some codeword has its first nonzero entry. -/
theorem echelon_pivot_iff {j : I} : echelon C j j ≠ 0 ↔ ∃ v ∈ C, LeadsAt v j := by
  rw [(isEchelon_echelon C).pivot_iff, ofGenerator_echelon]

theorem representative_eq_iff : representative C z = y ↔ y - z ∈ C ∧ ∀ j, echelon C j j ≠ 0 → y j = 0 := by
  have h := isEchelon_echelon C
  constructor
  · rintro rfl
    exact ⟨by simpa [representative] using vecMul_echelon_mem C z, fun j hj => sub_eq_zero.2 (h.vecMul_pivot hj z).symm⟩
  · rintro ⟨mem, zero⟩
    rw [mem_iff_vecMul_echelon, sub_vecMul, h.vecMul_eq_zero zero, zero_sub] at mem
    rw [representative, sub_eq_add_neg, mem, add_sub_cancel]

/-- A codeword is determined by its entries at the pivots, and these are arbitrary. -/
theorem card_pivots (C : Code p I) : (Finset.univ.filter fun j => echelon C j j ≠ 0).card = C.dim := by
  have h := isEchelon_echelon C
  let read : C →ₗ[ZMod p] {j // echelon C j j ≠ 0} → ZMod p := (LinearMap.funLeft _ _ Subtype.val).comp C.subtype
  have bijective : Function.Bijective read := by
    refine ⟨fun a b e => Subtype.ext (sub_eq_zero.1 ?_), fun a => ?_⟩
    · rw [← mem_iff_vecMul_echelon.1 (C.sub_mem a.2 b.2)]
      exact h.vecMul_eq_zero fun j hj => sub_eq_zero.2 (congrFun e ⟨j, hj⟩)
    · exact ⟨⟨_, vecMul_echelon_mem C fun j => if hj : echelon C j j ≠ 0 then a ⟨j, hj⟩ else 0⟩,
        funext fun j => (h.vecMul_pivot j.2 _).trans (dite_eq_left j.2)⟩
  rw [LinearCode.dim, (LinearEquiv.ofBijective read bijective).finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_subtype]

end EKEX
