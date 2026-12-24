import EKEX.Cost.Field
import EKEX.Cost.Echelon
import EKEX.Definitions.Commitments

/-! # Circuits for codes

Everything comes down to one elimination, which takes 2¹⁷ m n² gates for m vectors of length n. -/

noncomputable section
namespace EKEX
open Complexity Matrix LinearCode
open Fintype (card)
variable {p : ℕ} [Modulus p] {I J κ α : Type} [Coordinates I] [Coordinates J] [Fintype κ] [Bits α] {b m n s : ℕ}

instance faithful_code : Faithful (Code p I) := faithful_writtenAs echelon_injective

instance faithful_commitment : Faithful (Commitment p I) :=
  faithful_writtenAs fun _ _ h => Commitment.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

namespace Circuit

@[circuit] theorem basis : HasCirc (fun C : Code p I => echelon C) 0 := recode input fun j => ⟨j, fun _ => rfl⟩

open Classical in
theorem insert_row (size : card I ≤ n) :
    HasCirc (fun x : Matrix I I (ZMod p) × (I → ZMod p) => insertRow x.1 x.2) (2 ^ 17 * (n * n)) := by
  have := Nat.le_mul_self n
  have rest : HasCirc (fun x : Matrix I I (ZMod p) × (I → ZMod p) => (x.1, x.2 - x.2 ᵥ* x.1)) (40000 * (n * n)) := by
    circuit <;> nlinarith
  have update : HasCirc (fun x : Matrix I I (ZMod p) × (I → ZMod p) =>
      let scale := fun j => if LeadsAt x.2 j then (x.2 j)⁻¹ else 0
      of fun i k => x.1 i k + (scale - x.1 *ᵥ scale) i * x.2 k) (90000 * (n * n)) := by
    have leads (j : I) : HasCirc (fun v : I → ZMod p => LeadsAt v j) (14 * n + 14) := by circuit [LeadsAt]
    circuit <;> nlinarith
  exact (update.comp rest).mono (by omega)

@[circuit] theorem span (rows : card κ ≤ m) (size : card I ≤ n) :
    HasCirc (fun G : Matrix κ I (ZMod p) => ofGenerator G) (m * (2 ^ 17 * (n * n))) := by
  have step := insert_row (p := p) size
  change HasCirc (fun G : Matrix κ I (ZMod p) => echelon (ofGenerator G)) _
  circuit [echelon_ofGenerator, eliminate] <;> simp

variable (C D : Code p I)

@[circuit] theorem dual_eq : C.dual = ofGenerator (1 - echelon C)ᵀ := by
  refine le_antisymm (fun z hz => ?_) (ofGenerator_le.2 fun k => mem_dual_iff_echelon.2 (funext fun i => ?_))
  · have := vecMul_mem_of_rows (row_mem_ofGenerator (1 - echelon C)ᵀ) z
    rwa [vecMul_transpose, sub_mulVec, mem_dual_iff_echelon.1 hz, one_mulVec, sub_zero] at this
  · change (echelon C * (1 - echelon C)) i k = 0
    simp [Matrix.mul_sub]

omit [Fintype κ] in
theorem mem_dual_rows {G : Matrix κ I (ZMod p)} {z : I → ZMod p} : z ∈ (ofGenerator G).dual ↔ G *ᵥ z = 0 := by
  rw [dual_ofGenerator, mem_ofParityCheck]

omit [Fintype κ] in
@[circuit] theorem parityCheck_eq (H : Matrix κ I (ZMod p)) : ofParityCheck H = (ofGenerator H).dual := (dual_ofGenerator H).symm

@[circuit] theorem sup_eq : C ⊔ D = ofGenerator (of (Sum.elim (echelon C) (echelon D))) :=
  eq_of_forall_ge_iff fun X => by rw [sup_le_iff, ofGenerator_le, le_iff_echelon, le_iff_echelon, Sum.forall]; rfl

theorem mem_iff_check {v : I → ZMod p} : v ∈ C ↔ (1 - echelon C)ᵀ *ᵥ v = 0 := by
  rw [mulVec_transpose, vecMul_sub, vecMul_one, sub_eq_zero, eq_comm, mem_iff_vecMul_echelon]

@[circuit] theorem inf_eq : C ⊓ D = ofParityCheck (of (Sum.elim (1 - echelon C)ᵀ (1 - echelon D)ᵀ)) := by
  ext v
  rw [mem_ofParityCheck, Submodule.mem_inf, mem_iff_check, mem_iff_check, funext_iff, funext_iff, funext_iff, Sum.forall]
  rfl

@[circuit] theorem map_code (L : (I → ZMod p) →ₗ[ZMod p] J → ZMod p) : Submodule.map L C = ofGenerator (of fun i => L (echelon C i)) :=
  eq_of_forall_ge_iff fun X => by rw [Submodule.map_le_iff_le_comap, le_iff_echelon, ofGenerator_le]; rfl

@[circuit] theorem restrict_eq (f : J → I) : C.restrict f = ofGenerator (of fun i j => echelon C i (f j)) := map_code C _

omit [Fintype κ] in
@[circuit] theorem ker_eq (L : (I → ZMod p) →ₗ[ZMod p] κ → ZMod p) : LinearMap.ker L = ofParityCheck L.toMatrix' := by ext; simp

@[circuit] theorem comap_eq (L : (J → ZMod p) →ₗ[ZMod p] I → ZMod p) :
    Submodule.comap L C = ofParityCheck ((1 - echelon C)ᵀ * L.toMatrix') := by
  ext v; rw [mem_ofParityCheck, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, Submodule.mem_comap, mem_iff_check]

omit [Coordinates I] in
@[circuit] theorem span_range {κ : Type} (G : κ → I → ZMod p) : Submodule.span (ZMod p) (Set.range G) = ofGenerator (of G) := rfl

omit [Coordinates I] in
@[circuit] theorem span_single (v : I → ZMod p) : Submodule.span (ZMod p) {v} = ofGenerator (of fun _ : Unit => v) :=
  congrArg _ (Set.range_const (ι := Unit)).symm

@[circuit] theorem _root_.EKEX.Counts.dim {C : α → Code p I}
    (h : Counts (fun x => (Finset.univ.filter fun j => echelon (C x) j j ≠ 0).card) b s) : Counts (fun x => (C x).dim) b s :=
  h.congr fun _ => (card_pivots _).symm

attribute [circuit] mem_iff_vecMul_echelon le_iff_echelon Submodule.span_union representative commit opening Mask.apply

end Circuit

/-! ## Linear systems -/

/-- A solution of `A z = b`, if there is one. It is read off the echelon basis of the code of all pairs `(A z, z)`. -/
def solution (A : Matrix J I (ZMod p)) (b : J → ZMod p) : I → ZMod p :=
  fun i => (Sum.elim b 0 ᵥ* echelon (ofGenerator (of fun k => Sum.elim (fun j => A j k) (Pi.single k 1 : I → ZMod p)))) (.inr i)

attribute [circuit] solution

theorem mulVec_solution {A : Matrix J I (ZMod p)} {b : J → ZMod p} (h : ∃ z, A *ᵥ z = b) : A *ᵥ solution A b = b := by
  obtain ⟨z, rfl⟩ := h
  set G : Matrix I (J ⊕ I) (ZMod p) := of fun k => Sum.elim (fun j => A j k) (Pi.single k 1 : I → ZMod p) with hG
  have rows (x : I → ZMod p) : x ᵥ* G = Sum.elim (A *ᵥ x) x := by
    ext (j | i) <;> simp [hG, mulVec, vecMul, dotProduct, Pi.single_apply, mul_comm]
  have graph (y) (hy : y ∈ ofGenerator G) : A *ᵥ (y ∘ .inr) = y ∘ .inl := by
    obtain ⟨x, rfl⟩ := mem_ofGenerator.1 hy
    rw [rows]; rfl
  have pair : Sum.elim (A *ᵥ z) z ∈ ofGenerator G := mem_ofGenerator.2 ⟨z, rows z⟩
  refine (graph _ (vecMul_echelon_mem _ _)).trans (funext fun j => ?_)
  refine Eq.trans (Finset.sum_congr rfl ?_) (congrFun (mem_iff_vecMul_echelon.1 pair) (.inl j))
  rintro (k | i) _
  · rfl
  · simp [(isEchelon_echelon (ofGenerator G)).triangular (position_inl_lt_inr j i)]

@[circuit] theorem solvable_iff (A : Matrix J I (ZMod p)) (b : J → ZMod p) : (∃ z, A *ᵥ z = b) ↔ A *ᵥ solution A b = b :=
  ⟨mulVec_solution, fun h => ⟨_, h⟩⟩

end EKEX
