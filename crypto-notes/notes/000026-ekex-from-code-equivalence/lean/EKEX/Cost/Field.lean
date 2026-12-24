import EKEX.Cost.Counting

/-! # Circuits for field elements, vectors and matrices

A multiplication and an addition take fewer than 2¹⁵ gates together. -/

noncomputable section
namespace EKEX
open Complexity Matrix
namespace Circuit
variable {p : ℕ} [Modulus p] {α β ι κ ν R : Type} {s : ℕ}

/-! ## The field -/

theorem unary (f : ZMod p → ZMod p) : HasCirc f 1152 := (HasCirc.table f).mono (by circuit)

/-- For each binary digit of the second summand, add a constant if the digit is 1. -/
@[circuit] theorem add : HasCirc (fun x : ZMod p × ZMod p => x.1 + x.2) 7020 := by
  have six : Nat.clog 2 p ≤ 6 := Nat.clog_le_of_le_pow Modulus.small.le
  have loop (n : ℕ) (le : n ≤ Nat.clog 2 p) :
      HasCirc (fun x : ZMod p × ZMod p => x.1 + ((x.2.val % 2 ^ n : ℕ) : ZMod p)) (1170 * n) := by
    induction n with
    | zero => exact fst.congr (by simp [Nat.mod_one])
    | succ n ih =>
      have digit : HasCirc (fun y : ZMod p => ((y.val / 2 ^ n : ℕ) : F2)) 0 :=
        recode (input (α := ZMod p)) fun _ => ⟨(⟨n, le⟩ : Fin (Nat.clog 2 p)), fun _ => rfl⟩
      have step := HasCirc.ite (α := (ZMod p × ZMod p) × ZMod p) (digit.comp (second fst))
        ((unary fun y : ZMod p => y + 2 ^ n).comp snd) snd
      refine (((ih (by omega)).share step).mono (by have := Size.len_field (p := p); omega)).congr fun x => ?_
      dsimp only
      rw [Nat.mod_pow_succ, ← ZMod.natCast_mod (x.2.val / 2 ^ n) 2]
      rcases Nat.mod_two_eq_zero_or_one (x.2.val / 2 ^ n) with h | h <;> rw [h] <;> simp [add_assoc]
  exact ((loop _ le_rfl).mono (by omega)).congr fun x => by
    rw [Nat.mod_eq_of_lt (x.2.val_lt.trans_le (Nat.le_pow_clog (by omega) p))]; simp

@[circuit] theorem neg : HasCirc (fun x : ZMod p => -x) 1152 := unary _
@[circuit] theorem inv : HasCirc (fun x : ZMod p => x⁻¹) 1152 := unary _
@[circuit] theorem sub : HasCirc (fun x : ZMod p × ZMod p => x.1 - x.2) 8172 := by circuit [sub_eq_add_neg]

/-- A product is a difference of two squares. -/
@[circuit] theorem mul : HasCirc (fun x : ZMod p × ZMod p => x.1 * x.2) 24516 :=
  (Circuit.add.comp₂ ((unary fun y : ZMod p => (y / 2) ^ 2).comp Circuit.add)
    ((unary fun y : ZMod p => -(y / 2) ^ 2).comp Circuit.sub)).congr fun x => by
    have : (2 : ZMod p) ≠ 0 := two_ne_zero
    field_simp
    ring

@[circuit] theorem div_eq (x y : ZMod p) : x / y = x * y⁻¹ := div_eq_mul_inv x y
@[circuit] theorem smul_eq (x y : ZMod p) : x • y = x * y := rfl

/-! ## Vectors and matrices are treated entry by entry -/

attribute [circuit] Pi.add_def Pi.sub_def Pi.mul_def Pi.neg_def Pi.smul_def

@[circuit] theorem matrix [Bits α] [Bits β] [Finite ι] [Finite κ] {f : α → ι → κ → β} (h : HasCirc f s) :
    HasCirc (fun x => of (f x)) s := h

@[circuit] theorem add_matrix [Add R] (A B : Matrix ι κ R) : A + B = of fun i j => A i j + B i j := rfl
@[circuit] theorem sub_matrix [Sub R] (A B : Matrix ι κ R) : A - B = of fun i j => A i j - B i j := rfl
@[circuit] theorem neg_matrix [Neg R] (A : Matrix ι κ R) : -A = of fun i j => -A i j := rfl
@[circuit] theorem smul_matrix [SMul ν R] (c : ν) (A : Matrix ι κ R) : c • A = of fun i j => c • A i j := rfl
@[circuit] theorem transpose_eq (A : Matrix ι κ R) : Aᵀ = of fun j i => A i j := rfl

@[circuit] theorem submatrix_eq (A : Matrix ι κ R) (f : α → ι) (g : β → κ) : A.submatrix f g = of fun i j => A (f i) (g j) := rfl

section
variable [Fintype ι] (v w : ι → ZMod p) (A : Matrix κ ι (ZMod p)) (B : Matrix ι ν (ZMod p))
@[circuit] theorem dot_eq : v ⬝ᵥ w = ∑ i, v i * w i := rfl
@[circuit] theorem mulVec_eq : A *ᵥ v = fun k => ∑ i, A k i * v i := rfl
@[circuit] theorem vecMul_eq : v ᵥ* B = fun k => ∑ i, v i * B i k := rfl
@[circuit] theorem mul_matrix : A * B = of fun k l => ∑ i, A k i * B i l := rfl

@[circuit] theorem sum_filter_eq [AddCommMonoid R] (T : Finset κ) (P : κ → Prop) [DecidablePred P] (f : κ → R) :
    (T.filter P).sum f = ∑ k ∈ T, if P k then f k else 0 := Finset.sum_filter P f

section
variable [Fintype κ] [Fintype ν] {l m n : ℕ} (rows : Fintype.card κ ≤ m) (columns : Fintype.card ι ≤ n)
include rows columns

@[circuit] theorem times_vector : HasCirc (fun x : Matrix κ ι (ZMod p) × (ι → ZMod p) => x.1 *ᵥ x.2) (m * (n * 31536)) := by
  circuit <;> norm_num

@[circuit] theorem vector_times : HasCirc (fun x : (ι → ZMod p) × Matrix ι κ (ZMod p) => x.1 ᵥ* x.2) (m * (n * 31536)) := by
  circuit <;> norm_num

@[circuit] theorem product (width : Fintype.card ν ≤ l) :
    HasCirc (fun x : Matrix κ ι (ZMod p) × Matrix ι ν (ZMod p) => x.1 * x.2) (m * (l * (n * 31536))) := by circuit <;> norm_num
end

/-- A fixed linear map. -/
@[circuit] theorem linear [DecidableEq ι] [Fintype κ] {L : (ι → ZMod p) →ₗ[ZMod p] κ → ZMod p} {m n : ℕ}
    (rows : Fintype.card κ ≤ m) (columns : Fintype.card ι ≤ n) : HasCirc (fun v => L v) (m * (n * 31536)) :=
  (((times_vector rows columns).comp₂ (const L.toMatrix') input).mono (by omega)).congr fun v => (L.toMatrix'_mulVec v).symm

@[circuit] theorem mulVecLin_eq : A.mulVecLin v = A *ᵥ v := rfl
end

@[circuit] theorem funLeft_eq (f : κ → ι) (v : ι → ZMod p) : LinearMap.funLeft (ZMod p) (ZMod p) f v = fun k => v (f k) := rfl

end Circuit
end EKEX
