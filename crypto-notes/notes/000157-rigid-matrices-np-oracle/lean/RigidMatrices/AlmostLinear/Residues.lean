import RigidMatrices.Definitions

/-!
# Matrices modulo a number

The verifier stores a matrix modulo `P` as a table of numbers below `P`, and computes with it over the natural numbers.
The proofs compute in `ZMod P`. This file passes between the three.
-/

noncomputable section

namespace RigidMatrices.AlmostLinear

open Finset Matrix

variable {l m n : Type} {P : ℕ}

/-- A matrix of numbers below `P`, read over the natural numbers. -/
def naturals (M : Matrix m n (Fin P)) : Matrix m n ℕ := M.map Fin.val

/-- The residue classes of the entries. -/
def residues (P : ℕ) (M : Matrix m n ℕ) : Matrix m n (ZMod P) := M.map Nat.cast

/-- The remainders of the entries. -/
def reduced (P : ℕ) [NeZero P] (M : Matrix m n ℕ) : Matrix m n (Fin P) := M.map (Fin.ofNat P)

/-- `V` is `M` reduced modulo `P`. -/
def Agrees (V : Matrix m n (Fin P)) (M : Matrix m n ℕ) : Prop := ∀ u v, (V u v).val = M u v % P

@[simp] theorem residues_add (A B : Matrix m n ℕ) : residues P (A + B) = residues P A + residues P B :=
  Matrix.map_add _ Nat.cast_add A B

@[simp] theorem residues_mul [Fintype m] (A : Matrix l m ℕ) (B : Matrix m n ℕ) :
    residues P (A * B) = residues P A * residues P B :=
  Matrix.map_mul (f := Nat.castRingHom _)

@[simp] theorem residues_smul (c : ℕ) (A : Matrix m n ℕ) : residues P (c • A) = (c : ZMod P) • residues P A :=
  Matrix.ext fun u v => Nat.cast_mul c (A u v)

@[simp] theorem residues_sum (I : Finset l) (A : l → Matrix m n ℕ) :
    residues P (∑ i ∈ I, A i) = ∑ i ∈ I, residues P (A i) :=
  map_sum (Nat.castAddMonoidHom (ZMod P)).mapMatrix A I

theorem agrees_iff {V : Matrix m n (Fin P)} {M : Matrix m n ℕ} :
    Agrees V M ↔ residues P (naturals V) = residues P M := by
  simp only [Agrees, ← Matrix.ext_iff, residues, naturals, map_apply, ZMod.natCast_eq_natCast_iff',
    Nat.mod_eq_of_lt (Fin.is_lt _)]

theorem Agrees.eq {V : Matrix m n (Fin P)} {M : Matrix m n ℕ} (h : Agrees V M) :
    residues P (naturals V) = residues P M :=
  agrees_iff.1 h

theorem agrees_reduced [NeZero P] (M : Matrix m n ℕ) : Agrees (reduced P M) M := fun _ _ => rfl

@[simp] theorem residues_reduced [NeZero P] (M : Matrix m n ℕ) : residues P (naturals (reduced P M)) = residues P M :=
  (agrees_reduced M).eq

/-- Every matrix of residue classes can be stored. -/
theorem exists_naturals [NeZero P] (M : Matrix m n (ZMod P)) : ∃ V : Matrix m n (Fin P), residues P (naturals V) = M :=
  ⟨.of fun u v => ⟨(M u v).val, ZMod.val_lt _⟩, Matrix.ext fun u v => ZMod.natCast_zmod_val (M u v)⟩

/-! ## The inner product of two matrices -/

variable [Fintype m] [Fintype n] {R : Type} [CommSemiring R]

/-- The sum of the products of corresponding entries, which is the trace of `Aᵀ B`. The pairing of a matrix with itself
is the square of its Frobenius norm. -/
def pairing (A B : Matrix m n R) : R := ∑ u, ∑ v, A u v * B u v

theorem pairing_eq_trace (A B : Matrix m n R) : pairing A B = (Aᵀ * B).trace := sum_comm

theorem pairing_comm (A B : Matrix m n R) : pairing A B = pairing B A := by simp only [pairing, mul_comm]

theorem pairing_smul_smul (c : R) (A B : Matrix m n R) : pairing (c • A) (c • B) = c * c * pairing A B := by
  simp only [pairing, Finset.mul_sum, Matrix.smul_apply, smul_eq_mul, mul_mul_mul_comm c (A _ _)]

theorem pairing_sum_sum [Fintype l] (c : l → R) (A B : l → Matrix n n R) :
    pairing (∑ i, c i • A i) (∑ i, c i • B i) = ∑ i, ∑ j, c i * c j * pairing (A i) (B j) := by
  simp only [pairing, Matrix.sum_apply, sum_mul_sum]
  simp only [Finset.mul_sum, sum_comm (s := (univ : Finset n)) (t := (univ : Finset l)), Matrix.smul_apply,
    smul_eq_mul, mul_mul_mul_comm (c _) (A _ _ _)]

theorem cast_pairing (A B : Matrix m n ℕ) : ((pairing A B : ℕ) : ZMod P) = pairing (residues P A) (residues P B) := by
  simp [pairing, residues]

end RigidMatrices.AlmostLinear
