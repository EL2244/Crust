import DecodingToLWE.Preliminaries.PolynomialBounds
import Shared.Algebra.Counting.RandomMatrix
import Shared.Complexity.Circuit.Bool
import Shared.Cryptography.Noise.Circuits
import Shared.Probability.Uniform

/-! # Inverting a matrix modulo a power of two

A uniform square matrix is invertible with probability at least 1/4, since it is enough to be invertible modulo 2. Its inverse is
one of its powers, which a circuit finds by repeated squaring. -/

noncomputable section
namespace DecodingToLWE.ShortVectors
open Complexity Cryptography Matrix
variable {u n : ℕ}

/-- Any `u` columns of a uniform matrix with `u` rows are often invertible. -/
theorem pr_invertible {J : ℕ} (pos : J ≠ 0) {columns : Fin u → Fin n} (distinct : Function.Injective columns) :
    1 / 4 ≤ (unif (Matrix (Fin u) (Fin n) (ZMod (2 ^ J)))).pr fun H => IsUnit (H.submatrix id columns).det := by
  let parity : ZMod (2 ^ J) →+* F2 := ZMod.castHom (dvd_pow_self 2 pos) _
  have odd (x : ZMod (2 ^ J)) (h : parity x ≠ 0) : IsUnit x := by
    obtain ⟨a, rfl⟩ := ZMod.natCast_zmod_surjective x
    rw [map_natCast, Ne, ZMod.natCast_eq_zero_iff] at h
    exact (ZMod.isUnit_natCast_iff_not_dvd_pow Nat.prime_two (Nat.pos_of_ne_zero pos)).2 h
  let reduce : Matrix (Fin u) (Fin n) (ZMod (2 ^ J)) →+ Matrix (Fin u) (Fin u) F2 :=
    .mk' (fun H => (H.submatrix id columns).map parity) fun _ _ => Matrix.ext fun _ _ => parity.map_add _ _
  have onto : Function.Surjective reduce := fun A => by
    refine ⟨of fun i => Function.extend columns (fun j => ((A i j).val : ZMod (2 ^ J))) 0, Matrix.ext fun i j => ?_⟩
    show parity (Function.extend columns (fun j => ((A i j).val : ZMod (2 ^ J))) 0 (columns j)) = A i j
    rw [distinct.extend_apply, map_natCast, ZMod.natCast_zmod_val]
  refine (quarter_lt_pr_isUnit (K := F2) (n := Fin u)).le.trans ?_
  rw [← law_of_surjective reduce onto]
  refine (unif _).pr_mono (E := fun H => IsUnit (reduce H)) fun H unit => odd _ ?_
  rw [parity.map_det]
  exact ((isUnit_iff_isUnit_det _).1 unit).ne_zero

variable {R : Type} [CommRing R] [Bits R] {a K : ℕ}

/-- Repeated squaring. -/
theorem hasCirc_matrix_pow (ring : RingCirc R a) (k : ℕ) :
    ∀ e < 2 ^ k, HasCirc (fun A : Matrix (Fin u) (Fin u) R => A ^ e) (k * (4 * a * u ^ 3)) := by
  induction k with
  | zero => exact fun e small => (IsProj.const 1).hasCirc.congr fun A => by rw [show e = 0 by omega, pow_zero]
  | succ k ih =>
    intro e small
    have size := (Fintype.card_fin u).le
    have self : HasCirc (fun A : Matrix (Fin u) (Fin u) R => A) 0 := IsProj.id.hasCirc
    have last : HasCirc (fun A : Matrix (Fin u) (Fin u) R => A ^ (e % 2)) 0 := by
      rcases Nat.mod_two_eq_zero_or_one e with digit | digit <;> rw [digit]
      exacts [(IsProj.const 1).hasCirc.congr pow_zero, self.congr pow_one]
    have rest := (ih (e / 2) (by omega)).comp (ring.matrixMul size size size self self)
    exact ((ring.matrixMul size size size rest last).mono (le_of_eq (by ring))).congr fun A => by
      rw [← pow_two, ← pow_mul, ← pow_add, Nat.div_add_mod]

/-- The inverse is the power g - 1, where g is the order of the group. The number `K` bounds all sizes. -/
theorem hasCirc_inverse [Fintype R] [Faithful R] (ring : RingCirc R a) (two : 2 ≤ K) (ha : a ≤ K ^ 5) (hR : len R ≤ K)
    (hu : u ≤ K) : HasCirc (fun A : Matrix (Fin u) (Fin u) R => A⁻¹) (K ^ 30) := by
  classical
  let Square := Matrix (Fin u) (Fin u) R
  have pos : 0 < Fintype.card Squareˣ := Fintype.card_pos
  have few := (Fintype.card_le_of_injective _ (Units.val_injective (α := Square))).trans card_le_two_pow_len
  have power := hasCirc_matrix_pow (u := u) ring (len Square) (Fintype.card Squareˣ - 1) (by omega)
  have size := (Fintype.card_fin u).le
  have product := ring.matrixMul size size size power ((IsProj.id (α := Square)).hasCirc (s := 0))
  have checked := (product.decideEq ((IsProj.const (1 : Square)).hasCirc (s := 0))).ifThenElse power
    ((IsProj.const (0 : Square)).hasCirc (s := 0))
  refine (checked.mono (by simp only [Square, len_matrix]; poly)).congr fun A => ?_
  split_ifs with inverse
  · exact inv_eq_left_inv inverse
  refine nonsing_inv_apply_not_isUnit _ fun unit => inverse ?_
  obtain ⟨U, rfl⟩ := (isUnit_iff_isUnit_det A).2 unit
  rw [← pow_succ, Nat.sub_add_cancel pos]
  exact congrArg Units.val (pow_card_eq_one (x := U))

end DecodingToLWE.ShortVectors
