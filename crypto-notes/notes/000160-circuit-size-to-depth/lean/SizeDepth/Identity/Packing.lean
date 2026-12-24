import SizeDepth.Identity.Degree
import Shared.Algebra.Fields.Basic
import Shared.Complexity.Math.F2

/-!
# Bits as field elements, and interpolation on a line

Following Cook and Mertz, `u` bits are packed into a field of order `2 ^ (2u)`, from which they are unpacked by additive
polynomials of degree only `2 ^ (u - 1)`. That leaves room for a polynomial of degree `2 ^ u` in the bits to work on
ciphertexts: its value at `x` is the sum of its values at `x + λ r` over the nonzero scalars `λ`.
-/

noncomputable section

namespace SizeDepth

open Complexity Finset Module Polynomial

section
variable {F σ : Type} [Field F]

/-- The function `g` is given by a polynomial of degree at most `d`. -/
def IsPolynomial (d : ℕ) (g : F → F) : Prop := ∃ p : F[X], p.natDegree ≤ d ∧ ∀ z, g z = p.eval z

variable [Algebra F2 F]

/-- **Interpolation** (Lemma 5.1). The value at one point of a line is the sum of the values at the others. -/
theorem IsPolynomial.sum_units [Fintype F] [DecidableEq F] {d : ℕ} {g : F → F} (h : IsPolynomial d g)
    (low : d < Fintype.card F - 1) : ∑ c : Fˣ, g c = g 0 := by
  obtain ⟨p, deg, eq⟩ := h
  have total : ∑ z, g z = 0 := by
    simp only [eq, eval_eq_sum_range]
    rw [sum_comm]
    refine sum_eq_zero fun i hi => ?_
    rw [← mul_sum, FiniteField.sum_pow_lt_card_sub_one _ i (by have := mem_range.1 hi; omega), mul_zero]
  have rest : ∑ c : Fˣ, g c = ∑ z : {z : F // z ≠ 0}, g z := unitsEquivNeZero.sum_comp fun z => g z.val
  rw [Fintype.sum_eq_add_sum_subtype_ne g 0, ← rest] at total
  rw [← add_add_cancel_left (g 0) (∑ c : Fˣ, g c), total, add_zero]

/-- A polynomial of degree `D` along a curve of degree `d`. -/
theorem DegreeLE.isPolynomial {S : Set σ} {w : σ → ℕ} {D d : ℕ} {Ψ : MvPolynomial σ F2} (h : DegreeLE S w D Ψ)
    (pos : ∀ i, 0 < w i) {a : F → σ → F} (curve : ∀ i, IsPolynomial d (a · i)) :
    IsPolynomial (D * d) fun z => MvPolynomial.aeval (a z) Ψ := by
  choose p deg eq using curve
  have low := (Ψ.totalDegree_map_le (algebraMap F2 F)).trans (h.totalDegree_le pos)
  refine ⟨_, MvPolynomial.aeval_natDegree_le _ low p deg, fun z => ?_⟩
  rw [← coe_aeval_eq_eval, MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_map_algebraMap]
  simp only [coe_aeval_eq_eval, ← eq]

/-- The polynomial `z + z² + z⁴ + ⋯` with `u` terms. On the subfield of order `2 ^ u` it is the trace. -/
def tr (u : ℕ) : F →ₗ[F2] F :=
  have : CharP F 2 := charP_of_injective_algebraMap (algebraMap F2 F).injective 2
  F2.linearMap <| .mk' (fun z => ∑ c ∈ range u, z ^ 2 ^ c) fun _ _ => by simp [add_pow_char_pow, sum_add_distrib]

theorem tr_apply (u : ℕ) (z : F) : tr u z = ∑ c ∈ range u, z ^ 2 ^ c := rfl

end

/-- A field `F` of order `2 ^ (2u)` with a basis `β` that starts with 1, and two families of `u` elements that are dual to each
other under `tr`. -/
structure Packing (u : ℕ) [NeZero u] where
  F : Type
  [field : Field F]
  [fintype : Fintype F]
  [decEq : DecidableEq F]
  [algebra : Algebra F2 F]
  β : Basis (Fin (2 * u)) F2 F
  β_zero : β 0 = 1
  (e dual : Fin u → F)
  tr_dual_mul : ∀ i i', tr u (dual i * e i') = if i = i' then 1 else 0

namespace Packing

attribute [instance] field fintype decEq algebra

variable {u : ℕ} [NeZero u] (P : Packing u)

/-- The bits of a field element. -/
def bit (q : Fin (2 * u)) : P.F →ₗ[F2] F2 := P.β.coord q

def pack (x : Fin u → F2) : P.F := ∑ i, x i • P.e i

/-- Unpacking is defined on the whole field, where it yields "bits" that are field elements. -/
def unpack (i : Fin u) : P.F →ₗ[F2] P.F := tr u ∘ₗ LinearMap.mulLeft F2 (P.dual i)

/-- A linear map is given by its matrix. -/
theorem sum_bit_smul {M : Type} [AddCommGroup M] [Module F2 M] (f : P.F →ₗ[F2] M) (z : P.F) :
    ∑ q, P.bit q z • f (P.β q) = f z := by
  conv_rhs => rw [← P.β.sum_repr z, map_sum]
  exact sum_congr rfl fun _ _ => (map_smul ..).symm

theorem eq_zero_iff {z : P.F} : z = 0 ↔ ∀ q, P.bit q z = 0 := P.β.forall_coord_eq_zero_iff.symm

theorem bit_algebraMap (b : F2) : P.bit 0 (algebraMap F2 P.F b) = b := by
  simp [Algebra.algebraMap_eq_smul_one, ← P.β_zero, bit]

theorem bit_div (p : Fin (2 * u)) (z c : P.F) : P.bit p (z / c) = ∑ q, P.bit p (P.β q / c) * P.bit q z := by
  simpa [div_eq_inv_mul, mul_comm] using (P.sum_bit_smul (P.bit p ∘ₗ LinearMap.mulLeft F2 c⁻¹) z).symm

theorem bit_pack (q : Fin (2 * u)) (x : Fin u → F2) : P.bit q (P.pack x) = ∑ i, P.bit q (P.e i) * x i := by
  simp [pack, mul_comm]

/-- Lemma 6.5 (a). -/
theorem unpack_pack (i : Fin u) (x : Fin u → F2) : P.unpack i (P.pack x) = algebraMap F2 P.F (x i) := by
  have (i' : _) : P.unpack i (P.e i') = if i = i' then 1 else 0 := P.tr_dual_mul i i'
  simp [pack, this, Algebra.algebraMap_eq_smul_one]

/-- Lemma 6.5 (b), along a line. -/
theorem isPolynomial_unpack (i : Fin u) (x r : P.F) : IsPolynomial (2 ^ (u - 1)) fun c => P.unpack i (x + c * r) := by
  refine ⟨∑ k ∈ range u, (C (P.dual i * r) * X + C (P.dual i * x)) ^ 2 ^ k,
    natDegree_sum_le_of_forall_le _ _ fun k hk => ?_, fun c => ?_⟩
  · refine natDegree_pow_le.trans ((Nat.mul_le_mul_left _ natDegree_linear_le).trans ?_)
    rw [mul_one]
    exact Nat.pow_le_pow_right two_pos (by have := mem_range.1 hk; omega)
  · simp only [eval_finsetSum, unpack, LinearMap.comp_apply, tr_apply]
    refine sum_congr rfl fun k _ => ?_
    simp only [eval_pow, eval_add, eval_mul, eval_C, eval_X, LinearMap.mulLeft_apply]
    ring

/-- The field is large enough to interpolate a polynomial of degree `2 ^ u` in the unpacked bits. -/
theorem degree_lt_card : 2 ^ u * 2 ^ (u - 1) < Fintype.card P.F - 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne u)
  have : 0 < 2 ^ n * 2 ^ n := by positivity
  have left : 2 ^ (n + 1) * 2 ^ n = 2 * (2 ^ n * 2 ^ n) := by ring
  have right : 2 ^ (2 * (n + 1)) = 4 * (2 ^ n * 2 ^ n) := by ring
  simp only [Module.card_fintype P.β, ZMod.card, Fintype.card_fin, Nat.succ_eq_add_one, Nat.add_sub_cancel]
  omega

end Packing

end SizeDepth
