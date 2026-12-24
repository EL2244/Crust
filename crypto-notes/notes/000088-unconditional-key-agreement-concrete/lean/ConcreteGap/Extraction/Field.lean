import ConcreteGap.Extraction.Defs
import Shared.Algebra.Fields.Cyclotomic

/-!
# Field elements as strings

The residues modulo a polynomial of degree `m` correspond to the strings of `m` bits, and the correspondence is linear.
-/

noncomputable section
namespace ConcreteGap
open Complexity Finset Polynomial

@[simp] theorem pad_val {n : ℕ} (x : Fin n → F2) (i : Fin n) : pad x i = x i := dite_eq_left i.2

theorem pad_of_lt {n i : ℕ} (x : Fin n → F2) (h : i < n) : pad x i = x ⟨i, h⟩ := dite_eq_left h

theorem pad_of_le {n i : ℕ} (x : Fin n → F2) (h : n ≤ i) : pad x i = 0 := dite_eq_right (by omega)

theorem pad_add {n : ℕ} (x y : Fin n → F2) : pad (x + y) = pad x + pad y := by
  funext i
  by_cases h : i < n <;> simp [pad, h]

theorem skip_add (n : ℕ) (x y : ℕ → F2) : skip n (x + y) = skip n x + skip n y := rfl

namespace Modulus
variable (P : Modulus)

theorem degree_poly : P.poly.degree = P.degree := by
  rw [poly, degree_add_eq_left_of_degree_lt (by simpa using P.degree_lower_lt), degree_X_pow]

theorem natDegree_poly : P.poly.natDegree = P.degree := natDegree_eq_of_degree_eq_some P.degree_poly

theorem toBits_mk (p : F2[X]) (i : ℕ) : P.toBits (AdjoinRoot.mk P.poly p) i = (p %ₘ P.poly).coeff i := by
  rw [toBits, AdjoinRoot.modByMonicHom_mk]

theorem ofBits_eq_mk (x : ℕ → F2) : P.ofBits x = AdjoinRoot.mk P.poly (∑ i ∈ range P.degree, monomial i (x i)) := by
  rw [← AdjoinRoot.aeval_eq, map_sum]
  exact sum_congr rfl fun i _ => by rw [aeval_monomial, Algebra.smul_def]

theorem toBits_ofBits (x : ℕ → F2) (i : ℕ) : P.toBits (P.ofBits x) i = if i < P.degree then x i else 0 := by
  have coeffs (k : ℕ) : (∑ i ∈ range P.degree, monomial i (x i)).coeff k = if k < P.degree then x k else 0 := by
    simp [finsetSum_coeff, coeff_monomial]
  rw [ofBits_eq_mk, toBits_mk, (modByMonic_eq_self_iff P.monic).2, coeffs]
  rw [degree_poly, degree_lt_iff_coeff_zero]
  exact fun k hk => by rw [coeffs, ite_eq_right (by omega)]

theorem toBits_of_le (a : P.Residue) {i : ℕ} (h : P.degree ≤ i) : P.toBits a i = 0 := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective a
  have small := degree_modByMonic_lt p P.monic
  rw [degree_poly, degree_lt_iff_coeff_zero] at small
  rw [toBits_mk, small i h]

/-- A residue is determined by its bits. -/
theorem ext_toBits {a b : P.Residue} (h : ∀ i < P.degree, P.toBits a i = P.toBits b i) : a = b := by
  refine (AdjoinRoot.mk_leftInverse P.monic).injective (Polynomial.ext fun i => ?_)
  rcases lt_or_ge i P.degree with hi | hi
  · exact h i hi
  · exact (P.toBits_of_le a hi).trans (P.toBits_of_le b hi).symm

/-- A string stands for the residue with the same first bits. -/
theorem ofBits_eq_iff {x : ℕ → F2} {a : P.Residue} : P.ofBits x = a ↔ ∀ i < P.degree, x i = P.toBits a i :=
  ⟨fun h i hi => by rw [← h, toBits_ofBits, ite_eq_left hi],
    fun h => P.ext_toBits fun i hi => by rw [toBits_ofBits, ite_eq_left hi, h i hi]⟩

@[simp] theorem ofBits_toBits (a : P.Residue) : P.ofBits (P.toBits a) = a := P.ofBits_eq_iff.2 fun _ _ => rfl

theorem ofBits_inj {x y : ℕ → F2} : P.ofBits x = P.ofBits y ↔ ∀ i < P.degree, x i = y i := by
  rw [ofBits_eq_iff]
  exact forall₂_congr fun i hi => by rw [toBits_ofBits, ite_eq_left hi]

theorem ofBits_add (x y : ℕ → F2) : P.ofBits (x + y) = P.ofBits x + P.ofBits y := by
  simp [ofBits, add_smul, sum_add_distrib]

@[simp] theorem ofBits_zero : P.ofBits 0 = 0 := by simp [ofBits]

theorem toBits_add (a b : P.Residue) (i : ℕ) : P.toBits (a + b) i = P.toBits a i + P.toBits b i := by
  simp only [toBits, map_add, coeff_add]

@[simp] theorem toBits_zero (i : ℕ) : P.toBits 0 i = 0 := by simp only [toBits, map_zero, coeff_zero]

theorem toBits_smul (c : F2) (a : P.Residue) (i : ℕ) : P.toBits (c • a) i = c * P.toBits a i := by
  simp only [toBits, map_smul, coeff_smul, smul_eq_mul]

theorem toBits_sum {ι : Type} (s : Finset ι) (a : ι → P.Residue) (i : ℕ) :
    P.toBits (∑ k ∈ s, a k) i = ∑ k ∈ s, P.toBits (a k) i := by
  simp only [toBits, map_sum, finsetSum_coeff]

theorem two_eq_zero : (2 : P.Residue) = 0 := by
  rw [← map_ofNat (algebraMap F2 P.Residue) 2]
  exact map_zero _

instance [Fact (Irreducible P.poly)] : CharP P.Residue 2 := charP_of_injective_algebraMap' F2 2

/-- The residues are the strings of `P.degree` bits. -/
def bitsEquiv : (Fin P.degree → F2) ≃ P.Residue where
  toFun x := P.ofBits (pad x)
  invFun a i := P.toBits a i
  left_inv x := by simp [toBits_ofBits]
  right_inv a := P.ofBits_eq_iff.2 fun i hi => pad_of_lt _ hi

instance : Fintype P.Residue := .ofEquiv _ P.bitsEquiv

theorem card_residue : Fintype.card P.Residue = 2 ^ P.degree := by
  rw [← Fintype.card_congr P.bitsEquiv]
  simp

theorem ofDigits_inj {a b : ℕ} (ha : a < 2 ^ P.degree) (hb : b < 2 ^ P.degree) (h : P.ofDigits a = P.ofDigits b) :
    a = b := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rcases lt_or_ge i P.degree with hi | hi
  · have := P.ofBits_inj.1 h i hi
    revert this
    cases a.testBit i <;> cases b.testBit i <;> simp
  · have := Nat.pow_le_pow_right Nat.two_pos hi
    rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]

theorem IsField.degree_pos {P : Modulus} (h : P.IsField) : 0 < P.degree :=
  P.natDegree_poly ▸ Irreducible.natDegree_pos h

/-- The trinomial `X²ᵈ + Xᵈ + 1`. -/
def cyclotomic (d : ℕ) : Modulus := ⟨2 * d, [d, 0]⟩

theorem poly_cyclotomic {d : ℕ} (hd : 0 < d) : (cyclotomic d).poly = X ^ (2 * d) + X ^ d + 1 := by
  have lower : {i ∈ range (2 * d) | i ∈ [d, 0]} = {d, 0} := by
    ext i
    simp only [mem_filter, mem_range, List.mem_cons, List.not_mem_nil, or_false, mem_insert, mem_singleton]
    omega
  change X ^ (2 * d) + ∑ i ∈ {i ∈ range (2 * d) | i ∈ [d, 0]}, X ^ i = _
  rw [lower, sum_pair hd.ne', pow_zero, add_assoc]

/-- There are explicit fields of arbitrarily large degree. -/
theorem isField_cyclotomic (h : ℕ) : (cyclotomic (3 ^ h)).IsField := by
  rw [IsField, poly_cyclotomic (by positivity)]
  exact irreducible_trinomial_two h

end Modulus
end ConcreteGap
