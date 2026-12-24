import ConcreteGap.Extraction.Defs
import Shared.Complexity.Math.F2

/-!
# The degree of a function of the position

A codeword is a function of the `r` bits of a position, and so a multilinear polynomial. The analysis of the code sorts
everything by degree.
-/

noncomputable section
namespace ConcreteGap.Code
open Complexity Finset

/-- A function from the positions to bits. -/
abbrev Word (r : ℕ) : Type := (Fin r → F2) → F2

variable {r a b d : ℕ} {f g : Word r}

/-- The product of the coordinates in `S`. -/
def monomial (S : Finset (Fin r)) : Word r := fun z => ∏ i ∈ S, z i

/-- The words of degree less than `d`. -/
def below (r d : ℕ) : Submodule F2 (Word r) := .span F2 {f | ∃ S, #S < d ∧ monomial S = f}

theorem monomial_mem {S : Finset (Fin r)} (small : #S < d) : monomial S ∈ below r d := Submodule.subset_span ⟨S, small, rfl⟩

theorem below_le {U : Submodule F2 (Word r)} (h : ∀ S, #S < d → monomial S ∈ U) : below r d ≤ U :=
  Submodule.span_le.2 fun _ ⟨S, small, eq⟩ => eq ▸ h S small

theorem below_mono (le : a ≤ b) : below r a ≤ below r b := below_le fun _ small => monomial_mem (small.trans_le le)

theorem monomial_apply (S : Finset (Fin r)) (z : Fin r → F2) : monomial S z = ∏ i, if i ∈ S then z i else 1 :=
  (Fintype.prod_ite_mem S z).symm

theorem monomial_mul (S T : Finset (Fin r)) : monomial S * monomial T = monomial (S ∪ T) := by
  funext z
  simp only [Pi.mul_apply, monomial_apply, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [hS, hT, F2.mul_self]

theorem monomial_empty : monomial (∅ : Finset (Fin r)) = 1 := rfl

theorem const_mem_below (c : F2) (pos : 0 < d) : (c • 1 : Word r) ∈ below r d :=
  Submodule.smul_mem _ c (monomial_mem (S := ∅) pos)

/-- Degrees add. -/
theorem mul_mem_below (hf : f ∈ below r a) (hg : g ∈ below r b) (le : a = 0 ∨ b = 0 ∨ a + b ≤ d + 1) : f * g ∈ below r d := by
  refine below_le (U := (below r d).comap (LinearMap.mulRight F2 g)) (fun S hS => ?_) hf
  refine below_le (U := (below r d).comap (LinearMap.mulLeft F2 (monomial S))) (fun T hT => ?_) hg
  change monomial S * monomial T ∈ below r d
  rw [monomial_mul]
  exact monomial_mem ((card_union_le S T).trans_lt (by omega))

/-- The coefficient of a monomial is the sum over a subcube. -/
def coefficient (S : Finset (Fin r)) : Word r →ₗ[F2] F2 where
  toFun f := ∑ z, (∏ i, if i ∈ S then 1 else 1 + z i) * f z
  map_add' f g := by simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' c f := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum, mul_left_comm]

theorem coefficient_monomial (S T : Finset (Fin r)) : coefficient S (monomial T) = if S = T then 1 else 0 := by
  have factor (i : Fin r) :
      ∑ c : F2, (if i ∈ S then 1 else 1 + c) * (if i ∈ T then c else 1) = if i ∈ S ↔ i ∈ T then 1 else 0 := by
    by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp only [hS, hT] <;> decide
  change ∑ z : Fin r → F2, (∏ i, if i ∈ S then 1 else 1 + z i) * monomial T z = _
  simp only [monomial_apply, ← prod_mul_distrib]
  rw [← Fintype.prod_sum fun i (c : F2) => (if i ∈ S then 1 else 1 + c) * if i ∈ T then c else 1]
  simp only [factor, prod_boole, mem_univ, forall_const, Finset.ext_iff]

theorem coefficient_eq_zero {S : Finset (Fin r)} (h : f ∈ below r #S) : coefficient S f = 0 :=
  below_le (U := LinearMap.ker (coefficient S))
    (fun T small => (coefficient_monomial S T).trans (ite_eq_right fun same => by rw [same] at small; omega)) h

/-- A word of degree less than `r` has an even number of ones. -/
theorem sum_eq_zero_of_mem_below (h : f ∈ below r r) : ∑ z, f z = 0 := by
  simpa [coefficient] using coefficient_eq_zero (S := univ) (f := f) (by simpa using h)

end ConcreteGap.Code
