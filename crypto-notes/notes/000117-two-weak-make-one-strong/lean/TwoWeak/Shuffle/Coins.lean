import Mathlib
import Shared.Algebra.Codes.Independence
import Shared.Algebra.Fields.Defs
import Shared.Complexity.Circuit.Bool

/-!
# `k`-wise independent coins, by a circuit of size linear in `k`

Identify the strings of `m` bits with the field of `2 ^ m` elements. The values of a random polynomial of degree less than `k`
are `k`-wise independent, and so are their first bits. Horner's rule evaluates the polynomial with `k` multiplications.
-/

noncomputable section
namespace TwoWeak.Shuffle
open Complexity Finset
variable {ι F : Type} [Fintype ι] [Field F] [Algebra F2 F]

/-- The number of gates for a multiplication and an addition in the field of `2 ^ m` elements. -/
def hornerStep (m : ℕ) : ℕ := m * (m * (2 * m + 1) + m) + m

/-- In any basis, each bit of a product is a bilinear form in the bits of the factors. -/
theorem hasCirc_mul (e : (ι → F2) ≃ₗ[F2] F) :
    HasCirc (fun p : (ι → F2) × (ι → F2) => e.symm (e p.1 * e p.2))
      (Fintype.card ι * (Fintype.card ι * (2 * Fintype.card ι + 1) + Fintype.card ι)) := by
  classical
  have expand (x : ι → F2) : e x = ∑ i, x i • e (Pi.single i 1) := by
    simp only [← map_smul, ← map_sum]
    exact congrArg e (funext fun j => by simp [Pi.single_apply])
  have term (i j : ι) :
      HasCirc (fun p : (ι → F2) × (ι → F2) => (p.1 i * p.2 j) • e.symm (e (Pi.single i 1) * e (Pi.single j 1))) _ :=
    (IsProj.op (· * ·) (by fun_prop) (by fun_prop)).smul (IsProj.hasCirc (s := 0) (by fun_prop))
  refine ((HasCirc.sum univ fun i _ => .sum univ fun j _ => term i j).congr fun p => ?_).mono (le_of_eq ?_)
  · rw [expand p.1, expand p.2, sum_mul_sum]
    simp only [smul_mul_smul_comm, map_sum, map_smul]
  · simp only [len_fun, len_F2, card_univ]
    ring

/-- Horner's rule. -/
theorem hasCirc_polynomial (e : (ι → F2) ≃ₗ[F2] F) : ∀ {k : ℕ} (c : Fin k → F),
    HasCirc (fun x => e.symm (∑ j, c j * e x ^ (j : ℕ))) (k * hornerStep (Fintype.card ι))
  | 0, _ => (IsProj.hasCirc (f := fun _ => 0) (by fun_prop)).congr fun _ => by simp
  | k + 1, c => by
    have product := (hasCirc_mul e).comp₂ (φ := fun p q => e.symm (e p * e q)) (hasCirc_polynomial e (Fin.tail c))
      (IsProj.hasCirc (s := 0) (f := fun x => x) (by fun_prop))
    have constant : HasCirc (fun _ : ι → F2 => e.symm (c 0)) 0 := IsProj.hasCirc (by fun_prop)
    refine ((constant.add product).congr fun x => ?_).mono (le_of_eq ?_)
    · simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, pow_zero, pow_succ, mul_one, map_add, e.apply_symm_apply,
        sum_mul, mul_assoc, Fin.tail]
    · simp only [len_fun, len_F2, hornerStep]
      ring

/-- Some `k`-wise independent function from strings to bits has circuits of size linear in `k`. -/
theorem exists_kWiseUniform_hasCirc (ι : Type) [Fintype ι] [Nonempty ι] (k : ℕ) :
    ∃ μ : Law ((ι → Bool) → Bool), μ.KWiseUniform k ∧ ∀ c ∈ μ.support, HasCirc c (k * hornerStep (Fintype.card ι)) := by
  obtain ⟨first⟩ := ‹Nonempty ι›
  obtain ⟨F, _, _, _, ⟨e⟩⟩ : ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : Algebra F2 F), Nonempty ((ι → F2) ≃ₗ[F2] F) :=
    ⟨GaloisField 2 (Fintype.card ι), inferInstance, .ofFinite _, inferInstance,
      ⟨.ofFinrankEq _ _ (by rw [GaloisField.finrank 2 Fintype.card_ne_zero, Module.finrank_pi])⟩⟩
  let firstBit : F →+ Bool := .mk' (fun y => F2.toBool (e.symm y first)) fun y y' => by
    rw [map_add, Pi.add_apply]
    generalize e.symm y first = a, e.symm y' first = b
    revert a b
    decide
  refine ⟨_, LinearCode.kWiseUniform_map_polynomial firstBit (fun b => ⟨e fun _ => F2.ofBool b, by simp [firstBit]⟩)
    (α := fun x : ι → Bool => e fun i => F2.ofBool (x i))
    (fun x y same => funext fun i => by simpa using congrArg F2.toBool (congrFun (e.injective same) i)) k, fun _ mem => ?_⟩
  obtain ⟨c, -, rfl⟩ := Law.mem_support_map.1 mem
  exact IsProj.comp_circ (g := fun y : ι → F2 => F2.toBool (y first)) (by fun_prop) <|
    (hasCirc_polynomial e c).comp_proj (f := fun (x : ι → Bool) i => F2.ofBool (x i)) (by fun_prop)

end TwoWeak.Shuffle
