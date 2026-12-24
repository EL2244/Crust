import BeyondAlekhnovich.Conventions.Pseudorandom

/-!
# Sums of independent noise, and noisy combinations

For laws on a vector space, `μ + ν` is the law of the sum of two independent samples, and so `k • μ` is the law of the
sum of `k` independent samples from `μ`.
-/

noncomputable section
namespace BeyondAlekhnovich
open Complexity Cryptography Filter Shared

section
variable {ι κ V W : Type} [AddCommGroup V] [AddCommGroup W]

scoped instance : Add (Law V) := ⟨fun μ ν => μ.bind fun a => ν.map (a + ·)⟩
scoped instance : Zero (Law V) := ⟨Law.pure 0⟩

theorem ex_add_law (μ ν : Law V) (φ : V → ℝ) : (μ + ν).ex φ = μ.ex fun a => ν.ex fun b => φ (a + b) := rfl
theorem ex_zero_law (φ : V → ℝ) : (0 : Law V).ex φ = φ 0 := rfl

scoped instance : AddCommMonoid (Law V) where
  add_assoc _ _ _ := Law.ext' fun _ => by simp only [ex_add_law, add_assoc]
  zero_add _ := Law.ext' fun _ => by simp only [ex_add_law, ex_zero_law, zero_add]
  add_zero _ := Law.ext' fun _ => by simp only [ex_add_law, ex_zero_law, add_zero]
  add_comm μ ν := Law.ext' fun _ => (μ.ex_comm ν _).trans (by simp only [ex_add_law, Law.ex_pure, add_comm])
  nsmul := nsmulRec

theorem sum_law [Finite ι] (s : Finset ι) (μ : ι → Law V) : ∑ i ∈ s, μ i = (Law.pi μ).map fun x => ∑ i ∈ s, x i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Law.map_const ..).symm
  | insert a s ha ih =>
    have rest (x : ι → V) (v : V) : ∑ i ∈ s, Function.update x a v i = ∑ i ∈ s, x i :=
      Finset.sum_congr rfl fun i hi => Function.update_of_ne (fun e => ha (by rwa [e] at hi)) ..
    refine Law.ext' fun φ => ?_
    rw [Finset.sum_insert ha, ih, Law.ex_map, Law.ex_pi_update μ a]
    simp only [ex_add_law, Law.ex_map, Finset.sum_insert ha, rest, Function.update_self]
    exact Law.ex_comm ..

theorem card_smul_law (ι : Type) [Fintype ι] (μ : Law V) : Fintype.card ι • μ = (μ.iid ι).map fun x => ∑ i, x i := by
  rw [← sum_law, Finset.sum_const, Finset.card_univ]

variable [Module F2 V] [Module F2 W] [Fintype κ]

theorem map_add_law (Λ : V →ₗ[F2] W) (μ ν : Law V) : (μ + ν).map Λ = μ.map Λ + ν.map Λ :=
  Law.ext' fun _ => by simp only [ex_add_law, Law.ex_map, map_add]

/-- `T(s)` is a linear function of `s`. -/
@[scoped simp] theorem linearCombination_eq_combine (T : κ → V) (s : κ → F2) :
    Fintype.linearCombination F2 T s = combine T s := rfl

/-- The law of `(T, T(s) + E)` for independent `T` from `lists`, uniform `s`, and `E` from `noise`. -/
def noisy (lists : Law (κ → V)) (noise : Law V) : Law ((κ → V) × V) :=
  lists.bind fun T => (unif (κ → F2)).bind fun s => noise.map fun E => (T, combine T s + E)

end

/-- `T(s) + E` is pseudorandom given `T`, where the list, the uniform secret and the noise are independent. -/
def Hides {κ V : ℕ → Type} [∀ n, Fintype (κ n)] [∀ n, AddCommGroup (V n)] [∀ n, Module F2 (V n)] [∀ n, Bits (V n)]
    [∀ n, Finite (V n)] (lists : ∀ n, Law (κ n → V n)) (noise : ∀ n, Law (V n)) : Prop :=
  LooksUniformGiven fun n => noisy (lists n) (noise n)

end BeyondAlekhnovich
