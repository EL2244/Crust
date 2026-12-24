import Shared.Probability.Basic

/-!
# Sums of independent random variables

For distributions on a commutative monoid, `μ + ν` is the distribution of the sum of independent samples, and `t • μ` that
of the sum of `t` independent samples from `μ`. So the distributions form a commutative monoid themselves.
-/

noncomputable section
namespace WorstCaseCodes

variable {ι A B : Type} [AddCommMonoid A] [AddCommMonoid B]

scoped instance : Zero (Law A) := ⟨.pure 0⟩
scoped instance : Add (Law A) := ⟨fun μ ν => μ.bind fun a => ν.map fun b => a + b⟩

theorem zero_def : (0 : Law A) = .pure 0 := rfl
theorem add_def (μ ν : Law A) : μ + ν = μ.bind fun a => ν.map fun b => a + b := rfl

@[simp] theorem zero_ex (φ : A → ℝ) : (0 : Law A).ex φ = φ 0 := rfl
theorem add_ex (μ ν : Law A) (φ : A → ℝ) : (μ + ν).ex φ = μ.ex fun a => ν.ex fun b => φ (a + b) := rfl

scoped instance : AddCommMonoid (Law A) where
  add_assoc _ _ _ := Law.ext' fun _ => by simp only [add_ex, add_assoc]
  zero_add _ := Law.ext' fun _ => by simp only [add_ex, zero_ex, zero_add]
  add_zero _ := Law.ext' fun _ => by simp only [add_ex, zero_ex, add_zero]
  add_comm μ ν := Law.ext' fun _ => by simp only [add_ex, μ.ex_comm ν, add_comm]
  nsmul := nsmulRec

/-- An additive map takes a sum of independent variables to a sum of independent variables. -/
theorem add_map (μ ν : Law A) {f : A → B} (hf : ∀ a b, f (a + b) = f a + f b) : (μ + ν).map f = μ.map f + ν.map f :=
  Law.ext' fun _ => by simp only [Law.ex_map, add_ex, hf]

/-- A uniform element stays uniform when anything independent is added to it. -/
@[simp] theorem unif_add {G : Type} [AddCommGroup G] [Finite G] (μ : Law G) : unif G + μ = unif G := by
  rw [add_comm, add_def]
  exact (μ.bind_congr law_add_left).trans (μ.bind_const _)

section Vectors
variable [Finite ι]

/-- Vectors with independent coordinates are added coordinate by coordinate. -/
theorem pi_add (μ ν : ι → Law A) : Law.pi μ + Law.pi ν = Law.pi fun i => μ i + ν i := by
  simp only [add_def, Law.pi_bind, Law.pi_map]
  rfl

theorem nsmul_pi (t : ℕ) (μ : ι → Law A) : t • Law.pi μ = Law.pi fun i => t • μ i := by
  induction t with
  | zero => simp only [zero_nsmul, zero_def, Law.pi_pure]; rfl
  | succ t ih => simp only [succ_nsmul, ih, pi_add]

end Vectors

theorem nsmul_eq_iid (t : ℕ) (μ : Law A) : t • μ = (μ.iid (Fin t)).map fun x => ∑ i, x i := by
  induction t with
  | zero => simp [zero_def]
  | succ t ih =>
    rw [succ_nsmul', ih]
    refine Law.ext' fun φ => ?_
    simp only [Law.iid, Law.pi_finCons (n := t), add_ex, Law.ex_map, Law.ex_bind, Fin.sum_univ_succ, Fin.cons_zero,
      Fin.cons_succ]

end WorstCaseCodes
