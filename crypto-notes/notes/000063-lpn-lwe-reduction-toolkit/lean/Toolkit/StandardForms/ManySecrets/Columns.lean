import Toolkit.Background
import Toolkit.Statements.StandardForms
/-! Given the matrix, the columns of `A S + E` are independent vectors of labels, and anyone can draw a fresh one. -/
namespace Toolkit.ManySecrets
noncomputable section
open Classical Cryptography Law Matrix
variable {R : Type} [Ring R] [Finite R] {n m ℓ : ℕ} (σ : Law (Fin n → R)) (χ : Law (Fin m → R))

/-- The labels for the matrix `A`, with a fresh secret and a fresh error. -/
def labels (A : Matrix (Fin m) (Fin n) R) : Law (Fin m → R) := do
  let s ← σ
  let e ← χ
  pure (A *ᵥ s + e)

/-- The problem with one secret: given the matrix, tell its labels from a uniform vector. -/
theorem one_secret_eq :
    NoisyEquations.decision ⟨unif _, σ, χ⟩ = ⟨joint (unif _) (labels σ χ), joint (unif _) fun _ => unif _⟩ := rfl

/-- The problem with many secrets: given the matrix, tell independent columns of labels from a uniform matrix. -/
theorem many_secrets_eq : vsUniform (NoisyEquations.manySecrets ⟨unif _, σ, χ⟩ ℓ)
    = ⟨joint (unif _) fun A => columns (Fin ℓ) (labels σ χ A), joint (unif _) fun _ => unif _⟩ := by
  refine Decision.ext ?_ joint_uniform.symm
  simp only [columns, labels, iid, bind_eq, pure_eq, pi_bind, pi_pure]
  rfl

/-- Keep the matrix and column `j` of the labels. -/
def keepColumn (j : Fin ℓ) (x : Matrix (Fin m) (Fin n) R × Matrix (Fin m) (Fin ℓ) R) : Samples R (Fin m) (Fin n) :=
  (x.1, fun i => x.2 i j)

/-- One of many independent columns has the distribution of a single one. -/
theorem keepColumn_joint (j : Fin ℓ) (κ : Matrix (Fin m) (Fin n) R → Law (Fin m → R)) :
    ((joint (unif _) fun A => columns (Fin ℓ) (κ A)) >>= fun x => pure (keepColumn j x)) = joint (unif _) κ := by
  refine Law.ext' fun F => ?_
  simp only [joint, columns, ex_bind', ex_map, ex_pure']
  exact ex_congr _ fun A => ex_pi_apply (fun _ => κ A) j fun b => F (A, b)

variable {σ χ} {B : Operations} {c c' : ℕ}

theorem keepColumn_program (j : Fin ℓ) : Computes B (keepColumn (R := R) (n := n) (m := m) j) m := by
  unfold keepColumn
  exact (Computes.pair Computes.id.fst (Computes.array (c := 0) fun _ => Computes.id.snd.entry)).le (by cost)

theorem labels_program [Arith B R] (secret : Draws B σ c) (error : Draws B χ c') :
    Program B (labels σ χ) (2 * m * n + 4 * m + c + c' + 2) :=
  ((Program.draw secret).bind ((Program.draw error).bind
    ((Computes.id.fst.fst.mulVec Computes.id.fst.snd).addVec Computes.id.snd))).le (by cost)

end
end Toolkit.ManySecrets
