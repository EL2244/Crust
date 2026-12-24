import Toolkit.Background.Probability.Uniform
import Shared.Cryptography.Noise.UniformMatrices
/-! Independent draws, and matrices with independent columns. -/
namespace Toolkit
noncomputable section
open Classical Law Matrix

section
variable {α ι k m : Type} [Fintype ι] [Fintype k] [Fintype m]

/-- Pull coordinate `j` out of a product: draw it first, then plant it. -/
theorem pi_plant [DecidableEq ι] (μ : ι → Law α) (j : ι) (ν : Law α) :
    pi (Function.update μ j ν) = ν >>= fun x => pi (Function.update μ j (pure x)) := by
  have update (ρ : Law α) := pi_update (A := fun _ => α) μ j ρ
  simp only [update]
  exact bind_comm (pi μ) ν _

/-- Distinct coordinates of independent draws are independent draws. -/
theorem iid_comp {f : k → m} (hf : Function.Injective f) (ψ : Law α) : (ψ.iid m).map (· ∘ f) = ψ.iid k :=
  pi_map_comp _ hf

/-- Distinct coordinates of a uniform vector are uniform. -/
theorem uniform_comp [Finite α] [Nonempty α] {f : k → m} (hf : Function.Injective f) :
    (unif (m → α)).map (· ∘ f) = unif (k → α) := by
  rw [unif_fun, unif_fun, iid_comp hf]

open Finset in
/-- At least `t` of the independent draws are bad. -/
theorem pr_many_le (μ : Law α) (bad : α → Prop) [DecidablePred bad] {p θ : ℝ} (hp : μ.pr bad ≤ p) (hθ : 1 ≤ θ) (t : ℕ) :
    ((μ.iid ι).pr fun v => t ≤ #{i | bad (v i)}) ≤ (1 + p * (θ - 1)) ^ Fintype.card ι / θ ^ t := by
  have θ0 : 0 < θ := by linarith
  calc _ ≤ (μ.iid ι).pr fun v => θ ^ t ≤ ∏ i, if bad (v i) then θ else 1 := pr_mono _ fun v many => by
        rw [prod_ite, prod_const, prod_const_one, mul_one]
        exact pow_le_pow_right₀ hθ many
    _ ≤ (μ.ex fun x => if bad x then θ else 1) ^ Fintype.card ι / θ ^ t := by
      rw [← card_univ, ← prod_const, ← ex_pi_prod (fun _ : ι => μ)]
      exact pr_ge_le _ (fun _ => by positivity) (by positivity)
    _ ≤ _ := by
      gcongr
      · exact μ.const_le_ex fun _ => by positivity
      · rw [ex_ite]; nlinarith

theorem conv_pi [Add α] (μ ν : ι → Law α) : conv (pi μ) (pi ν) = pi fun i => conv (μ i) (ν i) := by
  simp only [conv, bind_eq, pure_eq, pi_bind, pi_pure]; rfl

end

/-! ## A public value and a draw that depends on it -/

/-- A public value `a` and a draw from `κ a`. -/
def joint {A Y : Type} (𝒜 : Law A) (κ : A → Law Y) : Law (A × Y) := do
  let a ← 𝒜
  let y ← κ a
  pure (a, y)

theorem joint_uniform {A Y : Type} [Finite A] [Nonempty A] [Finite Y] [Nonempty Y] :
    joint (unif A) (fun _ => unif Y) = unif (A × Y) := unif_prod_unif

/-! ## Random matrices -/

variable {R m n k l : Type} [Ring R] [Finite R] [Fintype m] [Fintype n] [Fintype k] [Fintype l]

theorem transpose_uniform : (unif (Matrix m n R)).map transpose = unif (Matrix n m R) :=
  law_bijective (transposeAddEquiv m n R).bijective

/-- Distinct rows and columns of a uniform matrix form a uniform matrix. -/
theorem submatrix_uniform {f : k → m} {g : l → n} (hf : Function.Injective f) (hg : Function.Injective g) :
    (unif (Matrix m n R)).map (·.submatrix f g) = unif (Matrix k l R) := Cryptography.Noise.law_submatrix hf hg

/-- The two blocks of rows of a uniform matrix are uniform and independent. -/
theorem ex_rows (F : Matrix k n R → Matrix m n R → ℝ) :
    ((unif (Matrix (k ⊕ m) n R)).ex fun A => F (A.submatrix Sum.inl id) (A.submatrix Sum.inr id))
      = (unif _).ex fun A₁ => (unif _).ex fun A₂ => F A₁ A₂ := by
  rw [← ex_unif_pair fun p : Matrix k n R × Matrix m n R => F p.1 p.2]
  exact ex_unif_onto (fun A : Matrix (k ⊕ m) n R => (A.submatrix Sum.inl id, A.submatrix Sum.inr id))
    (fun _ _ => rfl) (fun p => ⟨of (Sum.elim (fun i => p.1 i) fun i => p.2 i), rfl⟩) fun p => F p.1 p.2

@[simp] theorem columns_uniform : columns n (unif (m → R)) = unif (Matrix m n R) := by
  rw [columns, ← unif_fun]; exact transpose_uniform

omit [Finite R] [Fintype m] in
theorem columns_mulVec (L : Matrix m k R) (χ : Law (k → R)) :
    columns n (χ.map (L *ᵥ ·)) = (columns n χ).map (L * ·) := by
  rw [columns, iid, pi_map (fun _ => χ) fun _ => (L *ᵥ ·)]; rfl

end
end Toolkit
