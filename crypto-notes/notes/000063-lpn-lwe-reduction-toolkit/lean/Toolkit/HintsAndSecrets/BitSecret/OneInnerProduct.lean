import Toolkit.HintsAndSecrets.BitSecret.HidingInstance
/-!
# Step 2: one inner product decides all labels

For `δ = 0` and `δ = 1`, the distinguisher `D_δ` builds the instance of Step 1, draws uniform `z` and `u`, and calls the
solver on

    (A + u zᵀ,  b + (⟨z, s⟩ + δ) u).

If `Y` is uniform, this is a real instance for `δ = 0` and a random one for `δ = 1`. If `Y = L S + X`, then `⟨z, s⟩` is
nearly uniform given everything else, so `δ` makes almost no difference.
-/
namespace Toolkit.BitSecret
noncomputable section
open Classical Law Matrix
open Fintype (card)
variable {R m n k : Type} [CommRing R] [Finite R] [Fintype m] [Fintype n] [Fintype k]

/-- Add `u zᵀ` to the matrix and `(⟨z, s⟩ + δ) u` to the labels of an instance whose secret `s` is known. -/
def addRankOne (δ : R) (x : Samples R m n × (n → R)) : Law (Samples R m n) := do
  let z ← unif (n → R)
  let u ← unif (m → R)
  pure (x.1.1 + of fun i j => u i * z j, x.1.2 + (z ⬝ᵥ x.2 + δ) • u)

/-- The paper's `D_δ`, a distinguisher for the matrix `Y`. -/
def distinguisher (σ : Law (n → R)) (ψ : Law R) (δ : R) (D : Samples R m n → Law Bool) (Y : Matrix m n R) : Law Bool :=
  hideSecret σ ψ Y >>= addRankOne δ >>= D

variable {σ : Law (n → R)} {ψ : Law R}

theorem distinguisher_calls {B : Operations} [Arith B R] {c c' : ℕ} (drawError : Draws B ψ c) (drawSecret : Draws B σ c')
    (δ : R) : Calls B (distinguisher (m := m) σ ψ δ) 1 (c' + (card m + 2) * (card n + 1) * (c + 23)) := by
  have update : Program B (addRankOne (m := m) (n := n) δ) (9 * (card m + 1) * (card n + 1)) := by
    unfold addRankOne; wire; cost
  exact (Calls.pre ((hideSecret_program drawError drawSecret).comp update)).le le_rfl (by cost)

theorem acc_distinguisher (δ : R) (D : Samples R m n → Law Bool) :
    acc (distinguisher σ ψ δ D) = fun Y => (hideSecret σ ψ Y).ex fun x => (addRankOne δ x).ex (acc D) :=
  (acc_bind _ D).trans (funext fun _ => ex_bind' _ _ _)

/-! ## If `Y` is uniform -/

/-- A uniform matrix absorbs `u zᵀ`, and what remains is the term `δ u` in the labels. -/
theorem addRankOne_real (δ : R) (s : n → R) (e : m → R) (F : Samples R m n → ℝ) :
    ((unif (Matrix m n R)).ex fun A => (addRankOne δ ((A, A *ᵥ s + e), s)).ex F)
      = (unif (Matrix m n R)).ex fun A => (unif (m → R)).ex fun u => F (A, A *ᵥ s + e + δ • u) := by
  simp only [addRankOne, ex_bind', ex_pure']
  rw [ex_comm]
  refine (ex_congr _ fun z => ?_).trans (ex_const _ _)
  rw [ex_comm, ex_comm (unif (Matrix m n R))]
  refine ex_congr _ fun u => ?_
  have product : (of fun i j => u i * z j) *ᵥ s = (z ⬝ᵥ s) • u := by
    ext i; simp only [mulVec, dotProduct, of_apply, mul_assoc, ← Finset.mul_sum]; exact mul_comm _ _
  rw [← ex_unif_add_right (of fun i j => u i * z j) fun A => F (A, A *ᵥ s + e + δ • u)]
  refine ex_congr _ fun A => congrArg (fun b => F (_, b)) ?_
  rw [add_mulVec, product, add_smul]
  abel

/-- So `D₀` and `D₁` differ by the advantage of the solver. -/
theorem differ_on_uniform (binary : ∀ s ∈ σ.support, IsBinary s) (D : Samples R m n → Law Bool) :
    |(unif _).ex (acc (distinguisher σ ψ 0 D)) - (unif _).ex (acc (distinguisher σ ψ 1 D))|
      = (noisy (unif _) σ (sumOfColumns m n ψ)).adv D := by
  have pad (A : Matrix m n R) (b : m → R) := ex_unif_add_left b fun u => acc D (A, u)
  simp only [acc_distinguisher, hideSecret_uniform binary, addRankOne_real, zero_smul, add_zero, one_smul, pad, ex_const]
  simp only [Decision.adv_eq, noisy_def, ex_bind', ex_pure', ex_comm (unif _) σ, ex_comm (unif _) (sumOfColumns m n ψ)]

/-! ## If `Y = L S + X` -/

/-- The inner product `⟨z, s⟩` is within statistical distance `Δ` of uniform, given a matrix `S'` from `κ`, the vector `S' s`
and `z`: no test `f` of these four values sees more than `Δ`. -/
def NearlyUniform (σ : Law (n → R)) (κ : Law (Matrix k n R)) (Δ : ℝ) : Prop :=
  ∀ f : Matrix k n R → (k → R) → (n → R) → R → ℝ, (∀ S' v z t, 0 ≤ f S' v z t ∧ f S' v z t ≤ 1) →
    |σ.ex fun s => κ.ex fun S' => (unif (n → R)).ex fun z =>
      f S' (S' *ᵥ s) z (z ⬝ᵥ s) - (unif R).ex (f S' (S' *ᵥ s) z)| ≤ Δ

/-- Then `D₀` and `D₁` differ by at most `2 Δ`. -/
theorem agree_on_nearLowRank {Δ : ℝ} (symmetric : ψ.map Neg.neg = ψ) (binary : ∀ s ∈ σ.support, IsBinary s)
    (hash : NearlyUniform σ (entries k n ψ) Δ) (D : Samples R m n → Law Bool) :
    |(nearLowRank m n k ψ).ex (acc (distinguisher σ ψ 0 D)) - (nearLowRank m n k ψ).ex (acc (distinguisher σ ψ 1 D))|
      ≤ 2 * Δ := by
  -- The probability that the solver accepts, if `t` stands in the place of `⟨z, s⟩ + δ`.
  let f (S' : Matrix k n R) (v : k → R) (z : n → R) (t : R) : ℝ :=
    (simulate ψ S' v).ex fun x => (unif (m → R)).ex fun u => acc D (x.1 + of fun i j => u i * z j, x.2 + t • u)
  have accepts (δ : R) : (nearLowRank m n k ψ).ex (acc (distinguisher σ ψ δ D))
      = σ.ex fun s => (entries k n ψ).ex fun S' => (unif (n → R)).ex fun z => f S' (S' *ᵥ s) z (z ⬝ᵥ s + δ) := by
    simp only [acc_distinguisher, hideSecret_nearLowRank symmetric binary, addRankOne, ex_bind', ex_pure']
    exact ex_congr _ fun s => ex_congr _ fun S' => ex_comm _ _ _
  -- For a uniform `t` it does not depend on `δ`.
  have close (δ : R) : |(nearLowRank m n k ψ).ex (acc (distinguisher σ ψ δ D))
      - σ.ex fun s => (entries k n ψ).ex fun S' => (unif (n → R)).ex fun z => (unif R).ex (f S' (S' *ᵥ s) z)| ≤ Δ := by
    have test := hash (fun S' v z t => f S' v z (t + δ)) fun _ _ _ _ =>
      ⟨ex_nonneg _ _ fun _ => ex_nonneg _ _ fun _ => acc_nonneg _ _,
        ex_le_const _ fun _ => ex_le_const _ fun _ => acc_le_one _ _⟩
    simpa only [accepts, ex_sub, ex_unif_add_right δ] using test
  rw [abs_le]
  constructor <;> linarith [abs_le.1 (close 0), abs_le.1 (close 1)]

end
end Toolkit.BitSecret
