import Toolkit.Background
import Toolkit.Statements.ErrorDistributions
/-! An instance with `J` further error-free samples, taken apart into its first `m` samples and its last `J` rows `Z`. -/
namespace Toolkit.ErrorFreeSamples
noncomputable section
open Classical Cryptography Law Matrix
variable {R N : Type} {m J : ℕ}

/-- One matrix above another. -/
def above (A : Matrix (Fin m) N R) (Z : Matrix (Fin J) N R) : Matrix (Fin (m + J)) N R :=
  of (Fin.append (fun i => A i) fun i => Z i)

theorem ex_append {α : Type} [Finite α] [Nonempty α] (F : (Fin (m + J) → α) → ℝ) :
    ((unif (Fin J → α)).ex fun z => (unif (Fin m → α)).ex fun a => F (Fin.append a z)) = (unif _).ex F := by
  rw [← ex_unif_equiv (Fin.appendEquiv m J), ex_unif_pair, ex_comm]; rfl

theorem append_steps {B : Operations} {Y : Type} [Layout Y] :
    Computes B (fun p : (Fin m → Y) × (Fin J → Y) => Fin.append p.1 p.2) (m + J) := by
  refine (Computes.array (c := 0) fun i => ?_).le (by simp)
  induction i using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right]
  exacts [Computes.id.fst.get, Computes.id.snd.get]

variable [CommRing R] [Fintype N]

theorem above_labels (A : Matrix (Fin m) N R) (Z : Matrix (Fin J) N R) (s : N → R) (e : Fin m → R) :
    above A Z *ᵥ s + Fin.append e 0 = Fin.append (A *ᵥ s + e) (Z *ᵥ s) := by
  funext i
  induction i using Fin.addCases <;> simp [above, mulVec]

variable [Finite R]

theorem ex_above (F : Matrix (Fin (m + J)) N R → ℝ) :
    ((unif _).ex fun Z => (unif _).ex fun A => F (above A Z)) = (unif _).ex F := ex_append (α := N → R) F

/-- The mean of `F` over the secrets and real instances whose error-free samples have the matrix `Z`. -/
def realGiven (σ : Law (N → R)) (χ : Law (Fin m → R)) (F : (N → R) → Samples R (Fin (m + J)) N → ℝ)
    (Z : Matrix (Fin J) N R) : ℝ :=
  σ.ex fun s => χ.ex fun e => (unif _).ex fun A => F s (above A Z, Fin.append (A *ᵥ s + e) (Z *ᵥ s))

/-- The mean of `F` over the random instances whose last `J` samples have the matrix `Z`. -/
def randomGiven (F : Samples R (Fin (m + J)) N → ℝ) (Z : Matrix (Fin J) N R) : ℝ :=
  (unif _).ex fun A => (unif (Fin J → R)).ex fun h => (unif (Fin m → R)).ex fun b => F (above A Z, Fin.append b h)

theorem ex_realGiven (σ : Law (N → R)) (χ : Law (Fin m → R)) (F : (N → R) → Samples R (Fin (m + J)) N → ℝ) :
    (unif _).ex (realGiven σ χ F)
      = (unif _).ex fun A => σ.ex fun s => (withZeros χ J).ex fun e => F s (A, A *ᵥ s + e) := by
  rw [← ex_above]
  refine ex_congr _ fun Z => ?_
  simp only [realGiven, ← above_labels, withZeros, ex_map, ex_comm χ, ex_comm σ (unif _)]

theorem ex_randomGiven (F : Samples R (Fin (m + J)) N → ℝ) :
    (unif _).ex (randomGiven F) = (unif _).ex fun A => (unif _).ex fun b => F (A, b) := by
  rw [← ex_above]
  exact ex_congr _ fun Z => ex_congr _ fun A => ex_append fun b => F (above A Z, b)

/-- The advantage on such instances, as an average over `Z`. -/
theorem adv_eq_given (σ : Law (N → R)) (χ : Law (Fin m → R)) (D : Samples R (Fin (m + J)) N → Law Bool) :
    NoisyEquations.adv ⟨unif _, σ, withZeros χ J⟩ D
      = |(unif _).ex (realGiven σ χ fun _ => acc D) - (unif _).ex (randomGiven (acc D))| := by
  simp only [ex_realGiven, ex_randomGiven, Decision.adv_eq, decision_def, ex_bind', ex_pure']

end
end Toolkit.ErrorFreeSamples
