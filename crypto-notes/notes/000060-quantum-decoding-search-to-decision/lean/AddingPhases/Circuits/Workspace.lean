import AddingPhases.Circuits.Trees

/-!
# Passes, and two uses of a clean workspace

Running an experiment forwards and backwards turns a mean into an amplitude. With a tree that tests whether a workspace is clean,
one can reflect about the clean state, or learn whether a block has been applied.
-/

noncomputable section
namespace AddingPhases
open Complexity Matrix Finset Shared.Quantum
open scoped Kronecker

variable {N X Y : Type} [Register X] [Register Y] {kind : N → OracleKind} {s s' d d' k : ℕ}

/-- Run the experiment, multiply by a function `φ` of its result, and run it backwards. The workspace comes back clean with an
amplitude that is exactly the mean of `φ`. -/
theorem Samples.pass {μ : Tables kind → X → Law Y} {φ : Tables kind → Y → ℂ} (hμ : Samples kind μ s d)
    (hφ : Encodes kind (fun o => diagonal (φ o)) s' d') :
    Encodes kind (fun o => diagonal fun x => (μ o x).cex (φ o)) (2 * s + len X + s') (2 * d + d') := by
  obtain ⟨W, _, V, hV, dilates⟩ := hμ
  refine (((hV.conjTranspose.mul (hφ.kronecker (Applies.one (X := W)).encodes)).mul hV).congr fun o => ?_).mono
    (by omega) (by omega)
  rw [← diagonal_fst, dilates o]

/-- A phase that depends on one qubit is one gate. -/
theorem Encodes.phase (φ : F2 → ℂ) (h : ∀ b, ‖φ b‖ = 1) : Encodes kind (fun _ => diagonal φ) 1 1 :=
  .gate (by simp) (isUnitary_diagonal h)

variable {B : Tables kind → Matrix Y X ℂ}

/-- Run a circuit backwards, change the sign unless its workspace is clean, and run it forwards. -/
theorem Encodes.reflection (h : Encodes kind B s d) (height : s ≤ 2 ^ k) :
    Encodes kind (fun o => (2 : ℂ) • (B o * (B o)ᴴ) - 1) (6 * s + len X + 5) (2 * d + 2 * k + 3) := by
  obtain ⟨W, W', _, _, U, gates, hU, size, e⟩ := h
  have qubits : len Y + len W' = len X + len W := by simpa using hU.len_eq
  have sign := Samples.pass (Computes.nonzero (kind := kind) (X := W) (k := k) (by omega))
    (.phase (fun b => (if b = 0 then 2 else 0) - 1) fun b => by split_ifs <;> norm_num)
  refine (((hU.encodes.mul ((Applies.one (X := X)).encodes.kronecker sign)).mul hU.conjTranspose.encodes).block.congr
    fun o => ?_).mono (by omega) (by omega)
  ext y y'
  have rows := congrFun₂ (hU.conjTranspose.isIsometry o).conjTranspose_mul (y, 0) (y', 0)
  simp only [Matrix.mul_apply, conjTranspose_apply, star_star] at rows
  rw [← diagonal_one (n := X), diagonal_kronecker_diagonal, block, of_apply, Matrix.mul_apply]
  simp only [mul_diagonal, conjTranspose_apply, Law.cex_pure, one_mul, mul_sub, sub_mul, mul_one, sum_sub_distrib, rows]
  simp [e, block, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, mul_sum, mul_assoc, mul_left_comm]

/-- Run a circuit and measure its output, together with a bit that is 0 if the workspace is clean. -/
theorem Encodes.measure_clean (h : Encodes kind B s d) (height : s + len X ≤ 2 ^ k) :
    ∃ μ : Tables kind → X → Law (Y × F2), Samples kind μ (3 * s + 4 * len X + 2) (d + k + 2) ∧
      ∀ o x y, (μ o x).mass (y, 0) = ‖B o y x‖ ^ 2 := by
  obtain ⟨W, W', _, _, U, gates, hU, size, e⟩ := h
  have qubits : len Y + len W' = len X + len W := by simpa using hU.len_eq
  obtain ⟨μ, samples, mass⟩ := (hU.encodes.mul (.fresh W)).measure fun o =>
    (hU.isIsometry o).mul (isIsometry_basisMap fun _ _ h => congrArg Prod.fst h)
  refine ⟨_, (samples.map (Computes.id.prod (.nonzero (k := k) (by omega)))).mono (by omega) (by omega), fun o x y => ?_⟩
  refine Eq.trans ?_ ((mass o x (y, 0)).trans (by rw [mul_basisMap, e]; rfl))
  exact (μ o x).pr_congr fun z => by simp [Prod.ext_iff]

end AddingPhases
