import NumberPartitioning.Background.Quantum.Registers
import NumberPartitioning.Background.Quantum.Decoding

/-!
# States and amplitudes that depend on a classical input

These are the rules from which the paper's two quantum steps are put together: prepare a state, apply an operator, multiply
by an amplitude, erase a label by recomputing it, and measure. As always, only the part with clean ancillas is followed, so
the states need not have length one.
-/

noncomputable section
namespace NumberPartitioning
open Matrix Function Shared.Quantum
open Complexity (Bits Idx len Faithful HasCirc IsProj)
open Fintype (card)

variable {X Y Z ι : Type} [DecidableEq X]

/-- The operator that takes `|x⟩` to `|x⟩ ψ x`. -/
def beside (ψ : X → Ket Y) : Matrix (X × Y) X ℂ := of fun p x => if p.1 = x then ψ x p.2 else 0

theorem beside_apply (ψ : X → Ket Y) (p : X × Y) (x : X) : beside ψ p x = if p.1 = x then ψ x p.2 else 0 := rfl

variable [Fintype X] [Fintype Y]

theorem mul_beside (M : Matrix Z (X × Y) ℂ) (ψ : X → Ket Y) (z : Z) (x : X) :
    (M * beside ψ) z x = ∑ y, M z (x, y) * ψ x y := by
  simp [Matrix.mul_apply, beside_apply, Fintype.sum_prod_type]

theorem conjTranspose_beside_mul (χ ψ : X → Ket Y) : (beside χ)ᴴ * beside ψ = diagonal fun x => braket (χ x) (ψ x) := by
  ext x' x
  by_cases eq : x = x' <;> simp [mul_beside, beside_apply, braket_def, eq, Ne.symm]

variable [Fintype Z] [Bits X] [Bits Y] [Bits Z] {s t u : ℕ}

/-- A circuit of size `s` reads `x` and prepares `ψ x`. -/
def Prepares (ψ : X → Ket Y) (s : ℕ) : Prop := Applies (beside ψ) s

/-- A circuit of size `s` reads `x`, and its ancillas end clean with the amplitude `φ x`. -/
def HasAmplitude (φ : X → ℂ) (s : ℕ) : Prop := Applies (diagonal φ) s

/-! ## States -/

namespace Prepares
variable {ψ χ : X → Ket Y}

theorem mono (h : Prepares ψ s) (le : s ≤ t) : Prepares ψ t := Applies.mono h le

protected theorem congr (h : Prepares ψ s) (eq : ∀ x y, ψ x y = χ x y) : Prepares χ s :=
  (funext fun x => funext (eq x) : ψ = χ) ▸ h

/-- Apply an operator. -/
protected theorem mulVec {A : Matrix Z Y ℂ} (h : Prepares ψ s) (hA : Applies A t) :
    Prepares (fun x => A *ᵥ ψ x) (len X + t + s) :=
  (((Applies.one X).kronecker hA).mul h).congr fun p x => by
    simp [mul_beside, beside_apply, Matrix.one_apply, mulVec, dotProduct]

/-- Multiply by an amplitude. -/
protected theorem mul [DecidableEq Y] {φ : X × Y → ℂ} (h : Prepares ψ s) (hφ : HasAmplitude φ t) :
    Prepares (fun x y => φ (x, y) * ψ x y) (t + s) :=
  (Applies.mul hφ h).congr fun ⟨x', y⟩ x => by by_cases eq : x' = x <;> simp [diagonal_mul, beside_apply, eq]

/-- Prepare one state, and undo the preparation of another. -/
protected theorem braket (hχ : Prepares χ s) (hψ : Prepares ψ t) : HasAmplitude (fun x => braket (χ x) (ψ x)) (s + t) := by
  rw [HasAmplitude, ← conjTranspose_beside_mul]
  exact (Applies.conjTranspose hχ).mul hψ

/-- One round of amplitude amplification turns half a state into the whole. -/
theorem amplify (h : Prepares (fun x y => ψ x y / 2) s) (state : ∀ x, IsState (ψ x)) : Prepares ψ (69 * s + 29) := by
  have isometry : IsIsometry (beside ψ) := by simp [IsIsometry, conjTranspose_beside_mul, (state _).braket_self]
  have half : Applies (((1 / 2 : ℝ) : ℂ) • beside ψ) s := Applies.congr h fun p x => by simp [beside_apply, div_eq_inv_mul]
  refine half.tripled.congr fun p x => ?_
  rw [(IsPartialIsometry.of_isometry isometry).tripled_smul]
  norm_num

variable [Faithful Y]

/-- Many copies of one state of a small register. -/
theorem product {φ : Ket Y} (state : IsState φ) (ι : Type) [Fintype ι] [DecidableEq ι] :
    Prepares (fun (_ : X) (y : ι → Y) => ∏ i, φ (y i)) (len X + card ι * (2 ^ 15 * (2 ^ len Y) ^ 11)) := by
  have column : IsIsometry (of fun y (_ : Unit) => φ y) := Matrix.ext fun _ _ => state.braket_self
  have copies := ((Applies.of_isometry column).onEach ι).rewire .refl .units
  exact ((((Applies.one X).kronecker copies).rewire .refl .withUnit).mono (by simp)).congr fun p x => by
    simp [beside_apply, Matrix.one_apply, tensorPi_apply]

variable [Faithful X]

/-- Run a quantum algorithm, copy its output, and run it backwards. -/
theorem mass {f : X → Law Y} (h : HasQuantumCirc f s) :
    Prepares (fun x y => ((f x).mass y : ℂ)) (2 * s + 5 * (len X + len Y)) := Applies.of_algorithm h

/-- A classical computation. -/
protected theorem ket [DecidableEq Y] {f : X → Y} (h : HasCirc f s) :
    Prepares (fun x => ket (f x)) (18 * s + 9 * (len X + len Y)) :=
  ((mass (h.hasQCirc enoughGates)).mono (by omega)).congr fun x y => by
    by_cases eq : y = f x <;> simp [Law.mass_pure, ket_apply, eq, Ne.symm]

/-- **Erasing a label.** Prepare `∑ ψ y |y⟩ χ y`, run the algorithm `g` on the second register, subtract its output from the
label `y`, and run it backwards. Each term survives in proportion to the probability that `g` finds its label. -/
theorem erase [DecidableEq Y] [DecidableEq Z] [Faithful Z] {χ : X × Y → Ket Z} {g : X × Z → Law Y} (hψ : Prepares ψ s)
    (hχ : Prepares χ t) (hg : HasQuantumCirc g u) :
    Prepares (fun x z => ∑ y, (g (x, z)).mass y * χ (x, y) z * ψ x y) (s + t + 2 * u + 5 * (len X + len Y + len Z)) := by
  have undo := (Applies.conjTranspose (mass hg)).rewire .refl
    (IsWiring.assoc.trans ((IsWiring.refl.prod (IsWiring.comm (α := Y) (β := Z))).trans IsWiring.assoc.symm))
  refine (((undo.mul hχ).mul hψ).mono (by rw [Complexity.len_prod]; omega)).congr fun ⟨x', z⟩ x => ?_
  by_cases eq : x' = x <;> simp [mul_beside, beside_apply, apply_ite (starRingEnd ℂ), eq, Ne.symm]

/-- **Measuring.** Every outcome has at least the probability that its amplitude gives it. -/
theorem measure [Nonempty Y] [Fintype ι] [DecidableEq ι] {ψ : X → Ket (ι → Y)} (h : Prepares ψ s) :
    ∃ g : X → Law (ι → Y), HasQuantumCirc g (s + card ι * (31 * (2 ^ len Y) ^ 2)) ∧ ∀ x y, ‖ψ x y‖ ^ 2 ≤ (g x).mass y := by
  obtain ⟨κ, _, _, U, n, input, output, hU, size, restricts⟩ := h
  obtain ⟨g, circuit, likely⟩ := hU.measure input
  refine ⟨_, (hasQCirc_decode (ι := ι) (Y := Y) circuit (Embedding.inr.trans output)).mono (by omega), fun x y => ?_⟩
  have amplitude : U (pad output (qubits (x, y))) (pad input (qubits x)) = ψ x y := by
    have := congrFun (congrArg (· *ᵥ Shared.Quantum.ket x) restricts.forward) (pad output (qubits (x, y)))
    rw [← mulVec_mulVec, ← mulVec_mulVec, onQubits, basisMap_mulVec_ket, mulVec_ket, mulVec_ket] at this
    exact this.trans ((basisMap_mulVec_image ((pad_injective output).comp qubits_injective) _ (x, y)).trans (ite_eq_left rfl))
  rw [← amplitude, Law.mass_map]
  exact (likely x _).trans (Law.mass_le_pr _
    ((congrArg decode (funext fun j => pad_apply output (qubits (x, y)) (.inr j))).trans (decode_qubits y)))

end Prepares

/-! ## Amplitudes -/

namespace HasAmplitude
variable {φ φ' : X → ℂ}

theorem mono (h : HasAmplitude φ s) (le : s ≤ t) : HasAmplitude φ t := Applies.mono h le

protected theorem congr (h : HasAmplitude φ s) (eq : ∀ x, φ x = φ' x) : HasAmplitude φ' s := funext eq ▸ h

protected theorem mul (h : HasAmplitude φ s) (h' : HasAmplitude φ' t) : HasAmplitude (fun x => φ x * φ' x) (s + t) := by
  rw [HasAmplitude, ← diagonal_mul_diagonal]
  exact Applies.mul h h'

protected theorem prod {φ : ι → X → ℂ} (T : Finset ι) (h : ∀ i, HasAmplitude (φ i) s) :
    HasAmplitude (fun x => ∏ i ∈ T, φ i x) (len X + T.card * s) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa [HasAmplitude] using Applies.one X
  | insert i T new ih =>
    simp only [Finset.prod_insert new, Finset.card_insert_of_notMem new]
    exact ((h i).mul ih).mono (le_of_eq (by ring))

variable [Faithful X]

theorem of_table (h : ∀ x, ‖φ x‖ ≤ 1) : HasAmplitude φ (80 * (2 ^ len X) ^ 2) := Applies.of_table h

variable [Faithful Y] [DecidableEq Y]

/-- Compute a value, use it, and uncompute it. -/
protected theorem comp {φ : Y → ℂ} {f : X → Y} (h : HasAmplitude φ s) (hf : HasCirc f t) :
    HasAmplitude (fun x => φ (f x)) (s + 36 * t + 19 * (len X + len Y)) :=
  (((Prepares.ket hf).braket ((Prepares.ket hf).mulVec h)).mono (by omega)).congr fun x => by simp

/-- The probability that a quantum algorithm gives some fixed output is an amplitude. -/
theorem mass {f : X → Law Y} (h : HasQuantumCirc f s) (y : Y) :
    HasAmplitude (fun x => ((f x).mass y : ℂ)) (2 * s + 14 * (len X + len Y)) :=
  (((Prepares.ket ((IsProj.const y).hasCirc (s := 0))).braket (Prepares.mass h)).mono (by omega)).congr fun x => by simp

end HasAmplitude
end NumberPartitioning
