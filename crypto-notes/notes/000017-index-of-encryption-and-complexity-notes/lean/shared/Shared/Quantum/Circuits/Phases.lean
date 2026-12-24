import Shared.Quantum.Circuits.Reversible

/-! # Classical computations as phases and as permutations

A value is computed into ancillas, used, and erased by computing it again. -/

noncomputable section
namespace Shared.Quantum
open Matrix Function
open Complexity (HasCirc)
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {G : Set QGate} {s t : ℕ}

/-! ## A Hadamard gate exchanges bit flips and sign flips -/

theorem onWires_oneQubit_mulVec (i : ι) (a b c d : ℂ) (ψ : Ket (ι → Bool)) (y : ι → Bool) :
    (onWires (wire₁ i) (oneQubit a b c d) *ᵥ ψ) y =
      (if y i then c else a) * ψ (update y i false) + (if y i then d else b) * ψ (update y i true) := by
  have write (v : Bool) : update y i v = overwrite (wire₁ i) (fun _ => v) y :=
    (eq_overwrite_iff ..).2 ⟨fun j hj => update_of_ne (fun e => hj ⟨0, e.symm⟩) _ _, funext fun _ => update_self ..⟩
  rw [onWires_mulVec, write, write]
  exact sum_oneQubit fun v => oneQubit a b c d (y ∘ wire₁ i) v * ψ (overwrite (wire₁ i) v y)

/-- The Hadamard gate on the qubit `i`. -/
def hadamardOn (i : ι) : Op (ι → Bool) := onWires (wire₁ i) QGate.hadamard.matrix

theorem hadamardOn_mul_self (i : ι) : hadamardOn i * hadamardOn i = 1 :=
  (onWires_mul ..).symm.trans ((congrArg _ QGate.hadamard_mul_self).trans (onWires_one _))

theorem hadamardOn_mulVec (i : ι) (ψ : Ket (ι → Bool)) (y : ι → Bool) : (hadamardOn i *ᵥ ψ) y =
    (((√2)⁻¹ : ℝ) : ℂ) * (ψ (update y i false) + (if y i then -1 else 1) * ψ (update y i true)) := by
  rw [show hadamardOn i = _ from onWires_smul (wire₁ i) (oneQubit 1 1 1 (-1)) _, smul_mulVec, Pi.smul_apply,
    onWires_oneQubit_mulVec, ite_self, one_mul, smul_eq_mul]

theorem hadamardOn_sign_hadamardOn (i : ι) (φ : (ι → Bool) → Bool) (hφ : ∀ y b, φ (update y i b) = φ y) :
    hadamardOn i * diagonal (fun y => if y i && φ y then -1 else 1) * hadamardOn i =
      basisMap fun y => update y i (xor (y i) (φ y)) := by
  refine ext_ket fun x => funext fun y => ?_
  generalize ket x = ψ
  rw [basisMap_mulVec_of_involutive fun y => by simp [hφ]]
  simp only [← mulVec_mulVec, hadamardOn_mulVec, mulVec_diagonal, update_idem, update_self, hφ, Function.comp_apply]
  have half := invSqrtTwo_mul_self
  generalize (((√2)⁻¹ : ℝ) : ℂ) = r at half ⊢
  cases y i <;> cases φ y <;> simp <;>
    first | linear_combination 2 * ψ (update y i false) * half | linear_combination 2 * ψ (update y i true) * half

/-- The gate Z is H X H. -/
theorem implementable_sign (hG : toffoliHadamard ⊆ G) (i : ι) :
    Implementable G (diagonal fun y : ι → Bool => if y i then -1 else 1) 3 0 3 := by
  have H : Implementable G (hadamardOn i) 1 0 1 := .gate (hG hadamard_mem_toffoliHadamard) (wire₁ i)
  have X : Implementable G (basisMap fun y : ι → Bool => update y i (!y i)) 1 0 1 :=
    (Implementable.gate (hG (reversibleGates_subset not_mem_reversibleGates)) (wire₁ i)).congr (onWires_not _)
  have flip := hadamardOn_sign_hadamardOn i (fun _ => true) fun _ _ => rfl
  simp only [Bool.and_true, Bool.xor_true] at flip
  refine ((H.mul X).mul H).congr ?_
  rw [← flip, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hadamardOn_mul_self, Matrix.one_mul, Matrix.mul_assoc,
    hadamardOn_mul_self, Matrix.mul_one]

/-! ## Computing and erasing -/

theorem xorOracle_mulVec_ket (f : (ι → Bool) → κ → Bool) (x : ι → Bool) (v : κ → Bool) :
    xorOracle f *ᵥ ket (Sum.elim x v) = ket (Sum.elim x fun k => xor (v k) (f x k)) := basisMap_mulVec_ket _ _

theorem isUnitary_xorOracle (f : (ι → Bool) → κ → Bool) : IsUnitary (xorOracle f) :=
  isIsometry_basisMap (Involutive.injective fun z => by ext (_ | _) <;> simp)

/-- A phase that depends on `f x`, from two calls of `f`. -/
theorem implements_diagonal_comp (f : (ι → Bool) → κ → Bool) (d : (κ → Bool) → ℂ) :
    Implements (xorOracle f * onWires Embedding.inr (diagonal d) * xorOracle f) (diagonal fun x => d (f x)) := by
  have scale {μ : Type} [Fintype μ] [DecidableEq μ] (c : μ → ℂ) (m : μ) : diagonal c *ᵥ ket m = c m • ket m := by
    ext n; rw [mulVec_diagonal]; by_cases h : n = m <;> simp [ket_def, h]
  intro x
  rw [inputState_zeros, onWires_diagonal, ← mulVec_mulVec, ← mulVec_mulVec, xorOracle_mulVec_ket, scale, mulVec_smul,
    xorOracle_mulVec_ket, ← sideBySide_ket]
  ext z
  by_cases h : z ∘ Sum.inl = x
  · simp only [Pi.smul_apply, sideBySide, h]; simp [zeros, comp_def]
  · simp [sideBySide, ket_of_ne h, diagonal_apply_ne _ h]

theorem Implementable.diagonal_comp {d : (κ → Bool) → ℂ} {a e : ℕ} (hd : Implementable G (diagonal d) t a e)
    (hG : toffoliHadamard ⊆ G) {f : (ι → Bool) → κ → Bool} (hf : HasCirc f s) :
    Implementable G (diagonal fun x => d (f x)) (16 * s + 2 * Fintype.card κ + t) (Fintype.card κ + max s a)
      (16 * s + 2 * Fintype.card κ + e) :=
  have oracle := implementable_xorOracle hG hf
  (((oracle.mul (hd.onWires Embedding.inr)).mul oracle).hide (implements_diagonal_comp f d)).mono (by omega) (by omega) (by omega)

/-- The sign flip on the strings that a Boolean circuit accepts. -/
theorem implementable_signOracle (hG : toffoliHadamard ⊆ G) {p : (ι → Bool) → Bool} (hp : HasCirc p s) :
    Implementable G (diagonal fun x => if p x then -1 else 1) (16 * s + 5) (s + 1) (16 * s + 5) := by
  have one : HasCirc (fun x (_ : Fin 1) => p x) s := let ⟨n, hn, S, hS, h⟩ := hp; ⟨n, hn, S, hS, fun j => h j.2⟩
  have card := Fintype.card_fin 1
  exact ((implementable_sign hG (0 : Fin 1)).diagonal_comp hG one).mono (by omega) (by omega) (by omega)

/-- A permutation is applied in place by computing its value and then erasing its argument with the inverse. -/
theorem implementable_inPlace (hG : toffoliHadamard ⊆ G) {f g : (ι → Bool) → ι → Bool} (hf : HasCirc f s) (hg : HasCirc g t)
    (inverse : ∀ x, g (f x) = x) :
    Implementable G (basisMap f) (8 * (s + t) + 4 * Fintype.card ι) (Fintype.card ι + max s t)
      (8 * (s + t) + 4 * Fintype.card ι) := by
  let swap := (Equiv.sumComm ι ι).toEmbedding
  have back (h : (ι → Bool) → ι → Bool) (x v : ι → Bool) :
      onWires swap (xorOracle h) *ᵥ ket (Sum.elim x v) = ket (Sum.elim (fun k => xor (x k) (h v k)) v) := by
    rw [xorOracle, onWires_basisMap, basisMap_mulVec_ket]
    exact congrArg ket ((eq_overwrite_iff swap _ (Sum.elim (fun k => xor (x k) (h v k)) v) _).2
      ⟨fun i hi => (hi ((Equiv.sumComm ι ι).surjective i)).elim, by ext (_ | _) <;> rfl⟩).symm
  have copy := implementable_xorOracle hG (f := fun x : ι → Bool => x) ⟨0, le_rfl, _, .start, fun j => Or.inl ⟨j, rfl⟩⟩
  refine ((copy.mul ((copy.onWires swap).mul (((implementable_xorOracle hG hg).onWires swap).mul
    (implementable_xorOracle hG hf)))).hide (implements_basisMap fun x => ?_)).mono (by omega) (by omega) (by omega)
  simp only [← mulVec_mulVec, xorOracle_mulVec_ket, back, Bool.false_xor, inverse, Bool.xor_self]

end Shared.Quantum
