import Shared.Quantum.Circuits.Control
import Shared.Quantum.Circuits.GateSets

/-! # Standard gates under a classical condition

Each standard gate is a phase in another basis. The change of basis need not be controlled, since it is undone afterwards. So
the standard gates can be controlled exactly, by a qubit or by the result of a Boolean circuit. -/

noncomputable section
namespace Shared.Quantum
open Matrix Function
open Complexity (HasCirc IsProj F2 Bits)
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {s t : ℕ}

theorem implementable_eighthTurns (k : ℕ) :
    Implementable standardGates (eighthTurns fun y : Fin 1 → Bool => if y 0 then k else 0) 1 0 1 :=
  have mem : QGate.phase (k * Real.pi / 4) ∈ standardGates := by simpa only [Int.cast_natCast] using phase_mem_standardGates k
  (Implementable.gate mem (Embedding.refl (Fin 1))).congr ((onWires_refl _).trans (QGate.phase_matrix_eq_eighthTurns k))

/-- H = A Z A⁻¹, where A = S H T H. -/
theorem exists_hadamard_diagonalization : ∃ A, Implementable standardGates A 4 0 4 ∧
    QGate.hadamard.matrix = A * (eighthTurns fun y : Fin 1 → Bool => if y 0 then 4 else 0) * Aᴴ := by
  have entries (k : ℕ) : (eighthTurns fun y : Fin 1 → Bool => if y 0 then k else 0) = oneQubit 1 0 0 (eighthTurn ^ k) := by
    simp only [oneQubit_diagonal, eighthTurns, pow_ite, pow_zero]
  have turn : eighthTurn = (((√2)⁻¹ : ℝ) : ℂ) * (1 + Complex.I) := by
    rw [eighthTurn, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four,
      Real.sqrt_div_self]
    ring
  have half := invSqrtTwo_mul_self
  obtain ⟨H, hH, eH, oneH⟩ : ∃ H : Op (Fin 1 → Bool), Implementable standardGates H 1 0 1 ∧ QGate.hadamard.matrix = H ∧
      H = (((√2)⁻¹ : ℝ) : ℂ) • oneQubit 1 1 1 (-1) :=
    ⟨_, (Implementable.gate (toffoliHadamard_subset_standardGates hadamard_mem_toffoliHadamard)
      (Embedding.refl (Fin 1))).congr (onWires_refl _), rfl, rfl⟩
  rw [eH]
  clear eH
  generalize (((√2)⁻¹ : ℝ) : ℂ) = r at turn half oneH
  have root : r = (eighthTurn - eighthTurn ^ 3) / 2 := by
    rw [turn]; linear_combination r * (Complex.I - 1) * half + r ^ 3 * (3 + Complex.I) / 2 * Complex.I_sq
  have hA := (((implementable_eighthTurns 2).mul hH).mul (implementable_eighthTurns 1)).mul hH
  have conj {A Z : Op (Fin 1 → Bool)} (h : IsUnitary A) (e : H * A = A * Z) : H = A * Z * Aᴴ := by
    rw [← e, Matrix.mul_assoc, h.mul_conjTranspose, Matrix.mul_one]
  have same {a b c d a' b' c' d' : ℂ} (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d') :
      oneQubit a b c d = oneQubit a' b' c' d' := by rw [ha, hb, hc, hd]
  refine ⟨_, hA, conj (hA.isUnitary invertibleGates_standardGates.unitary) ?_⟩
  have four := eighthTurn_pow_four
  rw [entries, entries, entries, oneH, smul_oneQubit]
  simp only [oneQubit_mul]
  generalize eighthTurn = ω at root four ⊢
  refine same ?_ ?_ ?_ ?_
  · linear_combination r ^ 2 * (1 + ω + ω ^ 2 - ω ^ 3) * root + r ^ 2 * (ω ^ 2 - ω - 2) / 2 * four
  · linear_combination r ^ 2 * (1 - ω + ω ^ 2 + ω ^ 3) * root + r ^ 2 * (ω - ω ^ 2) / 2 * four
  · linear_combination r ^ 2 * (1 + ω - ω ^ 2 + ω ^ 3) * root + r ^ 2 * (ω - ω ^ 2) / 2 * four
  · linear_combination r ^ 2 * (1 - ω - ω ^ 2 - ω ^ 3) * root + r ^ 2 * (ω - ω ^ 2 - 2 * ω ^ 3) / 2 * four

/-- After a change of basis by four gates, `U` is a phase on the strings that have three given bits set. -/
def IsConjugatePhase (U : Op (ι → Bool)) : Prop := ∃ (A : Op (ι → Bool)) (k : ℕ) (i j l : ι),
  Implementable standardGates A 4 0 4 ∧ U = A * (eighthTurns fun y => if y i && (y j && y l) then k else 0) * Aᴴ

theorem isConjugatePhase_of_mem {g : QGate} (hg : g ∈ standardGates) (w : Fin g.arity ↪ ι) :
    IsConjugatePhase (onWires w g.matrix) := by
  have flip (i j l : ι) (φ : (ι → Bool) → Bool) (hφ : ∀ y b, φ (update y i b) = φ y)
      (e : ∀ y, (y i && (y j && y l)) = (y i && φ y)) : IsConjugatePhase (basisMap fun y => update y i (xor (y i) (φ y))) := by
    refine ⟨hadamardOn i, 4, i, j, l, (Implementable.gate (a := 0) (toffoliHadamard_subset_standardGates
      hadamard_mem_toffoliHadamard) (wire₁ i)).mono (by omega) le_rfl (by omega), ?_⟩
    have adjoint : (hadamardOn i)ᴴ = hadamardOn i := (conjTranspose_onWires ..).trans (congrArg _ QGate.conjTranspose_hadamard)
    rw [adjoint, ← hadamardOn_sign_hadamardOn i φ hφ]
    simp only [eighthTurns, e, pow_ite, pow_zero, eighthTurn_pow_four]
  have one (w : Fin 1 ↪ ι) {U A : Op (Fin 1 → Bool)} (k : ℕ) (hA : Implementable standardGates A 4 0 4)
      (e : U = A * (eighthTurns fun y : Fin 1 → Bool => if y 0 then k else 0) * Aᴴ) : IsConjugatePhase (onWires w U) :=
    ⟨_, k, w 0, w 0, w 0, hA.onWires w, by
      simp only [e, onWires_mul, conjTranspose_onWires, eighthTurns, onWires_diagonal, Bool.and_self, Function.comp_apply]⟩
  rcases hg with h | ⟨k, rfl⟩
  · obtain rfl | rfl | rfl | rfl : g = .not ∨ g = .cnot ∨ g = .toffoli ∨ g = .hadamard := h
    · rw [onWires_not w]
      simpa only [Bool.xor_true] using flip (w 0) (w 0) (w 0) (fun _ => true) (fun _ _ => rfl) (by simp)
    · rw [onWires_cnot w]
      exact flip (w 1) (w 0) (w 0) (· (w 0)) (by simp) (by simp)
    · rw [onWires_toffoli w]
      exact flip (w 2) (w 0) (w 1) (fun y => y (w 0) && y (w 1)) (by simp) fun _ => rfl
    · obtain ⟨A, hA, e⟩ := exists_hadamard_diagonalization
      exact one w 4 hA e
  · exact one w k .one ((QGate.phase_matrix_eq_eighthTurns k).trans (by rw [conjTranspose_one, Matrix.one_mul, Matrix.mul_one]))

theorem selectedBy_const (A : Op (ι → Bool)) : (selectedBy fun _ : κ → Bool => A) = onWires Embedding.inr A :=
  ext_ket fun x => funext fun y => by rw [selectedBy_mulVec, onWires_mulVec]; simp only [overwrite_inr]; rfl

theorem selectedBy_diagonal (d : (κ → Bool) → (ι → Bool) → ℂ) :
    (selectedBy fun c => diagonal (d c)) = diagonal fun z => d (z ∘ Sum.inl) (z ∘ Sum.inr) :=
  ext_ket fun x => funext fun y => by rw [selectedBy_mulVec, mulVec_diagonal, mulVec_diagonal, Sum.elim_comp_inl_inr]

/-- A standard gate, applied only if a Boolean circuit accepts the qubits `κ`. -/
theorem implementable_conditional_gate {g : QGate} (hg : g ∈ standardGates) (w : Fin g.arity ↪ ι) {p : (κ → Bool) → Bool}
    (hp : HasCirc p s) : Implementable standardGates (selectedBy fun c => if p c then onWires w g.matrix else 1)
      (16 * s + 59) (s + 4) (16 * s + 59) := by
  obtain ⟨A, k, i, j, l, hA, e⟩ := isConjugatePhase_of_mem hg w
  have and {f h : (κ ⊕ ι → Bool) → Bool} {s t : ℕ} (hf : HasCirc f s) (hh : HasCirc h t) :
      HasCirc (fun z => f z && h z) (s + t + 1) :=
    have product : ∀ a b : Bool, (if a && b then 1 else 0 : F2) = (if a then 1 else 0) * if b then 1 else 0 := by decide
    have circuit := (HasCirc.mul (f := fun z => if f z then 1 else 0) (g := fun z => if h z then 1 else 0) hf hh).congr
      fun z => product (f z) (h z)
    circuit
  have wire (i : ι) : HasCirc (fun z : κ ⊕ ι → Bool => z (.inr i)) 0 := (IsProj.apply _).hasCirc
  have first : IsProj fun z : κ ⊕ ι → Bool => z ∘ Sum.inl := fun j => Or.inl ⟨⟨.inl j.1, j.2⟩, rfl⟩
  have test := (IsProj.pi fun _ : Fin 1 => IsProj.id).comp_circ (and (hp.comp_proj first) (and (wire i) (and (wire j) (wire l))))
  have card := Fintype.card_fin 1
  refine ((((hA.onWires Embedding.inr).mul ((implementable_eighthTurns k).diagonal_comp toffoliHadamard_subset_standardGates
    test)).mul ((hA.conjTranspose invertibleGates_standardGates).onWires Embedding.inr)).mono (by omega) (by omega)
    (by omega)).congr ?_
  have middle := selectedBy_diagonal fun (c : κ → Bool) (y : ι → Bool) => eighthTurn ^ if p c && (y i && (y j && y l)) then k else 0
  refine (congrArg (_ * · * _) middle.symm).trans ?_
  simp only [← selectedBy_const, selectedBy_mul, e]
  refine congrArg selectedBy (funext fun c => ?_)
  cases p c
  · simpa using (hA.isUnitary invertibleGates_standardGates.unitary).mul_conjTranspose
  · rfl

/-- A circuit over the standard gates can be controlled exactly. -/
theorem Implementable.control_standardGates {U : Op (ι → Bool)} {a d : ℕ} (h : Implementable standardGates U s a d) :
    Implementable standardGates (withControl U) (59 * s) (a + 4) (59 * s) :=
  h.control fun g hg => by
    simpa only [onWires_refl, withControl] using
      implementable_conditional_gate (s := 0) (p := fun c : Unit → Bool => c ()) hg (Embedding.refl _) (IsProj.apply _).hasCirc

end Shared.Quantum
