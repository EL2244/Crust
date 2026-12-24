import Shared.Quantum.Circuits.Phases
import Shared.Quantum.Circuits.Attackers

/-! # Changing the set of gates

The standard gates are exact products of a bounded number of gates on two qubits, and also of Hadamard, T and CNOT gates. So
whatever the standard gates compute, those sets compute with a constant factor more. -/

noncomputable section
namespace Shared.Quantum
open Matrix Function
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {G G' G'' : Set QGate} {s t c : ℕ}

/-- `U` is a product of at most `s` gates of `G`, with no ancillas. -/
def IsProductOf (G : Set QGate) (U : Op (ι → Bool)) (s : ℕ) : Prop := ∃ C : QCircuit G ι, C.length ≤ s ∧ C.op = U

/-- Every gate of `G` is a product of at most `c` gates of `G'`. -/
def Expresses (G' G : Set QGate) (c : ℕ) : Prop := ∀ g ∈ G, IsProductOf G' g.matrix c

namespace IsProductOf
variable {U V : Op (ι → Bool)}

theorem mono : IsProductOf G U s → s ≤ t → IsProductOf G U t
  | ⟨C, size, e⟩, le => ⟨C, size.trans le, e⟩

protected theorem congr (h : IsProductOf G U s) (e : U = V) : IsProductOf G V s := e ▸ h

protected theorem one : IsProductOf G (1 : Op (ι → Bool)) s := ⟨[], s.zero_le, rfl⟩

protected theorem gate {g : QGate} (hg : g ∈ G) (w : Fin g.arity ↪ ι) : IsProductOf G (onWires w g.matrix) 1 :=
  ⟨[⟨g, hg, w⟩], le_rfl, Matrix.one_mul _⟩

theorem of_mem {g : QGate} (hg : g ∈ G) : IsProductOf G g.matrix 1 :=
  (IsProductOf.gate hg (Embedding.refl _)).congr (onWires_refl _)

protected theorem mul : IsProductOf G U s → IsProductOf G V t → IsProductOf G (U * V) (s + t)
  | ⟨C, size, e⟩, ⟨D, size', e'⟩ => ⟨D ++ C, by rw [List.length_append]; omega, by rw [QCircuit.op_append, e, e']⟩

theorem relabel (w : ι ↪ κ) : IsProductOf G U s → IsProductOf G (onWires w U) s
  | ⟨C, size, e⟩ => ⟨C.relabel w, by simpa using size, by rw [QCircuit.op_relabel, e]⟩

/-- Every gate is replaced by its circuit. -/
theorem translate (h : IsProductOf G U s) (hG : Expresses G' G c) : IsProductOf G' U (c * s) := by
  obtain ⟨C, size, rfl⟩ := h
  refine mono ?_ (Nat.mul_le_mul_left c size)
  clear size
  induction C with
  | nil => exact .one
  | cons g C ih => exact ih.mul ((hG _ g.mem).relabel g.wires)

end IsProductOf

theorem Expresses.trans (h : Expresses G'' G' c) (h' : Expresses G' G s) : Expresses G'' G (c * s) :=
  fun g hg => (h' g hg).translate h

theorem Implementable.translate {U : Op (ι → Bool)} {a d : ℕ} (h : Implementable G U s a d) (hG : Expresses G' G c) :
    Implementable G' U (c * s) a (c * s) := by
  obtain ⟨C, size, -, hC⟩ := h
  obtain ⟨D, size', e⟩ := IsProductOf.translate ⟨C, size, rfl⟩ hG
  exact ⟨D, size', D.depthAtMost_length.mono size', e ▸ hC⟩

theorem HasQCircuit.translate {advice : Advice} {Out : Type} {f : (ι → Bool) → Law (Out → Bool)} (h : HasQCircuit G advice f s)
    (hG : Expresses G' G c) (pos : 0 < c) : HasQCircuit G' advice f (c * s) := by
  obtain ⟨A, σ, size, hσ, hA⟩ := h
  obtain ⟨D, size', e⟩ := IsProductOf.translate ⟨A.circuit, le_rfl, rfl⟩ hG
  refine ⟨⟨A.ancillas, D, A.output⟩, σ, ?_, hσ, by simpa only [CircuitAlgorithm.probWithAdvice, e] using hA⟩
  exact ((Nat.add_le_add size' (Nat.le_mul_of_pos_left _ pos)).trans_eq (Nat.mul_add ..).symm).trans (Nat.mul_le_mul_left c size)

theorem HasQCirc.translate {advice : Advice} {X Y : Type} [Complexity.Bits X] [Complexity.Bits Y] {f : X → Law Y}
    (h : HasQCirc G advice f s) (hG : Expresses G' G c) (pos : 0 < c) : HasQCirc G' advice f (c * s) := by
  classical exact hasQCirc_iff.2 ((hasQCirc_iff.1 h).imp fun _ hg => ⟨hg.1.translate hG pos, hg.2⟩)

/-! ## The Toffoli gate from smaller gates -/

/-- The phase e^(iπ/4) of the gate T. -/
def eighthTurn : ℂ := Complex.exp ((Real.pi / 4 : ℝ) * Complex.I)

theorem eighthTurn_pow (k : ℕ) : eighthTurn ^ k = Complex.exp ((k * Real.pi / 4 : ℝ) * Complex.I) :=
  (Complex.exp_nat_mul _ k).symm.trans (congrArg Complex.exp (by push_cast; ring))

theorem eighthTurn_pow_four : eighthTurn ^ 4 = -1 :=
  (eighthTurn_pow 4).trans ((congrArg Complex.exp (by push_cast; ring)).trans Complex.exp_pi_mul_I)

/-- Multiplies |y⟩ by `θ y` eighths of a turn. -/
def eighthTurns (θ : (ι → Bool) → ℕ) : Op (ι → Bool) := diagonal fun y => eighthTurn ^ θ y

theorem eighthTurns_mul (θ η : (ι → Bool) → ℕ) : eighthTurns θ * eighthTurns η = eighthTurns fun y => θ y + η y := by
  simp only [eighthTurns, diagonal_mul_diagonal, pow_add]

theorem QGate.phase_matrix_eq_eighthTurns (k : ℕ) :
    (QGate.phase (k * Real.pi / 4)).matrix = eighthTurns fun y : Fin 1 → Bool => if y 0 then k else 0 :=
  (QGate.phase_matrix _).trans (congrArg diagonal (funext fun y => by rw [pow_ite, pow_zero, eighthTurn_pow]))

theorem expresses_standardGates_of_phases (hadamard : QGate.hadamard ∈ G) (cnot : QGate.cnot ∈ G)
    (phase : ∀ k : ℕ, k < 8 → QGate.phase (k * Real.pi / 4) ∈ G) : Expresses G standardGates 19 := by
  have H {n : ℕ} (i : Fin n) : IsProductOf G (hadamardOn i) 1 := .gate hadamard (wire₁ i)
  have turn {n : ℕ} (i : Fin n) (k : ℕ) (hk : k < 8) :
      IsProductOf G (eighthTurns fun y : Fin n → Bool => if y i then k else 0) 1 :=
    (((IsProductOf.of_mem (phase k hk)).congr (QGate.phase_matrix_eq_eighthTurns k)).relabel (wire₁ i)).congr
      (onWires_diagonal _ _)
  -- Between two CNOT gates, a phase depends on the sum of two bits.
  have sum {θ : (Fin 3 → Bool) → ℕ} {s : ℕ} (i j : Fin 3) (ne : i ≠ j) (h : IsProductOf G (eighthTurns θ) s) :
      IsProductOf G (eighthTurns fun y => θ (update y j (xor (y j) (y i)))) (1 + s + 1) := by
    have C : IsProductOf G (basisMap fun y : Fin 3 → Bool => update y j (xor (y j) (y i))) 1 :=
      (IsProductOf.gate cnot (wire₂ i j ne)).congr (onWires_cnot _)
    have twice : Involutive fun y : Fin 3 → Bool => update y j (xor (y j) (y i)) := fun y => by simp [ne]
    refine ((C.mul h).mul C).congr (ext_ket fun x => funext fun y => ?_)
    simp only [← mulVec_mulVec, basisMap_mulVec_of_involutive twice, eighthTurns, Function.comp_apply, mulVec_diagonal]
    exact congrArg (fun z => _ * ket x z) (twice y)
  rintro g (h | ⟨k, rfl⟩)
  · obtain rfl | rfl | rfl | rfl : g = .not ∨ g = .cnot ∨ g = .toffoli ∨ g = .hadamard := h
    · have Z := (turn (0 : Fin 1) 4 (by omega)).congr (V := diagonal fun y => if y 0 && true then -1 else 1)
        (congrArg diagonal (funext fun y => by cases h : y 0 <;> simp [h, eighthTurn_pow_four]))
      refine ((((H 0).mul Z).mul (H 0)).congr ?_).mono (by omega)
      refine (hadamardOn_sign_hadamardOn 0 (fun _ => true) fun _ _ => rfl).trans (Eq.trans ?_ QGate.not_matrix.symm)
      simp only [Bool.xor_true]
    · exact (IsProductOf.of_mem cnot).mono (by omega)
    · -- 4abc = a + b + c − (a ⊕ b) − (a ⊕ c) − (b ⊕ c) + (a ⊕ b ⊕ c)
      have up (i : Fin 3) := turn i 1 (by omega)
      have down (i j : Fin 3) (ne : i ≠ j) := sum i j ne (turn j 7 (by omega))
      have sixteen : eighthTurn ^ 16 = 1 := by rw [show 16 = 4 * 4 from rfl, pow_mul, eighthTurn_pow_four]; norm_num
      have Z := ((up 0).mul (up 1) |>.mul (up 2) |>.mul (down 0 1 (by decide)) |>.mul (down 0 2 (by decide))
        |>.mul (down 1 2 (by decide)) |>.mul (sum 0 2 (by decide) (sum 1 2 (by decide) (up 2)))).congr
        (V := diagonal fun y => if y 2 && (y 0 && y 1) then -1 else 1) (by
          simp only [eighthTurns_mul]
          refine congrArg diagonal (funext fun y => ?_)
          cases h₀ : y 0 <;> cases h₁ : y 1 <;> cases h₂ : y 2 <;> simp [h₀, h₁, h₂, sixteen, eighthTurn_pow_four])
      exact (((H 2).mul Z).mul (H 2)).congr
        ((hadamardOn_sign_hadamardOn (2 : Fin 3) (fun y => y 0 && y 1) fun _ _ => rfl).trans QGate.toffoli_matrix.symm)
    · exact (IsProductOf.of_mem hadamard).mono (by omega)
  · exact (IsProductOf.of_mem (phase k k.2)).mono (by omega)

theorem expresses_standardGates_gatesOn_two : Expresses (gatesOn 2) standardGates 19 :=
  expresses_standardGates_of_phases ⟨one_le_two, invertibleGates_toffoliHadamard.unitary _ hadamard_mem_toffoliHadamard⟩
    ⟨le_rfl, invertibleGates_reversibleGates.unitary _ cnot_mem_reversibleGates⟩ fun _ _ => ⟨one_le_two, QGate.isUnitary_phase _⟩

/-- Hadamard, T and CNOT give all the standard gates. -/
theorem expresses_standardGates (hadamard : QGate.hadamard ∈ G) (T : QGate.phase (Real.pi / 4) ∈ G) (cnot : QGate.cnot ∈ G) :
    Expresses G standardGates 133 := by
  have power (k : ℕ) : IsProductOf G (eighthTurns fun y : Fin 1 → Bool => if y 0 then k else 0) k := by
    induction k with
    | zero => exact IsProductOf.one.congr (by simp [eighthTurns])
    | succ k ih =>
      have T' : QGate.phase ((1 : ℕ) * Real.pi / 4) ∈ G := by rwa [Nat.cast_one, one_mul]
      exact (ih.mul ((IsProductOf.of_mem T').congr (QGate.phase_matrix_eq_eighthTurns 1))).congr
        ((eighthTurns_mul _ _).trans (congrArg eighthTurns (funext fun y => by split_ifs <;> rfl)))
  exact Expresses.trans (G' := {g | IsProductOf G g.matrix 7}) (c := 7) (s := 19) (fun _ => id)
    (expresses_standardGates_of_phases ((IsProductOf.of_mem hadamard).mono (by omega)) ((IsProductOf.of_mem cnot).mono (by omega))
      fun k hk => ((power k).congr (QGate.phase_matrix_eq_eighthTurns k).symm).mono (by omega))

end Shared.Quantum
