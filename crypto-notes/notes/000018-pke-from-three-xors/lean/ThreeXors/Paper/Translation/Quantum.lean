import ThreeXors.Paper.QuantumStatements
import ThreeXors.Paper.Translation.Assumptions
import ThreeXors.Paper.Translation.Conclusions
import ThreeXors.Statements.PostQuantumInFull
import Shared.Quantum.Circuits.Indist

/-! # The translation for quantum attackers -/

namespace ThreeXors.Paper
open Filter Complexity Cryptography Shared.Quantum
variable {G : Set QGate} {advice : Advice} {allowed : ℕ → ℕ → Prop}

theorem quantumCircuits_isNatural : (quantumCircuits G advice).IsNatural :=
  fun h ⟨source, distinct, copies⟩ le => (QIndist.select h _ source distinct copies).mono le le_rfl

/-! ## The assumptions -/

theorem quantum_oneWay {k : ℕ} {P : Str k → F2} {m : ℕ → ℕ} {η : ℝ}
    (h : (quantumCircuits G advice).HardToInvert P m η (Above allowed)) :
    PostQuantum.OneWay G advice P (fun u => m (2 ^ u)) η allowed :=
  eventually_atTop.1 <| Eventually.mono h fun u ⟨_, _, hard, above⟩ j small A hA => hard u rfl A (hA.mono (above j small))

theorem quantum_hintProblem (h : (quantumCircuits G advice).HintProblemIsHard (Above allowed)) :
    PostQuantum.HintProblemIsHard G advice allowed := by
  refine eventually_atTop.1 (h.mono ?_)
  rintro u ⟨S, _, hard, above⟩ j small ⟨A, size, solves⟩
  obtain ⟨source, distinct, copies⟩ := selects_hintString (n := 2 ^ u) (s := (2 ^ u) ^ 3)
  obtain ⟨g, x, fails⟩ := hard u rfl (fun p => A (hintString p)) ((size.restrict _ source distinct copies).mono (above j small))
  exact fails.not_ge (le_success (Nat.two_pow_pos j) (above j small) g x (solves g.flatten x))

/-! ## The conclusions -/

theorem _root_.ThreeXors.PostQuantum.Hides.onDescriptions {l t S : ℕ} {O : CircuitObfuscation.Obfuscator l t}
    (h : PostQuantum.Hides G advice O S) : (onDescriptions O).Secure (quantumCircuits G advice) S (1 / S) :=
  secure_onDescriptions h

theorem quantum_polynomial_conclusions :
    PostQuantum.PolynomialConclusions G advice → (quantumCircuits G advice).PolynomialConclusions
  | ⟨encryption, short⟩ => ⟨encryption, short_input_obfuscators PostQuantum.Hides.onDescriptions short⟩

theorem quantum_subexponential_conclusions :
    PostQuantum.SubexponentialConclusions G advice → (quantumCircuits G advice).SubexponentialConclusions
  | ⟨encryption, perfect, ⟨_, _, obf, eval, setup⟩, _, _, obf', eval', plain⟩ =>
    ⟨encryption, perfect_obfuscators PostQuantum.Hides.onDescriptions perfect,
      obfuscator_with_setup PostQuantum.Hides.onDescriptions obf eval setup,
      plain_obfuscator PostQuantum.Hides.onDescriptions obf' eval' plain⟩

end ThreeXors.Paper
