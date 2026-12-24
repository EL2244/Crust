import UnconditionalEncryption.Security.Strategy
import Shared.Complexity.Circuit.Gates

/-! # The two phases of a Boolean adversary are one circuit -/

noncomputable section
namespace UnconditionalEncryption
open Complexity Finset

private theorem hasCirc_netlist {ι κ : Type} [Finite ι] [Finite κ] (C : Netlist ι κ) : HasCirc C.run (gates C) :=
  hasCirc_iff_gates.2 ⟨C.2.rename (fun i => ⟨i, ()⟩) Sigma.fst, fun _ => C.2.run_rename ..⟩

theorem ReadsOneBit.hasCirc {ℓ n : ℕ} {challenge : (F2 → Str ℓ) → Str n} (simple : ReadsOneBit challenge) :
    HasCirc challenge n := by
  refine (HasCirc.pi_const (s := 1) fun i => ?_).mono (by simp)
  obtain ⟨β, j, op, eq⟩ := simple i
  have wire : IsProj fun m : F2 → Str ℓ => m β j := by fun_prop
  exact (IsProj.op (fun b _ => op b) wire wire).congr eq

namespace BooleanAdversary
variable {ℓ : ℕ} {S : Scheme ℓ} (A : BooleanAdversary S)

def strategy : Strategy S where
  prob pk m c b := if m = A.message pk then if A.output pk c = b then 1 else 0 else 0
  nonneg _ _ _ _ := by split_ifs <;> norm_num
  total _ _ := by simp

theorem advantage_strategy : A.strategy.advantage = A.advantage := by
  rw [advantage, Law.pr_eq]
  exact congrArg (· - 1 / 2) (Law.ex_congr _ fun ⟨β, x, y⟩ => by simp [strategy])

/-- If the public key is computed by `s` gates, and each bit of the ciphertext from one bit of the messages, then the guess is the
output of one circuit. -/
theorem exists_circuit {X : Type} [Bits X] {key : X → Str S.pkLength} {s : ℕ} (circuit : HasCirc key s)
    {challenge : (F2 → Str ℓ) → Str S.ctLength} (simple : ReadsOneBit challenge) :
    ∃ guess : X → F2, HasCirc guess (A.size + S.ctLength + s) ∧ ∀ x, A.strategy.answer (key x) challenge = .pure (guess x) := by
  refine ⟨fun x => A.output (key x) (challenge (A.message (key x))), ?_, fun x => Law.ext' fun φ => ?_⟩
  · have messages : IsProj fun (o : F2 × Fin ℓ ⊕ Fin A.stateLength → F2) β i => o (.inl (β, i)) := by fun_prop
    have wiring : IsProj fun p : (F2 × Fin ℓ ⊕ Fin A.stateLength → F2) × Str S.ctLength =>
        Sum.elim (fun i => p.1 (.inr i)) p.2 := by fun_prop
    have second := (simple.hasCirc.comp_proj messages).share ((hasCirc_netlist A.guess).comp_proj wiring)
    have whole := (IsProj.apply ()).comp_circ ((second.comp (hasCirc_netlist A.choose)).comp circuit)
    have size_eq : A.size = gates A.choose + gates A.guess := rfl
    exact (whole.mono (t := A.size + S.ctLength + s) (by omega)).congr fun _ => rfl
  · rw [Strategy.ex_answer, sum_comm]
    simp [strategy]

end BooleanAdversary
end UnconditionalEncryption
