import PerfectCorrectness.Definitions
import Shared.Complexity.PolyTime.Bits.Renaming
import Shared.Complexity.PolyTime.Circuit.Netlist
import Shared.Complexity.PolyTime.Circuit.Sized
import Shared.Cryptography.Basic
import Shared.Cryptography.PublicKey.Padding

/-!
# From one output to many

The paper obfuscates circuits with one output, and the library asks for circuits with `n` outputs. We pad such a circuit and
obfuscate each of its outputs separately.
-/

noncomputable section
namespace PerfectCorrectness
open Complexity Cryptography Filter Shared

section OneLength
variable {n N S : ℕ} {P P' : Type} {ε : ℝ}

/-- The circuit `C`, padded to the size `N`, with only its output `j`. -/
def oneOutput (C : Gates (Fin n) (Fin n) n) (j : Fin N) : Gates (Fin N) (Fin 1) N :=
  (Padding.circuit N C).rename id fun _ => j

theorem run_oneOutput (le : n ≤ N) (C : Gates (Fin n) (Fin n) n) (j : Fin N) (z : Str N) :
    (oneOutput C j).run z = fun _ => Padding.write N (C.run (Padding.read z)) j := by
  rw [oneOutput, Gates.run_rename, Padding.run_circuit le]
  rfl

/-- One program for each output. The list of programs is written down by `φ`. -/
def outputByOutput (n : ℕ) (O : Obfuscator N N 1 P) (φ : (Fin N → P) ≃ P') : Obfuscator n n n P' where
  obf C := (Law.pi fun j => O.obf (oneOutput C j)).map φ
  eval program x := Padding.read fun j => O.eval (φ.symm program j) (Padding.write N x) 0

variable {O : Obfuscator N N 1 P} {φ : (Fin N → P) ≃ P'}

theorem outputByOutput_correct (le : n ≤ N) (h : O.Correct 0) : (outputByOutput n O φ).Correct 0 := fun C => by
  have each (j : Fin N) := (Law.pr_pi_apply (fun j => O.obf (oneOutput C j)) j _).trans_le (h (oneOutput C j))
  refine le_trans (Law.pr_mono (Law.pi _) fun programs wrong => ?_)
    ((Law.pr_exists_le_card_mul_const _ each).trans (by simp))
  by_contra! right
  refine wrong (funext fun x => ?_)
  have fits : Nat.card (Fin n) ≤ N := by simpa using le
  simp only [outputByOutput, φ.symm_apply_apply, right, run_oneOutput le, Padding.read_write fits]

theorem outputByOutput_hides [Bits P] [Bits P'] (le : n ≤ N) (hφ : IsProj φ) (h : O.Hides S ε) :
    (outputByOutput n O φ).Hides S (N * ε) := fun C C' same =>
  have each (j : Fin N) := h (oneOutput C j) (oneOutput C' j) (funext fun z => by simp only [run_oneOutput le, same])
  ((Indist.pi each).map_proj hφ).mono le_rfl (by simp)

end OneLength

theorem ptime_oneOutput {α : Type} {e : α → Tree} {n N : α → ℕ} {C : ∀ a, Gates (Fin (n a)) (Fin (n a)) (n a)}
    {j : ∀ a, Fin (N a)} (hn : PTime e n) (hN : PTime e N) (hC : PTime e C) (hj : PTime e j) :
    PTime e fun a => oneOutput (C a) (j a) := by
  have padded : PTime e fun a => Padding.circuit (N a) (C a) := by ptime
  exact (padded.uGates.relabel (φ := fun _ => id) (ψ := fun a (_ : Fin 1) => j a) .var hj.weaken).ptime (by ptime)

/-- It is enough to obfuscate circuits with one output, at some size `N n ≥ n`. -/
theorem perfectObfuscationExists_of_one_output {N : ℕ → ℕ} {P : ℕ → Type} [∀ n, Bits (P n)] [∀ n, Coded (P n)]
    [∀ n, Coded (Idx (P n))] [∀ n, AddCommGroup (P n)] [∀ n, LinearBits (P n)] {O : ∀ n, Obfuscator (N n) (N n) 1 (P n)}
    (hN : PTime enc N) (le : ∀ n, n ≤ N n) (hO : Obfuscator.IsEfficient O) (perfect : ∀ n, (O n).Correct 0)
    (hides : Polynomially fun n => (O n).Hides) (hP : PSpace enc P := by ptime) : PerfectObfuscationExists Polynomially := by
  obtain ⟨p, φ, hp, hφ, write, read⟩ := (PSpace.arrow (ι := fun n => Fin (N n)) (by ptime) hP).exists_rename
  refine ⟨p, fun n => outputByOutput n (O n) (φ n), ?_, fun n => outputByOutput_correct (le n) (perfect n), ?_⟩
  · constructor <;> dsimp only [outputByOutput] <;> efficient [hO.obf.call, hO.eval.call₂, ptime_oneOutput]
  · refine hides.of_reduces (.linear (by monotonic) (by monotonic) (.const 1) (.const 0)
      (polyBounded_of_pbound hN.pbound) ?_)
    exact .of_forall fun n S ε _ h => (outputByOutput_hides (le n) (hφ n).proj h).mono (by omega) le_rfl

end PerfectCorrectness
