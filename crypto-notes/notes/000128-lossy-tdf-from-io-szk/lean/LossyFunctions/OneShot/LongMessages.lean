import LossyFunctions.OneShot.Circuits.Parallel
import Shared.Cryptography.Basic
import Shared.Quantum.Circuits.Indist

/-!
# From one bit to many

A longer message is signed bit by bit, with one key for each bit. Two different messages differ in some bit, whose key
has then signed twice.
-/

noncomputable section
namespace LossyFunctions
open Complexity Cryptography Filter Function Matrix Shared Shared.Quantum OneShot

namespace OneShotScheme
variable (E : OneShotScheme 1) {l S : ℕ} {ε : ℝ} {M : QuantumModel}

/-- The scheme for `l` bits. -/
@[reducible] def bitwise (l : ℕ) : OneShotScheme l where
  referenceLength := E.referenceLength
  keyLength := E.keyLength * l
  signatureLength := E.signatureLength * l
  setup := E.setup
  qubits r := E.qubits r * l
  generate r := OneShot.parallel fun _ : Fin l => E.generate r
  sign x := OneShot.parallel fun c => E.sign (x.1, fun _ => x.2 c)
  verify x := ∀ c, E.verify (x.1, inLane x.2.1 c, fun _ => x.2.2.1 c, inLane x.2.2.2 c)

theorem acceptance_bitwise (r : Str E.referenceLength) (message : Str l) :
    (E.bitwise l).acceptance r message = ∏ c, E.acceptance r fun _ => message c := by
  simp only [acceptance, ← sum_prod_inLane]
  refine Finset.sum_congr rfl fun key _ => ?_
  have measured (z : Fin (E.qubits r * l) → Bool) :
      firstBits (E.keyLength * l) z = key ↔ ∀ c, firstBits E.keyLength (inLane z c) = inLane key c := by
    simp only [← inLane_firstBits]
    exact inLane_bijective.1.eq_iff.symm.trans funext_iff
  simp only [measured, decide_eq_true_eq, inLane_firstBits]
  rw [← interleave_zeros, act_parallel, proj_interleave fun c z => firstBits E.keyLength z = inLane key c, act_parallel]
  exact outcomeProb_interleave (fun c z => E.verify (r, inLane key c, fun _ => message c, firstBits _ z)) _

variable {E}

theorem SignsOnlyOnce.bitwise
    (h : E.SignsOnlyOnce M (S + 2 * (l + 1) * (E.keyLength + 2 * (E.signatureLength + 1))) ε) :
    (E.bitwise l).SignsOnlyOnce M S (l * ε) := by
  intro A runs
  let part (c : Fin l) (f : Str (E.keyLength * l) × (E.bitwise l).Signed × (E.bitwise l).Signed) :
      Str E.keyLength × E.Signed × E.Signed :=
    (inLane f.1 c, (fun _ => f.2.1.1 c, inLane f.2.1.2 c), fun _ => f.2.2.1 c, inLane f.2.2.2 c)
  have wires (c) : IsProj (part c) := by unfold part inLane; fun_prop
  have each (c) := h _ ((HasQCirc.map M.universal runs ((wires c).hasCirc (s := 0))).mono (by simp; linarith))
  refine le_trans ((E.setup.ex_mono fun r => ?_).trans_eq (E.setup.ex_sum _ _))
    ((Finset.sum_le_sum (s := Finset.univ) fun c _ => each c).trans (by simp))
  simp only [Law.pr_map]
  refine le_trans (Law.pr_mono _ fun f ⟨ne, first, second⟩ => ?_) ((A r).pr_exists_le _)
  obtain ⟨c, ne⟩ := ne_iff.1 ne
  exact ⟨c, fun e => ne (congrFun e 0), of_decide_eq_true first c, of_decide_eq_true second c⟩

theorem monotonic_signsOnlyOnce {l : ℕ → ℕ} (E : ∀ n, OneShotScheme (l n)) : Monotonic fun n => (E n).SignsOnlyOnce M :=
  fun _ _ _ _ _ h le le' A runs => (h A (HasQCirc.mono runs le)).trans le'

end OneShotScheme

/-- A one-shot signature for one bit gives one for messages of any polynomial length. -/
theorem IsOneShotSignature.bitwise {E : ℕ → OneShotScheme 1} {M : QuantumModel} (h : IsOneShotSignature E M)
    {l : ℕ → ℕ} (hl : PolyTime l) : IsOneShotSignature (fun n => (E n).bitwise (l n)) M := by
  have hl := hl.ptime
  have key : PTime enc fun n => (E n).keyLength := PTree.fst h.lengths.ptime
  have signature : PTime enc fun n => (E n).signatureLength := PTree.snd h.lengths.ptime
  exact
    { lengths := by dsimp only; efficient
      setup := h.setup
      qubits := by dsimp only; efficient [h.qubits.call]
      generate := by dsimp only [OneShot.parallel, toLane]; efficient [h.generate.call]
      sign := by dsimp only [OneShot.parallel, toLane]; efficient [h.sign.call]
      verify := by dsimp only; unfold inLane; efficient [h.verify.call]
      correct := fun n pos r mem message => by
        rw [OneShotScheme.acceptance_bitwise]
        exact Finset.prod_eq_one fun c _ => h.correct n pos r mem _
      secure := h.secure.of_reduces (.linear (a := fun _ => 1) (m := l)
        (t := fun n => 2 * (l n + 1) * ((E n).keyLength + 2 * ((E n).signatureLength + 1)))
        (OneShotScheme.monotonic_signsOnlyOnce _) (OneShotScheme.monotonic_signsOnlyOnce _) (by fun_prop)
        (polyBounded_of_pbound (PTime.pbound (by ptime))) (polyBounded_of_pbound hl.pbound)
        (.of_forall fun n S ε _ h => .bitwise (by rwa [one_mul] at h))) }

end LossyFunctions
