import EKEX.Sessions.Quantum.Gain
import EKEX.Sessions.Quantum.Detector
import EKEX.Sessions.ViewCircuits

/-! # Detecting Bob's string is a test about as large as Eve -/

noncomputable section
namespace EKEX.Strategy.Circuit
open Complexity Function Matrix Shared.Quantum Watching
variable {G : EKEX.GateSet} {In : Type} [Bits In] {n q size : ℕ} {eve : Strategy In n} (E : eve.Circuit G q size)
  {P : Protocol} (hW : P.runs ≤ 696) (C : Setting P In n) {i : ℕ}

theorem sizedTest (hi : i ≤ 160) :
    SizedTest G (fun H d => (coin (E.detects hW i (C.string d) H (C.read d))).map fun b (_ : Unit) => b)
      (size + 2 ^ 76) (size + 2 ^ 76) := by
  have : DecidableEq C.Point := Classical.decEq _
  have both := IsProj.id (α := (C.Wire → Bool) × Block)
  have test := (HasCirc.decideEq (((isProj_stringIn hW).comp both.snd).hasCirc (s := 0))
    ((C.isProj_string.comp both.fst).hasCirc (s := 0))).mono (t := 1392) (by rw [len_fun, len_bool, Fintype.card_fin]; omega)
  obtain ⟨A, watched, acts⟩ := (E.program.rewind E.out).watch test i (by have := E.room; omega)
  have load := (Watching.Program.gates ((implementable_xorOracle (universal G)
    ((E.wired.comp C.isProj_read).hasCirc (s := 0))).mono le_rfl (Nat.zero_le E.ancillas) le_rfl)).encodes
  obtain ⟨g, w, small, tests⟩ := (load.andThen watched).tests
  have total : g + w ≤ size + 2 ^ 76 := by
    have fits := E.small
    have wires := C.card_wire hW
    generalize Fintype.card C.Wire = inputs at small wires
    generalize Fintype.card E.Qubit = qubits at small fits
    linarith only [small, fits, wires, Nat.mul_le_mul_right q hi]
  refine SizedTest.mono (s := g + w) (w := w) ⟨_, _, tests, by simp, le_rfl⟩ total ((Nat.le_add_left w g).trans total) fun H d => ?_
  simp only [detects, detection, ← mulVec_mulVec, xorOracle_mulVec_ket, Bool.false_xor, normSq_ket]
  simp only [← sideBySide_ket, acts, normSq_sideBySide, normSq_ket, one_mul, decide_eq_true_eq, level]

/-- The test that says whether a query was detected. -/
def detector (i : ℕ) (f : Block → Block) (y : P.Messages × (Fin P.runs → Bool)) : Law Bool :=
  (unif Hash).bind fun H => coin (E.detects hW i y.2 H (C.view H y.1 (f (H (C.target y.2)))))

theorem pr_detector (f : Block → Block) (m : P.Messages) (x : Fin P.runs → Bool) :
    (E.detector hW C i f (m, x)).pr (· = true) = E.detected hW C i f m x :=
  Law.ex_congr (unif Hash) fun _ => pr_coin (E.detects_nonneg ..) (E.detects_le_one ..)

theorem amplifiesTest (short : len P.Messages ≤ 2 ^ 60) (hi : i ≤ 160) {f : Block → Block} (hf : IsProj f) {U V : ℝ}
    {slack : ℕ} (hU : size + 2 ^ 87 * (10 * slack + 6) ≤ U) (hV : 2 ^ 11 * size + 2 ^ 98 * (slack + 1) ≤ V) :
    (observers G).AmplifiesTest (E.detector hW C i f) U V slack := by
  intro α _ pre input samples
  have size₁ : len (P.Messages × (Fin P.runs → Bool)) ≤ 2 ^ 61 := by rw [len_prod, len_fun, len_bool, Fintype.card_fin]; omega
  have run := (C.sizedTest hW (fun H v x => (coin (E.detects hW i x H v)).map fun b (_ : Unit) => b) (E.sizedTest hW C hi) hf).comp
    ((IsProj.id (α := α × (P.Messages × (Fin P.runs → Bool)) × Bool)).snd.fst.hasCirc (s := 0)) (by omega)
  have all := IsProj.id (α := (α × (P.Messages × (Fin P.runs → Bool)) × Bool) × (Unit → Bool))
  have say : IsProj fun b : Bool => if b then some false else none
    | .inl _ => .inl ⟨(), funext fun b => by cases b <;> rfl⟩
    | .inr _ => .inr ⟨0, funext fun b => by cases b <;> rfl⟩
  have answer := Samples.pure (say.comp_circ (HasCirc.boolOp and (all.fst.snd.snd.hasCirc (s := 0))
    (((IsProj.apply ()).comp all.snd).hasCirc (s := 0))))
  have two := len_answer
  have whole := ((samples.sizedTest (by rw [len_prod, len_bool]; omega)).bind (run.bind (answer.sizedTest (by omega)))).amplifies
    (U := U) (V := V) input (by push_cast; linarith) (by push_cast; linarith)
  refine (congrArg (fun K => (observers G).Amplifies K U V) (funext fun x => ?_)).mp whole
  exact Law.bind_comm (unif Hash) (pre x) _

end EKEX.Strategy.Circuit
