import Shared.Probability.Basic
import Shared.Cryptography.Ideal.Basic
import SemiHonest.Definitions

/-!
# Renaming the outputs

If each party can translate between two outputs, knowing only its own input, then it does not matter which of them it is to
learn. This is the last sentence of the proof of Corollary 8.21.
-/

noncomputable section
namespace SemiHonest
open Cryptography

variable {X Y OA OB OA' OB' : Type}

/-- Given a party's input, its two outputs determine each other. -/
structure Interchangeable (fA : X → Y → OA) (fB : X → Y → OB) (gA : X → Y → OA') (gB : X → Y → OB') : Prop where
  alice : ∀ x y y', fA x y = fA x y' ↔ gA x y = gA x y'
  bob : ∀ x x' y, fB x y = fB x' y ↔ gB x y = gB x' y

/-- Run the protocol, and then let each party rename its output. -/
def relabel (P : Protocol X Y OA OB) (a : X → OA → OA') (b : Y → OB → OB') : Protocol X Y OA' OB' :=
  { P with
    alice := { P.alice with output := fun x r t => (P.alice.output x r t).map (a x) }
    bob := { P.bob with output := fun y s t => (P.bob.output y s t).map (b y) } }

section Relabel
variable (P : Protocol X Y OA OB) (a : X → OA → OA') (b : Y → OB → OB')

theorem asked_relabel : (relabel P a b).alice.asked = P.alice.asked ∧ (relabel P a b).bob.asked = P.bob.asked := by
  constructor <;> funext turn x r t H <;> exact congrArg (_ ++ ·) (QueryAlg.asked_map _ _)

theorem history_relabel (H x r y s) (n : ℕ) : (relabel P a b).history H x r y s n = P.history H x r y s n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun t => t ++ [if n % 2 = 0 then (P.alice.say x r t).run H else (P.bob.say y s t).run H]) ih

theorem execute_relabel (x : X) (y : Y) : (relabel P a b).execute x y = (P.execute x y).map fun w =>
    { w with viewA := { w.viewA with }, viewB := { w.viewB with }, outputs := (a x w.outputs.1, b y w.outputs.2) } := by
  refine Law.ext' fun φ => (unif P.Oracle).ex_congr fun H => P.alice.tape.ex_congr fun r => P.bob.tape.ex_congr fun s =>
    congrArg φ ?_
  have same := history_relabel P a b H x r y s P.messages
  have alice := (P.alice.output x r (P.history H x r y s P.messages)).run_map (O := H) (a x)
  have bob := (P.bob.output y s (P.history H x r y s P.messages)).run_map (O := H) (b y)
  simp only [Party.view, (asked_relabel P a b).1, (asked_relabel P a b).2, ← alice, ← bob]
  rw [← same]
  rfl

end Relabel

variable {fA : X → Y → OA} {fB : X → Y → OB} {gA : X → Y → OA'} {gB : X → Y → OB'}

theorem Interchangeable.symm (h : Interchangeable fA fB gA gB) : Interchangeable gA gB fA fB :=
  ⟨fun x y y' => (h.alice x y y').symm, fun x x' y => (h.bob x x' y).symm⟩

/-- `Q` is as good a protocol for `gA` and `gB` as `P` is for `fA` and `fB`. -/
structure AsGood (P : Protocol X Y OA OB) (fA : X → Y → OA) (fB : X → Y → OB)
    (Q : Protocol X Y OA' OB') (gA : X → Y → OA') (gB : X → Y → OB') : Prop where
  messages : Q.messages = P.messages
  noOracle : P.NoOracle → Q.NoOracle
  sends {c : ℝ} : P.SendsAtMost c → Q.SendsAtMost c
  queries {k : ℕ} : P.QueriesAtMost k → Q.QueriesAtMost k
  correct {dom : Set (X × Y)} {ε : ℝ} : P.Correct dom fA fB ε → Q.Correct dom gA gB ε
  privacy {dom : Set (X × Y)} {T : ℕ} {ε : ℝ} : P.Private dom fA fB T ε → Q.Private dom gA gB T ε

/-- Interchangeable outputs have the same protocols. -/
theorem Interchangeable.exists_protocol [Nonempty X] [Nonempty Y] (h : Interchangeable fA fB gA gB) (P : Protocol X Y OA OB) :
    ∃ Q, AsGood P fA fB Q gA gB := by
  let a (x : X) (o : OA) := gA x (Function.invFun (fA x) o)
  let b (y : Y) (o : OB) := gB (Function.invFun (fB · y) o) y
  have ha (x y) : a x (fA x y) = gA x y := (h.alice _ _ _).1 (Function.apply_invFun_apply (f := fA x))
  have hb (x y) : b y (fB x y) = gB x y := (h.bob _ _ _).1 (Function.apply_invFun_apply (f := (fB · y)))
  refine ⟨relabel P a b, rfl, id, id, fun few => ?_, fun correct x y mem => ?_, fun privacy => ⟨?_, ?_⟩⟩
  · rw [Protocol.QueriesAtMost, (asked_relabel P a b).1, (asked_relabel P a b).2]
    exact few
  · rw [execute_relabel, Law.pr_map]
    exact le_trans (Law.pr_mono _ fun w => mt fun right => by simp [right, ha, hb]) (correct x y mem)
  · intro x y y' mem mem' same D few
    rw [execute_relabel, execute_relabel]
    exact privacy.1 x y y' mem mem' ((h.alice _ _ _).2 same) (fun v => D { v with }) fun _ => few _
  · intro x x' y mem mem' same D few
    rw [execute_relabel, execute_relabel]
    exact privacy.2 x x' y mem mem' ((h.bob _ _ _).2 same) (fun v => D { v with }) fun _ => few _

end SemiHonest
