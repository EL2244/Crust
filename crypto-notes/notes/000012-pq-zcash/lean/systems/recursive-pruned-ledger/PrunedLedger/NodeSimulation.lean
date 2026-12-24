import PrunedLedger.TwoMachineSimulation
import Mathlib.Logic.Function.Basic
/-! The simulated game: Leak draws each r, takes vk as a plain word, and hands r to Sim when it is shown. -/
namespace PrunedLedger.Guard
open Hide Split
variable (P : Rows) (S : Setup) {U : Nat} {α : Type}
def answers (g : Table Tag) : List Call → (List Nat → O Tag) → O Tag
  | [], k => k [] | c :: D, k => LeakSimulator.H g (.call c.1 c.2) fun v => answers g D fun vs => k (v :: vs)
/-- Moves go to Leak (state rs, h, s); calls of H and the box go to Sim (state g, B), which replies. -/
def world (rs : List Nat) : Adv U → Hon U T → LS → Table Tag → Box → O Tag
  | .out b, _, _, _, _ => .ret b
  | .ask c k, h, s, g, B => LeakSimulator.H g (.call c.1 c.2) fun v => world rs (k v) h s g B
  | .boxV x w D k, h, s, g, B => answers g D fun vs => world rs k h s g (B.addV P (tableH D vs) x w D)
  | .boxS x w D k, h, s, g, B => answers g D fun vs => world rs k h s g (B.addS P S (tableH D vs) x w D)
  | .look k, h, s, g, B => world rs (k B) h s g B
  | .move m k, h, s, g, B => (leak (moveL P (envT S rs) B.m h m) s).run g [] fun o g l =>
      world rs (k (Split.build P S B l o.1.1).1) o.1.2 o.2 g (Split.build P S B l o.1.1).2
/-- the signing keys r of all seats -/
def seeds : Pm (List Nat) := decs ((List.range S.nk).map fun i => sigKey .h (S.sk .h .atom i)) .ret
/-- Sim with Leak; Leak first draws each r -/
def simulated (A : Adv U) : O Tag := (leak (seeds S) ⟨[], 0⟩).run (fun _ => none) [] fun o g _ =>
  world P S o.1 A ⟨[], [], []⟩ o.2 g ⟨[], [], []⟩
/-! The same as one play; only Q and Z are read from it. -/
def gameG (rs : List Nat) : Adv U → Hon U T → Box → Play Tag
  | .out b, _, _ => .ret b
  | .ask c k, h, B => .ask c.1 c.2 fun v => gameG rs (k v) h B
  | .boxV x w D k, h, B => askAll D fun H => gameG rs k h (B.addV P H x w D)
  | .boxS x s D k, h, B => askAll D fun H => gameG rs k h (B.addS P S H x s D)
  | .look k, h, B => gameG rs (k B) h B
  | .move m k, h, B => (moveL P (envT S rs) B.m h m).play [] fun o l =>
      gameG rs (k (Split.build P S B l o.1).1) o.2 (Split.build P S B l o.1).2
def playG (A : Adv U) : Play Tag := (seeds S).play [] fun rs _ => gameG P S rs A ⟨[], [], []⟩ ⟨[], [], []⟩
end PrunedLedger.Guard
