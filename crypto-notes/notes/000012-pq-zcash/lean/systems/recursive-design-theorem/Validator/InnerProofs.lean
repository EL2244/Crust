import Validator.Advice
import Validator.HistoryProof
import Validator.ServiceProof
/-! History and service proofs under the chain id pk. -/
namespace ReadStatement
open InnerProofs
def txI (pk : W) (h : Bool) : Tx := if h then HistoryProof.tx (toW pk) else ServiceProof.tx (toW pk)
def pk0 : W := ⟨0x7b9f63c379b33d6e, 0xaf0633173b0a8b7b, 0xf3f2ced6147cd6dc, 0x3d972ce00c5f1d9a⟩
set_option compiler.extract_closed false in
/-- the texts of the chain are built once -/
def tx0 : List (Thunk Tx) := [false, true].map fun h => .mk fun _ => txI pk0 h
def txM (pk : W) (h : Bool) : Tx := if pk = pk0 then (tx0[h.toNat]'(by cases h <;> decide)).get else txI pk h
@[csimp] theorem tx_M : @txI = @txM := by funext pk h; unfold txM; split; subst pk; cases h <;> rfl; rfl
def accI (pk : W) (f : Cf) (y : Item) : Option Shown := (txI pk (y.headD 0 = 3)).acc f y
def rowsI (pk : W) (i : Fin 512) : List ((Nat → U) → U) := if i.1 < 256 then ServiceProof.rows (toW pk) else HistoryProof.rows (toW pk)
def lanesI (pk : W) (i : Fin 512) : List (Fin 21 → (Nat → U) → U) := if i.1 < 192 then [] else if i.1 < 256 then ServiceProof.lanes (toW pk) else HistoryProof.lanes (toW pk)
def kidsI (pk : W) (A : Adv) (i : Nat) (v : Nat → U) : List Item := let g := fun f (m : CompiledCircuits.HiddenVerifierText.Map) => [item f (tabA i v ∘ m.c)]
  if i = 5 then g 3 A.d.q.hm else if i = 1 then g 3 A.e.h.hm else if i = 3 then g 4 A.sv.hm else []
/-- the link of a service row, as the rows make it and in tagged form -/
def link (T : Nat → U) : List Call := let k : W := ⟨T 284, T 285, T 282, T 283⟩; let g : W := ⟨T 240, T 241, T 242, T 243⟩; let w : W := ⟨T 270 &&& 0xffffff, 0, 0, 0⟩
  ⟨0, 0x1b00000028, k, g, w⟩ :: (Msg.run ⟨1, 12⟩ (1044, [k, g, w])).1
def moreI (pk : W) (i : Fin 512) (v : Nat → U) : List Call := if 192 ≤ i.1 ∧ i.1 < 256 then (List.range 4096).flatMap fun n => link (ServiceProof.T v n) else []
def lvI (i : Fin 512) : Nat → Lv := if i.1 < 256 then ServiceProof.lv (i.1 - 192) else HistoryProof.lv (i.1 - 256)
def codeI (i : Fin 512) : Nat → Code := code (lvI i)
def passI (z : Shown) : Nat → Table → Nat → List U → Bool := pass (lvI z.kind) z
/-- the texts' closed tests; the lanes of an empty row, to be listed -/
def okI (pk : W) : Bool := (txI pk true).fit && (txI pk false).fit
def lanes0 (pk : W) : List (List U) := [0, 1, 15].map fun l => (List.range 21).map (HistoryProof.ex (toW pk) (fun _ => 0) l)
end ReadStatement
