import PrunedLedger.PressForgeryGame
import PrunedLedger.LinkedSafeAccounts
/-! The forgery game in all four modes, with devices that run Press, and its reading as an adversary of the forgery game. -/
namespace PrunedLedger.M.ForgeryGame.LinkedTokens
set_option synthInstance.maxSize 8000
variable (T : Table) (H : Hash Nat) (S : Scheme Nat) (G : Tokens) {U n : Nat} {X Y : Type} [DecidableEq X]
  [DecidableEq Y] (enc : X ⊕ Y → List Nat) (tg : Press → X → Y)
/-- under Eo a token on s_0 with the blind H(η, A_0) (tag eta) -/
def op (r : Rq) : Op := .sign (eo T r.R.eff) (H .eta [r.η, r.R.eff.a 0]) (if eo T r.R.eff then r.R.eff.s H 0 else r.R.msg H)
/-- out names a key and slot i (Eo: of link j, with its own token if m = 0, else the stamp's; otherwise of cell m) -/
inductive AdvL (U : Nat) (X Y : Type) | out (a : Fin U) (x : X) (y : Eff Nat) (e : LinkedOwners.Ev) (j m i : Nat)
  | pub (a : Fin U) (x : X) (k : List Nat → AdvL U X Y) | strip (a : Fin U) (x : X) (b : Bool) (k : List Nat → AdvL U X Y)
  | aux (a : Fin U) (y : Y) (k : Nat → AdvL U X Y) | corrupt (a : Fin U) (k : Nat → AdvL U X Y)
  | press (a : Fin U) (x : X) (r : Rq) (k : List Nat → AdvL U X Y)
/-- the failing instance of NoForg -/
def Forged (runs : List Press) (k : Nat × Nat) (y : Eff Nat) (e : LinkedOwners.Ev) (j m i : Nat) : Prop :=
  if (T.rowOf y).file = .Eo then j < y.c ∧ (∃ s ∈ (e.2.k j).a.slots[i]?, (s.vk, s.tk) = k ∧
    G.ver (s.ot H) (y.s H 0) (if m = 0 then s.sig else e.2.tok) = true) ∧ ¬ ∃ R ∈ runs, R.key.2 = k.2 ∧ R.eff.s H R.m = y.s H 0
  else ForgeryGame.Forged T H S G runs k y e.1 j m i
open Classical in
/-- u: keys exported and stripped; g: tags and parts given; c: devices corrupted; l: runs -/
noncomputable def forgesL (sd : Fin U → Fin n) :
    AdvL U X Y → List (Fin U × X × Op) → List (Fin U × Y) → List (Fin U) → List Rq → Bool
  | .out a x y e j m i, u, _, c, l => a ∉ c ∧ (a, x, .pub) ∈ u ∧ (a, x, .strip (eo T y)) ∉ u ∧
      Forged T H S G (l.map (·.R)) (((real H enc (sd a)).key x).pair H S) y e j m i
  | .pub a x k, u, g, c, l => forgesL sd (k (Op.pub.run H S G ((real H enc (sd a)).key x))) ((a, x, .pub) :: u) g c l
  | .strip a x b k, u, g, c, l => forgesL sd (k [((real H enc (sd a)).key x).sec b]) ((a, x, .strip b) :: u) g c l
  | .aux a y k, u, g, c, l => forgesL sd (k ((real H enc (sd a)).aux y)) u ((a, y) :: g) c l
  | .corrupt a k, u, g, c, l => forgesL sd (k (sd a)) u g (a :: c) l
  | .press a x r k, u, g, c, l => let d := real H enc (sd a)
      (a ∉ c ∧ (a, tg r.R x) ∉ g ∧ r.tag = d.aux (tg r.R x)) ||
      if r.tag = d.aux (tg r.R x) ∧ (r.R.Ok T H ∧ r.R.m = 0) ∧ r.R.key = (d.key x).pair H S then
        forgesL sd (k ((op T H r).run H S G (d.key x))) u g c (r :: l) else forgesL sd (k []) u g c l
def AdvL.raw : AdvL U X Y → Adv U X Y
  | .out a x y e j m i =>
      if eo T y then let s := (e.2.k j).a.slots.getD i ⟨0, 0, [], 0, 0⟩
        .out a x true s.η (y.s H 0) (if m = 0 then s.sig else e.2.tok)
      else .out a x false 0 ((e.1.a m).msg H (y.tx H)) ((e.1.a m).slots.getD i ⟨0, 0, [], 0, 0⟩).sig
  | .pub a x k => .use a x .pub fun v => (k v).raw | .strip a x b k => .use a x (.strip b) fun v => (k v).raw
  | .aux a y k => .aux a y fun v => (k v).raw | .corrupt a k => .corrupt a fun v => (k v).raw
  | .press a x r k => .try a (tg r.R x) r.tag fun ok => .use a x .pub fun p =>
      if ok ∧ (r.R.Ok T H ∧ r.R.m = 0) ∧ r.R.key = (p.getD 0 0, p.getD 1 0) then .use a x (op T H r) fun v => (k v).raw else (k []).raw
end PrunedLedger.M.ForgeryGame.LinkedTokens
