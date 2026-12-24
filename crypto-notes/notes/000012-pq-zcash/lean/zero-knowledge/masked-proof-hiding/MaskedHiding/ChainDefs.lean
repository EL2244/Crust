import MaskedHiding.WitnessGameDefs
/-! The compiled chain: a message is absorbed in several numbered calls.  DEFINITIONS ONLY. -/
open Finset Classical
noncomputable section
namespace MaskedHiding
open Reproofs Law

/-- Calls are numbered 0, 1, ...; `last j` says that call j absorbs the last block of its message, so its
answer is a coin.  n calls in all, s is the step; sp is the law of extra public words (unread key words). -/
structure Chunk (Val Co Nn Sn St Sp : Type) where
  last : ℕ → Prop
  n : ℕ
  s : ℕ
  num : ℕ → Sn
  cap : ℕ → Nn → Prop          -- nonces of the other calls
  sp : Law Sp
  dec : Val → Co               -- the coins read or squeezed from an answer
  nxt : Val → St
  y0 : Val

variable {W Ω Msg Val Co Nn Sn Sn' St Wd J A V Z Rc Sp α : Type} (c : Chunk Val Co Nn Sn St Sp)
namespace Chunk
/-- the entries that belong to last calls -/
def keep : List α → List α
  | [] => []
  | y :: l => if c.last l.length then y :: keep l else keep l
def coins (cs : List Val) : List Co := (c.keep cs).map c.dec
/-- the number of messages finished by the calls below j -/
def cnt (j : ℕ) : ℕ := #{i ∈ range j | c.last i}
/-- call j absorbs the first block of its message -/
def First (j : ℕ) : Prop := ∀ i, j = i + 1 → c.last i

/-- at each call the current message is at hand; the hash format picks the block -/
def prover (P : Prover Ω Msg Co J A) : Prover (Sp × Ω) (Msg × Sp) Val J A where
  mask := c.sp.bind fun r => P.mask.map fun ω => (r, ω)
  msg ω cs := (P.msg ω.2 (c.coins cs), ω.1)
  col ω := P.col ω.2

variable [AddCommGroup A] [AddCommGroup V] (I : Iop W Ω Msg Co Nn Sn' St J A V)
/-- every answer gives the next state; ground bits, nonce rule and tests apply to last calls only -/
def iop : Iop W (Sp × Ω) (Msg × Sp) Val Nn Sn St J A V where
  R := I.R
  P w := c.prover (I.P w)
  Ps y := c.prover (I.Ps (c.dec y))
  n := c.n
  s := c.s
  opens ms := I.opens ((ms.take 1 ++ c.keep ms.tail).map Prod.fst)
  cap j := if c.last j then I.cap (c.cnt j) else c.cap j
  pass cs y := c.last cs.length → I.pass (c.coins cs) (c.dec y)
  go cs := c.First cs.length → I.go (c.coins cs)
  ps y := I.ps (c.dec y) ∨ y = c.y0      -- y0 passes, by Fits
  y0 := ⟨c.y0, .inr rfl⟩
  num := c.num
  nxt := c.nxt
  key := I.key
  salt := I.salt

structure Fits : Prop where
  n : c.cnt c.n = I.n
  s : c.cnt c.s = I.s
  last : c.last c.s
  y0 : I.ps (c.dec c.y0)
  num : ∀ i < c.n, ∀ j < c.n, c.num i = c.num j → i = j

/-- call j starts a message and absorbs wd of it alone -/
def Alone (H : Hsh (Msg × Sp) Val Nn St Wd J A V Z Rc) (j : ℕ) (wd : Msg → Wd) : Prop :=
  c.First j ∧ ∀ T d m ms o, ms.length = j → H.ab T d (m :: ms) o = wd m.1
end Chunk

/-- the format with one call a message that absorbs wd of the last message -/
def Hsh.via [AddCommGroup A] [AddCommGroup V] (H : Hsh (Msg × Sp) Val Nn St Wd J A V Z Rc) (Co : Type)
    (wd : Msg → Wd) : Hsh Msg Co Nn St Wd J A V Z Unit :=
  ⟨H.h, H.init, fun T d ms o => ms.head?.elim (H.ab T d [] o) wd, fun _ => ()⟩
end MaskedHiding
