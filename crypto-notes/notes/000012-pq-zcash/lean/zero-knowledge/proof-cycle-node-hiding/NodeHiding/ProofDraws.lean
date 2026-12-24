import NodeHiding.PartInterfaces
/-! One proof on its draws, and games that count attempts. -/
open Finset Classical
noncomputable section
namespace NodeHiding
open Reproofs Law

/-- Any functions.  H t reads neither κ nor the transcript; Γ (hashing, nonce search, the tail)
reads x, κ, all digests and the messages so far.  Columns have a words, salts e words. -/
structure Hsh (X Msg C J K Z : Type) (a e : ℕ) where
  H : J → (Fin e → K) → (Fin a → K) → Z
  Γ : X → (Fin (a + e - 1) → K) → (J → Z) → List Msg → C

/-- κ, all digests, the trace, the opened salts -/
abbrev PRec (Msg C J K Z : Type) (a e : ℕ) :=
  (Fin (a + e - 1) → K) × (J → Z) × View Msg C × (J → Option (Fin e → K))
/-- masks, κ, salts -/
abbrev Dr (Ω J K : Type) (a e : ℕ) := Ω × (Fin (a + e - 1) → K) × (J → Fin e → K)

/-- the record of one proof of x with the table w -/
def prec {X W Ω Msg C J K Z : Type} [Field K] {a e : ℕ} (I : IOP X W Ω Msg C J (Fin a → K))
    (h : Hsh X Msg C J K Z a e) (x : X) (w : W) (d : Dr Ω J K a e) : PRec Msg C J K Z a e :=
  let dg := fun t => h.H t (d.2.2 t) (I.leaf x w d.1 [] t + hankel d.2.1 (d.2.2 t))
  let v := run (I.msg x w d.1) (h.Γ x d.2.1 dg) I.n
  (d.2.1, dg, v, fun t => if I.opened x v.1 v.2.tail t then some (d.2.2 t) else none)

/-- Hid, uniform masks, at least one message -/
structure Hid' {X W Ω Msg C J A : Type} [AddCommGroup A] [Finite A] [Finite Ω] [Nonempty Ω]
    (I : IOP X W Ω Msg C J A) : Prop extends Hid I where
  coins : ∀ x w, I.coins x w = unif Ω
  pos : 0 < I.n

/-- at most N requests to an oracle with a hidden state; the guess and the last state -/
def playS {Req Ans σ : Type} (A : Adversary Req Ans) (O : σ → Req → Law (Ans × σ)) :
    ℕ → σ → List (Req × Ans) → Law (Bool × σ)
  | 0, s, hist => (A.guess hist).map fun b => (b, s)
  | N + 1, s, hist => (A.ask hist).bind fun o => o.elim ((A.guess hist).map fun b => (b, s)) fun rq =>
      (O s rq).bind fun a => playS A O N a.2 ((rq, a.1) :: hist)

/-- steps of up to cap attempts, records shown, Q attempts in all (a step is cut when none are left) -/
def stepG {Req Rc Ob : Type} (A : Adversary Req (List Rc × Option Ob)) (att : Req → Law Rc)
    (res : Req → Rc → Option Ob) (cap N Q : ℕ) : Law Bool :=
  (playS A (fun s q => (retry (att q) (res q) (min cap s)).map fun o => (o, s - o.1.length)) N Q []).map Prod.fst
end NodeHiding
