import Validator.Spec
/-! What validator, device and payer show of themselves; a press. Compiled, strict code: a report is made in full before V accepts. -/
namespace ByteValidator
/-- The blocks of a point that are real calls, all different (Apart). -/
def blocks (p : Pt) : Nat :=
  if p.length ≠ 128 then 0 else if p[0]! < 32 then if p[1]! < 2 then 1 else if val ((p.drop 4).take 4) = 0 then 512 else 0
  else if p[5]! ≠ 2 then 1 else if p[7]! = 0 then 256 else 0
def Apart : Prop := ∀ p p' j j', j < blocks p → j' < blocks p' → call p j = call p' j' → p = p' ∧ j = j'
/-- A tree of a seal: n columns of w words, rows of 2^lm H coefficients; ctx is what pass reads.
A seal: its trees, first to last, and their roots; cells of the first lie in runs of 2^g. -/
structure Tree where
  (n w lm H : Nat) (ctx : List F)
structure Seal where
  (trees : List Tree) (roots : List Str) (g : Nat)
/-- Up to eight groups proved on common coins: the seven round points, the calls that each derives from, the places opened;
ctx is what keep reads. An approval is shown alike: three points, 37 places. -/
structure Octet where
  (pts : List Pt) (deps : List (List Pt)) (groups : Nat) (places : List Nat) (ctx : Str)
structure Report where
  (seals : List Seal) (octets apps : List Octet)
/-- V's own coins, for the test of its files. -/
abbrev Coin := Fin (2 ^ 26) → F
/-- run c files r g blocks accepts with a report; r are its own coins. pass and keep test ONE column at one place:
of a tree, given a value from the next tree's table; of a group, given its messages 2 and 7. They see no log. Four bases
of F are shown: symbols and points of groups, words and points of seals. -/
structure Validator where
  Files : Type
  run : Cfg → Files → Coin → Log → List Str → Option Report
  pass : Tree → F → Nat → Str → Bool
  keep : Files → Octet → Str → Str → Nat → Str → Bool
  (ze wt tf om : List F)
/-- The prover on z, k and tape symbols: columns, message 2 from coin 1, message 3 from coins 1, 2. The places that coin 3 opens.
expand, on the port, the three coins and free bytes: messages 2, 3, opened columns. Compiled code that calls neither G nor H. -/
structure Device where
  core : Str → Str → Str → (Nat → Str) × (Str → Str) × (Str → Str → Str)
  places : Str → List Nat
  expand : Str → Str → Str → Str → Str → Str × Str × List Str
/-- A round of a press: key, txid, the strings under d_1, a digest never shown, the blocks to be set in G's answer. -/
structure Mark where
  (u : Nat) (m c1 rt shade : Str) (put : Option Ans)
/-- A tree of calls of G; one after another; its result on a log, if that holds all points asked. -/
inductive Q (α : Type) | done (a : α) | ask (p : Pt) (n : Option Mark) (k : Ans → Q α)
def Q.bind {α β : Type} : Q α → (α → Q β) → Q β
  | done a, f => f a
  | ask p n k, f => ask p n fun a => (k a).bind f
def Q.run {α : Type} (g : Log) : Q α → Option α
  | done a => some a
  | ask p _ k => (g p).bind fun a => (k a).run g
/-- G on a long input: 80 bytes a call, chained by 40; the last call bears the mark. -/
def chainQ {α : Type} (a : Nat) (n : Option Mark) (e : Ans → Q α) : Nat → Nat → Nat → Nat → Str → Str → Str → Q α
  | 0, _, f, r, c, p, _ => .ask (gpt a (f + 2) r 0 c p) n e
  | k + 1, i, f, r, c, p, d => .ask (gpt a f r i c p) none fun y => chainQ a n e k (i + 1) 0 0 ((y 0).1.take 40) (d.take 80) (d.drop 80)
def callQ {α : Type} (a : Nat) (ro : String) (d : Str) (n : Option Mark) (e : Ans → Q α) : Q α :=
  let k := (d.length - 1) / 80; let r := d.length - 80 * k; chainQ a n e k 0 1 r (role ro) (d.take r) (d.drop r)
/-- Region i of the tape under tk: n bytes of H's long output. -/
def region (tk : Str) (n i : Nat) : Str := xof (frame 31 (8 * 2 ^ 40 + i) tk) n
/-- A request to key u: group, type, blind, txid, the rest. Its coins, for modes above 0. -/
structure Req (U : Nat) where
  (u : Fin U) (g : Fin 4096) (ty k m : Wd 32) (aux : Wd 96)
structure Luck where
  (tk key key' : Wd 32) (sy : Wd 24426) (salt : Fin 1024 → Wd 32) (leaf : Fin 1024 → Wd 64) (ans : Fin 3 → Ans)
/-- A press, 15 calls. Mode 0 is the device. From mode n on, coins replace: 1 tk; 2 the tape; 3 G's answers, which are then set; 4 unopened
leaves; 5 the prover. It shows key, messages, ALL leaves, opened salts and columns: stub and wire are functions of these and pc. -/
def press {α : Type} {U : Nat} (D : Device) (n : Nat) (hm z tn Y : Str) (L : Luck) (q : Req U) (e : List Str → Q α) : Q α :=
  (fun f => if n = 0 then callQ 1 "tk" (tn ++ zf 256 (q.ty ++ z ++ q.k ++ q.m ++ q.aux ++ le 4 q.g)) none fun a => f (a.out 32 0)
    else Nat.repeat (fun t => .ask [] none fun _ => t) 4 (f L.tk)) fun tk =>
  let sy := if n < 2 then (List.range 69).flatMap (region tk 354) else L.sy
  let key := if n < 2 then region tk 32 8192 else L.key
  let salt := fun p => if n < 2 then (region tk (32 * (p % 4 + 1)) (4096 + p / 4)).drop (32 * (p % 4)) else L.salt (.ofNat _ p)
  let rd := fun (i : Fin 3) (a : Ans) => a.out [416, 816, 222][i] 1; let co := fun i => rd i (L.ans i); let op := D.places (co 2)
  let pc := lk hm q.k Y; let x := if n < 5 then D.core z q.k sy else let y := D.expand pc (co 0) (co 1) (co 2) sy
    (fun p => ((op.zip y.2.2).lookup p).getD [], fun _ => y.1, fun _ _ => y.2.1)
  let lv := (List.range 1024).map fun p => if n < 4 ∨ p ∈ op then H (frame 28 0 (salt p ++ x.1 p)) else L.leaf (.ofNat _ p)
  let rt := frame 31 (5 * 2 ^ 40) (pc ++ (List.range 64).flatMap (ByteValidator.tn 29 (lv[·]!) 4))
  let c1 := fun κ => two 30 (q.g * 2 ^ 36 + 2 ^ 32) (κ ++ q.m) (H rt)
  let nx := fun i c y => H (two 30 (i * 2 ^ 32) c (H (frame 31 (6 * 2 ^ 40 + i) (q.m ++ y))))
  let rnd := fun (i : Fin 3) l ds (f : Str → Str → Q α) => callQ 4 "q a" (q.ty ++ q.m ++ l ++ le 4 (i + 1) ++ le 28 q.g ++ ds)
    (some ⟨q.u, q.m, c1 key, rt, (H (c1 L.key')).take 60, if n < 3 then none else L.ans i⟩) fun a =>
    f ((a 0).1.drop 32) (if n < 3 then rd i a else co i)
  let h1 := H (c1 key); let d1 := h1.take 60
  rnd 0 (zero 32) d1 fun l a => let m2 := x.2.1 a; let h2 := nx 2 h1 m2; let d2 := d1 ++ zero 4 ++ h2.take 60
  rnd 1 l d2 fun l b => let m3 := x.2.2 a b
  rnd 2 l (d2 ++ zero 4 ++ (nx 3 h2 m3).take 60) fun _ c => let o := D.places c
  e (key :: m2 :: m3 :: lv ++ ((List.range 1024).filter (· ∈ o)).map fun p => salt p ++ x.1 p)
/-- The link's matrix that files name; the device on a matrix. ready tests net and files, and gives the least fee and the last height.
pay proves a wallet's group and asks for a press; where it tries a nonce, the call's mark holds in c1 the string that it hashed.
From its result and the reply come the states to be sealed, and the blocks around a seal's bytes. -/
structure Warden extends Validator where
  (hm : Files → Str) (dev : Str → Device) (X : Type) (ready : Cfg → Files → Coin → Option (Nat × Nat))
  (pay : Cfg → Files → Wallet → Q (X × Req 1)) (calls : X × List Str → List St) (wrap : X × List Str → Str → List Str)
/-- A program: it calls G, presses any of U keys on any request, as often as it likes, and ends. Tries M: at most M calls of letter 3. -/
inductive Pg (U : Nat) (α : Type) | out (o : α) | ask (p : Pt) (k : Ans → Pg U α) | press (q : Req U) (k : List Str → Pg U α)
def Pg.play {U : Nat} {α β : Type} (P : Req U → (List Str → Q β) → Q β) (e : α → Q β) : Pg U α → Q β
  | out o => e o
  | ask p k => .ask p none fun a => (k a).play P e
  | press q k => P q fun y => (k y).play P e
def Pg.Tries {α : Type} : Pg 0 α → Nat → Prop
  | ask p k, M => ∃ M', M' + (if p[0]! = 3 then 1 else 0) ≤ M ∧ ∀ a, (k a).Tries M'
  | _, _ => True
/-- Each step is ONE call on 128 bytes: a real block of a point, or a string that is no such call; e holds at the end. -/
def Pg.Calls {U : Nat} {α : Type} (e : α → Prop) : Pg U α → Prop
  | out o => e o
  | ask p k => (∃ j : Fin 512, (j.1 < blocks p ∨ p.length = 128 ∧ j = 0 ∧ ∀ q, ∀ i < blocks q, call q i ≠ p) ∧
      ∀ a a', a j = a' j → k a = k a') ∧ ∀ a, (k a).Calls e
  | press _ k => ∀ y, (k y).Calls e
end ByteValidator
