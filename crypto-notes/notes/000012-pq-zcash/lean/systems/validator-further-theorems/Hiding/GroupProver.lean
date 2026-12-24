import Validator.ValidatorParts.Sig
import Acceptance.WalletRows.Fill
/-! The groups' prover as it shows itself; a release. Stmt, Wit, Seat, More are those of the validator. -/
namespace ByteValidator
/-- A group: statement, ports (1,696 B, then pc), witness. What a prover yields from its tape: symbols by place; a message from the coins so far. -/
structure Grp where
  (x : Stmt) (po : Nat) (w : Wit) (s : Seat) (z : More)
abbrev Body' := (Fin 2 → Fin (2 ^ 28) → Fin 2) → (Nat → Str) × (List Str → Str)
/-- Blocks; the approval's type; statement, body and wire of each group to be sealed. -/
abbrev Bundle := List Str × Str × List (Stmt × Str × Str)
/-- Compiled code. core reads the witness; sim reads statement, ports and all seven coins. ok tests the tables of branch, step, K ([]: the approval's);
plain admits the last coin; places are those that coin 7 opens. pack cuts stub and body (key, ports, pc, ..) of group j, wire stub and
wire of an approval, from what is shown; check, chap (type, txid, g, pc) are Derive and Check on these.
lax is V, but of the last block it tests only formats, fee > 0, a live anchor, an id if vbal < 0, cover, proofs and Tie on V's roots.
owed is V (true) or lax less the proofs of the last block, seals counted at their longest: the approval's type, the groups to be sealed.
room tests the files of a branch and gives its cap on bytes. close makes seals, wrap puts them in. -/
structure Prover (Fl : Type) where
  (core : Cfg → Fl → Grp → Body') (sim : Fl → Stmt → Nat → List Str → Body') (ok : Fl → List Nat → Bool)
  (plain : Fl → Stmt → List Str → Bool) (places : Str → List Nat) (lax : Cfg → Fl → Coin → Log → List Str → Option Report)
  (pack : Fl → List (Stmt × Nat) → List Str → Nat → Pg 0 (Str × Str)) (wire : Fl → Str → Str → Nat → Str → List Str → Pg 0 (Str × Str))
  (check : Fl → Stmt → Str → Pg 0 Bool) (chap : Fl → Str → Str → Nat → Str → Str × Str → Pg 0 Bool) (wrap : List Str → List Str → List Str)
  (owed : Bool → Cfg → Fl → Coin → Log → List Str → Option (Str × List Stmt)) (close : Cfg → Fl → Bundle → Pg 0 (List Str))
  (room : Cfg → Fl → Coin → Str → Option Nat)
def Pg.bind {α β : Type} (f : α → Pg 0 β) : Pg 0 α → Pg 0 β
  | out o => f o
  | ask p k => ask p fun a => (k a).bind f
  | press q _ => q.u.elim0
def Pg.Deep {α : Type} : Pg 0 α → Nat → Prop
  | ask _ k, n => 0 < n ∧ ∀ a, (k a).Deep (n - 1)
  | _, _ => True
/-- All tests pass: a; else b. -/
def allQ {α : Type} (l : List (Pg 0 Bool)) (a b : Q α) : Q α := l.foldr (fun t u => t.play (·.u.elim0) (if · then u else b)) a
def flag {α : Type} (u : Nat) (t : Q α) : Q α := .ask [] (some ⟨u, [], [], [], [], none⟩) fun _ => t
/-- The coins of a release: by group key, tape, salts, leaves; a key never shown; two answers a round. -/
structure Lot where
  (key : Fin 8 → Wd 32) (sy : Fin 8 → Fin 2 → Fin (2 ^ 28) → Fin 2) (salt : Fin 8 → Fin 65536 → Wd 32) (leaf : Fin 8 → Fin 65536 → Wd 64)
  (key' : Wd 32) (ans : Fin 7 → Fin 2 → Ans)
/-- The call of height h + 1 at place p over the words c of round i; absent groups give 0; the top call holds the nonce. -/
def sheaf (i no : Nat) (c : List Str) : Nat → Nat → Str
  | 0, p => two 31 (7 * 2 ^ 40 + (i + 1) * 2 ^ 34 + 2 ^ 32) c[2 * p]! (c.getD (2 * p + 1) [])
  | h + 1, p => two 31 (7 * 2 ^ 40 + (i + 1) * 2 ^ 34 + (h + 2) * 2 ^ 32 + no) (H (sheaf i 0 c h (2 * p)))
      (if (2 * p + 1) * 2 ^ (h + 1) < c.length then H (sheaf i 0 c h (2 * p + 1)) else [])
/-- Nonces in order, from no on: the first on b zero bits whose coin (number k on zero bits) is admitted; none after two refusals. -/
def tries {α : Type} (b : Nat) (ask : Nat → Fin 2 → (Ans → Q α) → Q α) (co : Fin 2 → Ans → Option Str) (e : Option (Nat × Str × Str) → Q α) :
    Nat → Nat → Fin 2 → Q α
  | 0, _, _ => e none
  | f + 1, no, k => ask no k fun a => if val (a 0).1 % 2 ^ b ≠ 0 then tries b ask co e f (no + 1) k else match co k a with
    | some y => e (some (no, (a 0).1.drop 32, y))
    | none => if k = 1 then e none else tries b ask co e f (no + 1) 1
/-- A release of one octet J. Mode 0 is the prover on a uniform tape. From mode n on, coins replace: 1 G's answers on zero bits, which are
then set; 2 unopened leaves; 3 the prover. It shows digests, nonces, and by group key, messages, ALL leaves, opened salts and columns. -/
def release {α Fl : Type} (B : Prover Fl) (n : Nat) (c : Cfg) (fl : Fl) (L : Lot) (J : List Grp) (e : List Str → Q α) : Q α :=
  let x := (J.map (·.x)).headD default; let rd := fun a : Ans => a.out 32704 1
  let co := (List.finRange 7).foldl (fun l i => l ++ [rd (L.ans i (if B.plain fl x (l ++ [rd (L.ans i 0)]) then 0 else 1))]) []
  let op := B.places co[6]!; let tl := fun i s => (H s).take 60 ++ le 3 (x.g / 8) ++ le 1 (i + 1)
  let G := J.zipIdx.map fun (y, j) => let j := Fin.ofNat 8 j; let b := if n < 3 then B.core c fl y (L.sy j) else B.sim fl y.x y.po co (L.sy j)
    let cs := fun p => (L.salt j (.ofNat _ p)).1 ++ b.1 p
    let lv := (Array.range 65536).map fun p => if n < 2 ∨ p ∈ op then H (frame 28 0 (cs p)) else L.leaf j (.ofNat _ p)
    let rt := frame 31 (5 * 2 ^ 40) (le 112 (y.po / 2 ^ 13568) ++ (List.range 64).flatMap (tn 29 (lv[·]!) 10))
    ((L.key j).1, x.nx ++ le 1696 y.po ++ H rt, b.2, cs, lv.toList)
  let c1 := fun κ s => H (frame 30 (2 ^ 32) (κ ++ s)); let w := G.map fun y => c1 y.1 y.2.1
  let w' := (sheaf 0 0 ((G.take 1).map (c1 L.key' ·.2.1) ++ w.tail) 2 0).take 128
  (List.finRange 7).foldr (fun (i : Fin 7) f (w : List Str) l ds ns cs => let b := if i = 6 then 20 else 18
    tries b (fun no k => let s := sheaf i no w 2 0; callQ 4 "q" (x.ty ++ x.nx ++ x.nr ++ l ++ ds ++ tl i s)
        (some ⟨1, x.pre, s, s, w', if n < 1 then none else L.ans i k⟩))
      (fun k a => some (rd (if n < 1 then a else L.ans i k)) |>.filter fun y => B.plain fl x (cs ++ [y]))
      (·.elim (e []) fun (no, l, y) => let cs := cs ++ [y]; f ((w.zip G).map fun (u, g) => H (two 30 ((i + 2) * 2 ^ 32) u
        (H (frame 31 (6 * 2 ^ 40 + i + 2) (x.nx ++ g.2.2.1 cs))))) l (ds ++ tl i (sheaf i no w 2 0)) (ns ++ le 4 no) cs) (2 ^ (b + 11)) 0 0)
    (fun _ _ ds ns cs => let o := B.places cs[6]!; e (ds :: ns :: G.flatMap fun g => g.1 :: (List.range 6).map (fun i => g.2.2.1 (cs.take (i + 1))) ++
      g.2.2.2.2 ++ ((List.range 65536).filter (· ∈ o)).map g.2.2.2.1)) w (zero 32) [] [] []
/-- A program: it calls G, has octets proved and ports approved, on any net and files, and names words under the tag of no relation. -/
inductive Hg (Fl α : Type) | out (o : α) | ask (p : Pt) (k : Ans → Hg Fl α) | prove (c : Cfg) (fl : Fl) (J : List Grp) (k : List Str → Hg Fl α)
  | approve (fl : Fl) (q : Req 1) (z : Wd 32) (pc : Wd 112) (k : List Str → Hg Fl α) | plant (d : Str) (k : Hg Fl α)
end ByteValidator
