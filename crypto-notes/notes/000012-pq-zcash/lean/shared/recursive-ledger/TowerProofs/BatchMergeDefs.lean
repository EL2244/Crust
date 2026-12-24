import TowerProofs.TreeProgramTexts
/-! The batch program and the merge program, op by op, and their validators. Definitions only. -/
namespace TowerProofs.SlotProgramsModel
/-- chaining values of H_it, H_sp, H_an; depth of sp; views: high half, bit j -/
structure UK where
  (hI hS hA : Q × Q)
  (spd vh : Nat)
  bv : Nat → Nat
namespace ChainGlue
variable {V : Type} [Cst V] (u : UK)
def c2 (q : Q × Q) : V × V := (cst q.1, cst q.2)
def p2 (o : List V) : V × V := (h0 o, h0 o.tail)
def in2 (k : V × V → PG V) : PG V := .op .inp fun a => .op .inp fun b => k (h0 a, h0 b)
def fresh (c : Bool) (z : V) (k : V → PG V) : PG V := if c then .op .inp fun o => k (h0 o) else k z
def hsh (lf : TowerField.K) (h a b : V × V) (k : V × V → PG V) : PG V := .op (.call 0 lf [h.1, h.2, a.1, a.2, b.1, b.2]) fun o => k (p2 o)
def hit (a b : V × V) (k : V × V → PG V) : PG V := hsh 0x0a00000040#64 (c2 u.hI) a b k
/-- t (a + b + c) = 0 -/
def nul (t a b : V) (c : Q) (k : PG V) : PG V := sum2 a b c fun x => .op (.enf [(t, x)] (cst 0)) fun _ => k
def tie (t : V) (a b : V × V) (k : PG V) : PG V := nul t a.1 b.1 0 (nul t a.2 b.2 0 k)
def opn (k : V × V → V × V → PG V) : PG V := in2 fun e => in2 fun rt => hsh 0x40#64 (c2 u.hA) e rt fun m => .op (.form [(Q.of (2 ^ 64), u.vh, e.1)] 0) fun x =>
  .op (.enf [] (h0 x)) fun _ => .op (.enf [] e.2) fun _ => in2 fun hr => in2 fun sp => hsh 0x0a00000040#64 m hr sp fun an => k an sp
def up (w : V) : Nat → Nat → V × V → (V × V → PG V) → PG V
  | 0, _, a, k => k a
  | n + 1, i, a, k => bitv u.bv [w] i fun b => .op (.mux b a.1 a.2) fun m => hsh 0x0a00000040#64 (c2 u.hS) (p2 m) (p2 (m.drop 2)) fun y => up w n (i + 1) y k
def near (an sp a : V × V) (w : V) (i : Nat) (k : PG V) : PG V := up u w u.spd i a fun r => bitv u.bv [w] (i + u.spd) fun p => tie p r sp <| sum2 p (cst 0) 1 fun q => tie q a an k
def sel (t h o : V) (k : V → PG V) : PG V := sum2 h o 0 fun a => .op (.dot [(t, a)] o) fun y => k (h0 y)
def push (t : V) (o x : V × V) (k : V × V → PG V) : PG V := hit u o x fun h => sel t h.1 o.1 fun a => sel t h.2 o.2 fun b => k (a, b)
def word (two : Bool) (d s : V × V) (k : V × V → PG V) : PG V := if two then hit u d s k else k d
def slots (two : Bool) (an sp : V × V) (b : List V) : Nat → Nat → V → List V → V × V → (V × V → PG V) → PG V
  | 0, _, _, _, o, k => k o
  | n + 1, i, z, s, o, k => fresh (i % 8 = 0) z fun z => bitv u.bv b i fun t => in2 fun d => in2 fun a => near u an sp a z (16 * (i % 8)) <| hit u d a fun y => tie t y (p2 s) <|
      word u two d (p2 (s.drop 2)) fun w => push u t o w fun o => slots two an sp b n (i + 1) z (s.drop (if two then 4 else 2)) o k
def fin (o an : V × V) (r : List V) : PG V := hit u o an fun y => out2 1 [y.1, y.2] (.ret r)
def txtB (two : Bool) (c : Kid) (fd : Q × Q) : PG V := inps c.ns [] fun S => child c (c2 fd) [] S fun _ => opn u fun an sp =>
  inps (c.ns / (if two then 4 else 2) / 128) [] fun b => slots u two an sp b (c.ns / (if two then 4 else 2)) 0 (cst 0) S (c2 (0, 0)) fun o => fin u o an S
def sum3 (a b c : V) (k : V → PG V) : PG V := .op (.form [(1, 0, a), (1, 0, b), (1, 0, c)] 0) fun x => .op (.dot [] (h0 x)) fun y => k (h0 y)
def steps : Nat → Nat → V → V → V × V → V × V → V × V → (V × V → PG V) → PG V
  | 0, _, _, _, _, _, o, k => k o
  | n + 1, i, z, f, c, d, o, k => fresh (i % 32 = 0) z fun z => bitv u.bv [z] (4 * (i % 32)) fun a => bitv u.bv [z] (4 * (i % 32) + 1) fun b => bitv u.bv [z] (4 * (i % 32) + 2) fun t => sum2 a b 0 fun e =>
      in2 fun p => in2 fun x => hit u p x fun h => tie a h c <| tie b h d <| nul e f (cst 0) 1 <| nul t e (cst 0) 1 <|
      sum3 c.1 d.1 h.1 fun d1 => sum3 c.2 d.2 h.2 fun d2 => push u t o x fun o => steps n (i + 1) z e p (d1, d2) o k
def kid (c : Kid) (fd : Q × Q) (an sp : V × V) (k : V × V → V × V → PG V) : PG V := in2 fun x => in2 fun a => .op .inp fun z => near u an sp a (h0 z) 0 <|
  hit u x a fun y => child c (c2 fd) [] [y.1, y.2] fun _ => k x y
def txtM (n : Nat) (c : Kid) (fd : Q × Q) : PG V := opn u fun an sp => kid u c fd an sp fun x y => kid u c fd an sp fun x' y' =>
  steps u n 0 (cst 0) (cst 1) x x' (c2 (0, 0)) fun o => fin u o an [y.1, y.2, y'.1, y'.2]
def okA (VT : Array (Array Q)) : Bool := bitOk VT u.bv && u.vh ≠ 0 && (List.range 128).all fun i => (VT.getD u.vh #[]).getD i 0 = if i < 64 then 0 else Q.of (2 ^ (i - 64))
end ChainGlue
/-- two = union form; sf = the forms of the batch's statement -/
def checkB {σ} (P : Prog) (A : Adv σ) (s : σ) (c : Kid) (fd : Q × Q) (u : UK) (two : Bool) (sf : List Fm) : Bool :=
  P.wf && ChainGlue.okA u P.view && (sym P.tb A (ChainGlue.txtB u two c fd) s).map (·.1) = some sf
/-- z steps; sf = four forms, the statements of the two children -/
def checkM {σ} (P : Prog) (A : Adv σ) (s : σ) (c : Kid) (fd : Q × Q) (u : UK) (z : Nat) (sf : List Fm) : Bool :=
  P.wf && ChainGlue.okA u P.view && c.ns = 2 && (sym P.tb A (ChainGlue.txtM u z c fd) s).map (·.1) = some sf
end TowerProofs.SlotProgramsModel
