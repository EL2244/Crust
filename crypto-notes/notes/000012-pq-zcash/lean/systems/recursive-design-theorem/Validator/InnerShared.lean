import Validator.OuterCodes
import LedgerRules.FormValues
/-! Inner proofs, what both share: term graphs, the check of a text on words, codes. -/
namespace ReadStatement.InnerProofs
open CompiledCircuits TowerField LedgerRules.BackendDecider List
/-- a fold over terms; memo runs it once on each shared node -/
structure Alg (β : Type) where (n : β) (c : β → β → β) (a : Opc → β → β) (o : Nat → β → β)
variable {β : Type} (A : Alg β)
def cata : Tm → β | .nil => A.n | .cons h t => A.c (cata h) (cata t) | .app o t => A.a o (cata t) | .out j t => A.o j (cata t)
abbrev Ca := Std.HashMap USize ((t : Tm) × {v // v = cata A t})
abbrev Go (t : Tm) := Squash ({v // v = cata A t} × Ca A)
@[inline] def look (t : Tm) (m : Ca A) (k : Ca A → Go A t) : Go A t := withPtrAddr t (fun u => let g := fun m => (k m).lift fun (r, m) => .mk (r, m.insert u ⟨t, r⟩)
  match m[u]? with
  | some e => match withPtrEqDecEq e.1 t fun _ => deq e.1 t with | isTrue h => .mk (h ▸ e.2, m) | isFalse _ => g m
  | none => g m) fun _ _ => Subsingleton.elim _ _
def memo (t : Tm) (m : Ca A) : Go A t := look A t m fun m => match t with
  | .nil => .mk (⟨A.n, rfl⟩, m)
  | .cons h t => (memo h m).lift fun (x, m) => (memo t m).lift fun (y, m) => .mk (⟨A.c x y, by rw [x.2, y.2]; rfl⟩, m)
  | .app o t => (memo t m).lift fun (x, m) => .mk (⟨A.a o x, by rw [x.2]; rfl⟩, m)
  | .out j t => (memo t m).lift fun (x, m) => .mk (⟨A.o j x, by rw [x.2]; rfl⟩, m)
instance (t) : Subsingleton {v // v = cata A t} := ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
def run (t : Tm) : β := ((memo A t {}).lift (·.1) : {v // v = cata A t}).1
def evA (σ : Nat → K) : Alg (List K) := ⟨[], fun h t => h.getD 0 0 :: t, sem ⟨σ, RecursiveGate.RootCheck.noC, fun _ _ => []⟩, fun j t => [t.getD j 0]⟩
/-- no call, and variables in P only -/
def inA (P : Nat → Bool) : Alg Bool := ⟨true, (· && ·), fun o b => b && match o with
  | .var i | .bit i | .bit1 i => P i | .call .. | .node _ | .tri _ | .ext _ | .dig _ => false | _ => true, fun _ b => b⟩
/-- An item holds, after its head, words 166..255 of the blocks below 4096 and of 512 blocks from 2^20 on. -/
def dom (c : Nat) : Bool := 166 ≤ c % 256 && (c / 256 < 4096 || c / 256 / 512 = 2048)
def col (i : Nat) : Nat := 256 * (if i / 90 < 4096 then i / 90 else i / 90 + 1044480) + 166 + i % 90
def sig (y : Nat → U) (c : Nat) : K := if dom c then (y (16 + (90 * (c / 256 % 1044480) + (c % 256 - 166)))).toBitVec else 0
def item (form : Nat) (w : Nat → K) : Item := Item.head form 0 0 0 0 0 0 ++ (range 414720).map fun i => ⟨w (col i)⟩
def cal (z : Nat → K) : Call := ofCu (z 166, z 167 &&& 0xff000000ff, Leaf.d4 z 176, Leaf.d4 z 168, Leaf.d4 z 172)
/-- a block that is on shows f's answer; selects and adder hold -/
def bk (f : Cf) (z : Nat → K) : Bool := let c := Block.cin z
  (!(z 167).getLsbD 56 || let y := f (cal z); ofD (Leaf.d4 z 184) = y.1 && (!(z 167).getLsbD 63 || ofD (Leaf.d4 z 180) = y.2)) &&
  (range 12).all (fun u => !(z 167).getLsbD (57 + u / 2) || z (180 + u % 4) = z (Block.inW u)) && z 188 ^^^ z 189 ^^^ z 190 = z 188 + z 189 + (BitVec.ofBool c).setWidth 64 &&
  (z 191).getLsbD 0 = decide ((z 188).toNat + (z 189).toNat + c.toNat ≥ 2 ^ 64) && z 191 >>> 2 = 0 && z 192 = z 188 &&& z 189
/-- a text: its closed tests, first kind, rows, blocks read, terms, blocks that close a tree, columns of coins and last message -/
structure Tx where (ok : Bool) (kind : Nat) (rq : List Rq) (bl : List Nat) (zs : Tm) (ds cx : List Nat)
def Tx.calls (X : Tx) (σ : Nat → K) : List Call := (X.bl.filter fun b => (σ (256 * b + 167)).getLsbD 56).map fun b => cal (RowChecker.blk σ b)
/-- the text reads the item's words only -/
def Tx.fit (X : Tx) : Bool := let d := fun x : Kv => x.all (dom ·.1)
  X.ok && X.rq.all (fun q => d q.2 && q.1.all fun p => d p.1 && d p.2) && X.bl.all (fun b => dom (256 * b + 166)) && run (inA dom) X.zs
def Tx.chk (X : Tx) (f : Cf) (σ : Nat → K) : Bool := X.fit && σ 168 = 1 && X.rq.all (fun q => dot σ q.1 = ev σ q.2) && X.bl.all (fun b => bk f (RowChecker.blk σ b)) &&
  (run (evA σ) X.zs).all (· = 0) && (range 8).all fun j => σ (204 + 6 * j) = 0 ∨ σ (204 + 6 * j) = 1
def Tx.acc (X : Tx) (f : Cf) (y : Item) : Option Shown := let a := y.toArray; let σ := sig (a.getD · 0)
  if X.chk f σ then some ⟨kd (X.kind + (σ 247).toNat), X.ds.map fun b => ofD (Leaf.d4 σ (256 * b + 184)), X.cx.map (⟨σ ·⟩) ++ said f (X.calls σ)⟩ else none
/-! Codes. A table holds W rows of k limbs; at level 0 a limb is the bits of two symbols. -/
def tw (w : U) : U := (range 32).foldr (fun z s => (if w.toNat.testBit z then ⟨TowerProofs.HiddenFolds.btK z⟩ else 0) ^^^ s) 0
def c32 : U := ⟨TowerProofs.HiddenFolds.cbK 32⟩
def co (l : Nat) (w : U) : U := if l = 0 then tw w ^^^ km c32 (tw (w >>> 32)) else w
def fold : List F → (Nat → F) → Nat → F
  | [], f, i => f i
  | r :: l, f, i => fold l (fun j => f j + r * f (j + 2 ^ l.length)) i
def f3 (w : Nat → U) (i : Nat) : F := ⟨w (3 * i), w (3 * i + 1), w (3 * i + 2)⟩
/-- a level: coefficient bits, dimension, words, places, agreement, steps that hold tops and the first of them; by place its step and the tags down to the column -/
structure Lv where (m k w n a cm : Nat) (st : Nat → K) (top : Nat → Nat) (rt : Nat → List (K × Bool)) (sl : K → K → Nat)
def pt3 (s : Nat) : Fin 3 := if s = 0 then 0 else if s = 1 then 1 else 2
variable (L : Lv) (l : Nat)
/-- the way down from a call with tag u through the tags r -/
def Lv.way (u : K) : List (K × Bool) → List (Fin 3) | [] => [] | c :: r => pt3 (L.sl u c.1) :: way c.1 r
/-- word j of a column, behind the head -/
def wix (j : Nat) : Nat := if j < 4 then 16 + j else 14 + at8 (j - 4)
def Lv.rs : Code := ReadStatement.rs L.n L.k L.a L.w (fun q => pre (if q < L.n then replicate (L.cm - 1 - L.top q) 0 ++ L.way (L.st (L.top q)) (L.rt q) else [])) (L.k * · + ·) fun j s => s (wix j)
def Lv.code : Code := { L.rs with enc := fun q j v => L.rs.enc q j fun i => co l (v i) }
/-- element i of a table of a later level -/
def Lv.el (v : Nat → U) (i : Nat) : F := if i % 2 ^ L.m < L.k ∧ 3 * (i / 2 ^ L.m) < L.w then f3 (fun a => v (L.k * a + i % 2 ^ L.m)) (i / 2 ^ L.m) else 0
def Lv.dec (c : Nat → U) (r : Nat) : F := let c := fun j => if j < L.w then c j else 0
  if l = 0 then let u := kf (c (r / 2)); let t := u + frob 32 u; if r % 2 = 0 then u + kf c32 * t else t else f3 c r
/-- the calls carry their tags, and the column folded by the coins e is g's value -/
def Lv.pass (e : List F) (g : Nat → F) (q : Nat) (s : Nat → U) : Bool := let x := evU q L.k
  (L.rt q).reverse.zipIdx.all (fun t => s (14 * t.2 + 14) = ⟨t.1.1⟩ ∧ s (14 * t.2 + 15) = 0x1b00000040) &&
  F.mk (x (g · |>.a)) (x (g · |>.b)) (x (g · |>.c)) = fold e (L.dec l fun j => s (wix j)) 0
/-- ctx: 7, 4, 4 coins, the last message -/
def pass (V : Nat → Lv) (z : Shown) (l : Nat) (w : Table) (q : Nat) (s : List U) : Bool := let c := z.ctx.toArray; let w := w.toArray; let s := s.toArray; let e := f3 (c.getD · 0)
  (V l).pass l ((range' (if l = 0 then 0 else 3 + 4 * l) (if l = 0 then 7 else 4)).map e) (if l = 2 then fun i => e (15 + i) else (V (l + 1)).el (w.getD · 0)) q (s.getD · 0)
def code (V : Nat → Lv) (l : Nat) : Code := if l < 3 then (V l).code l else ReadStatement.nil
/-- bits of symbol i of a table of level 0; limb a of row n of the relation -/
def Lv.sy (v : Nat → U) (i : Nat) : U := if i % 2 ^ L.m < L.k ∧ i / 2 ^ L.m < 128 then let x := v (L.k * (i / 2 ^ L.m / 2) + i % 2 ^ L.m); if i / 2 ^ L.m % 2 = 0 then x &&& 0xffffffff else x >>> 32 else 0
def Lv.T (κ : List Nat) (v : Nat → U) (n a : Nat) : U := L.sy v (TowerProofs.OracleLayers.gath κ (2 * a + 2 ^ 10 * n)) ^^^ L.sy v (TowerProofs.OracleLayers.gath κ (2 * a + 1 + 2 ^ 10 * n)) <<< 32
def msk (s : U) : U := if s.toNat.testBit 0 then -1 else 0
end ReadStatement.InnerProofs
