import BlakeMatrices.FieldsComputable
/-! The relation that the batch proof proves, as the seal verifier reads it. Definitions only.
One client = bit tables cal (one call: 128 lanes of 8 x 4 bits) and hnt (hint words).
Bit z = 32 n + 4 k + col of lane x of the pair p is cal (2 p + n) x k col; bit z of lane h % 32 of hint row h / 32 is hnt h z. -/
namespace TowerProofs.Rows
open TowerField
/-! ### the gate tables of one call, over any additive type (bits, or folds of bits) -/
abbrev Pl (M : Type) := Fin 8 → Fin 4 → M
section NormsMore
variable {M : Type} [Add M] [Zero M]
def pa (x y : Pl M) : Pl M := fun k c => x k c + y k c
def p0 : Pl M := fun _ _ => 0
def rot (x : Pl M) (i : Fin 8) (j : Fin 4) : Pl M := fun k c => x (k + i) (c + j)
def perm : List Nat := [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8]
def sched : Nat → Nat → Nat
  | 0, i => i
  | r + 1, i => sched r (perm.getD i 0)
/-- index of the message word added in half-round h, column c; y = second half of G -/
def mi (h : Nat) (c : Fin 4) (y : Nat) : Nat := sched (h / 2) (8 * (h % 2) + 2 * c + y)
/-- first lane of plane l: cv 2 lanes, message 4, final state 4 -/
def io (l : Nat) : Nat := if l = 0 then 32 else if l = 1 then 0 else if l = 2 then 10 else 42
def xl (x : Nat) : Nat := if x < 24 then x / 12 * 32 + 20 + x % 12 else x + 40
def sb (h : Nat) : Fin 4 := if h % 2 = 1 then 3 else 1
variable (w : Nat → Pl M)
def b0 (h : Nat) : Pl M := fun k c => if h = 13 then w 39 k c else if 9 < h then w (xl (74 + h)) k c else w (xl (8 * h + k)) 0 c
/-- the committed wires, those of plane 0; index 8 h + j -/
def wire0 (g : Nat) : Pl M := if g % 8 = 6 then b0 w (g / 8) else fun k c => if k = 0 then 0 else w (xl (6 * (g / 8) + g % 8)) k c
def msg (l h y : Nat) : Pl M := fun k c => w (io l + 2 + mi h c y / 4) k (Fin.ofNat 4 (mi h c y))
structure St (M : Type) where (a b c d : Pl M)
/-- one half-round in a plane: the operand pairs of the six adders, b1 + c2, the next state. u j = wires. -/
structure Half (M : Type) where
  p : Nat → Pl M
  r : Nat → Pl M
  x : Pl M
  next : St M
def half (h : Nat) (s : St M) (u : Nat → Pl M) (m₀ m₁ : Pl M) : Half M :=
  let a0 := pa (pa s.a s.b) (u 0)
  let a1 := pa (pa a0 m₀) (u 1)
  let d1 := rot (pa s.d a1) 4 0
  let c1 := pa (pa s.c d1) (u 2)
  let b1 := rot (pa s.b c1) 3 0
  let a2 := pa (pa a1 b1) (u 3)
  let a3 := pa (pa a2 m₁) (u 4)
  let d2 := rot (pa d1 a3) 2 0
  let c2 := pa (pa c1 d2) (u 5)
  ⟨fun j => [s.a, a0, s.c, a1, a2, c1].getD j p0, fun j => [s.b, m₀, d1, b1, m₁, d2].getD j p0, pa b1 c2,
   ⟨a3, u 6, rot c2 0 2, rot d2 0 (0 - sb h)⟩⟩
variable (l : Nat) (cc cd : Pl M) (u : Nat → Pl M)
/-- cc, cd = plane l of the constant rows (IV; counter, length, flags); u = wires of plane l -/
def st : Nat → St M
  | 0 => ⟨w (io l), w (io l + 1), cc, cd⟩
  | h + 1 => (half h (st h) (fun j => u (8 * h + j)) (msg w l h 0) (msg w l h 1)).next
/-- the same with tables, for compiled tests -/
def look (a : Array M) : Pl M := fun k c => a.getD (4 * k + c) 0
def tabA (x : Pl M) : Array M := Array.ofFn (n := 32) fun i => x (Fin.ofNat 8 (i / 4)) (Fin.ofNat 4 i)
def stF : Nat → St M
  | 0 => ⟨w (io l), w (io l + 1), cc, cd⟩
  | h + 1 => let s := (half h (stF h) (fun j => u (8 * h + j)) (msg w l h 0) (msg w l h 1)).next; ⟨look (tabA s.a), s.b, look (tabA s.c), look (tabA s.d)⟩
omit [Add M] in
theorem look_tab (x : Pl M) : look (tabA x) = x := by
  funext k c; have : 4 * k.val + c.val < 32 := by omega
  simp only [look, tabA, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, this, dite_true, Option.getD_some]; congr 1 <;> ext <;> simp <;> omega
@[csimp] theorem st_fast : @st = @stF := by
  funext M _ _ w l cc cd u h; induction h with
  | zero => rfl
  | succ h ih => simp only [st, stF, look_tab, ih]
def hf (h : Nat) : Half M := half h (st w l cc cd u h) (fun j => u (8 * h + j)) (msg w l h 0) (msg w l h 1)
def gA (g : Nat) : Pl M := fun k c => if g < 112 ∧ g % 8 < 6 ∧ ¬ (l = 3 ∧ k = 7) then (hf w l cc cd u (g / 8)).p (g % 8) k c + u g k c else 0
def gB (g : Nat) : Pl M := fun k c => if g < 112 ∧ g % 8 < 6 then (hf w l cc cd u (g / 8)).r (g % 8) k c + u g k c else 0
def gC (g : Nat) : Pl M := fun k c =>
  if g < 112 then
    if g % 8 < 6 then (if l = 3 then (if k = 7 then 0 else u g k c + w (xl (6 * (g / 8) + g % 8)) (k + 1) c) else u g k c)
    else if g % 8 = 6 then (if l = 3 then rot (hf w l cc cd u (g / 8)).x 1 (sb (g / 8)) k c + b0 w (g / 8) k c else rot (hf w l cc cd u (g / 8)).x 2 (sb (g / 8)) k c)
    else 0
  else if g < 116 then [(st w l cc cd u 14).a, (st w l cc cd u 14).b, (st w l cc cd u 14).c, (st w l cc cd u 14).d].getD (g - 112) p0 k c + w (io l + 6 + (g - 112)) k c
  else 0
variable [Mul M] (c d : Nat → Pl M)
/-- T l g = A B + C in layer l; layer l + 1 reads T l as its wires -/
def gT : Nat → Nat → Pl M
  | 0 => fun g k j => gA w 0 (c 0) (d 0) (wire0 w) g k j * gB w 0 (c 0) (d 0) (wire0 w) g k j + gC w 0 (c 0) (d 0) (wire0 w) g k j
  | l + 1 => fun g k j => gA w (l + 1) (c (l + 1)) (d (l + 1)) (gT l) g k j * gB w (l + 1) (c (l + 1)) (d (l + 1)) (gT l) g k j + gC w (l + 1) (c (l + 1)) (d (l + 1)) (gT l) g k j
def NPlane : Prop := (∀ g < 128, ∀ k j, gT w c d 3 g k j = 0) ∧ ∀ l < 3, ∀ i < 4, ∀ k j, gT w c d l (112 + i) k j = 0
end NormsMore
/-- bits: + is xor, * is and (these unfold to Mathlib's Boolean ring on Bool) -/
@[reducible] def addB : Add Bool := ⟨xor⟩
@[reducible] def mulB : Mul Bool := ⟨and⟩
@[reducible] def zeroB : Zero Bool := ⟨false⟩

/-! ### words -/
def mk (n : Nat) (f : Nat → Bool) : BitVec n := (BitVec.ofBoolListLE ((List.range n).map f)).cast (by simp)
/-- bit i < 64 of the 64-bit word made of 32-bit words 2 j, 2 j + 1 counted from lane offset 0 (cv 0..3, message 4..11, final state 12..19) -/
def wbit (w : Nat → Pl Bool) (j i : Nat) : Bool := w (io (i % 4) + j / 2) (Fin.ofNat 8 (i / 4)) (Fin.ofNat 4 (2 * j + i / 32))
def word (w : Nat → Pl Bool) (j : Nat) : K := mk 64 (wbit w j)
/-- plane l of a row of four 32-bit words held in two 64-bit words -/
def plane (x y : K) (l : Nat) : Pl Bool := fun k c => (if c.val < 2 then x else y).getLsbD (32 * (c.val % 2) + 4 * k.val + l)
structure D where (a b c d : K) deriving DecidableEq, Inhabited
def D.l (x : D) : List K := [x.a, x.b, x.c, x.d]
def D.of (f : Nat → K) (o : Nat) : D := ⟨f o, f (o + 1), f (o + 2), f (o + 3)⟩
/-- a call of the primitive, at cipher level: chaining value, constant rows, block; answer = the state after seven rounds -/
structure In where (cv ct m0 m1 : D) deriving DecidableEq
structure Out where (lo hi : D) deriving DecidableEq
def gate (w : Nat → Pl Bool) (ct : D) : In × Out := (⟨.of (word w) 0, ct, .of (word w) 4, .of (word w) 8⟩, ⟨.of (word w) 12, .of (word w) 16⟩)
def NPlaneb (w : Nat → Pl Bool) (ct : D) : Prop := @NPlane Bool addB zeroB w mulB (plane ct.a ct.b) (plane ct.c ct.d)

/-! ### programs in the serialized format -/
structure V3 where (x y z : Nat) deriving DecidableEq, Inhabited
def V3.l (v : V3) : List Nat := [v.x, v.y, v.z]
inductive Op
  /-- witness generation only; vs are committed; no check reads bit -/
  | com (bit : Bool) (vs : List Nat)
  | lin (x : Nat) (c : K) (ts : List (Nat × K))
  /-- kind 0 view, 1 committed output, 2 check; n = 1 or 3 coordinates; a term is (sq, a, b): a a if sq, else a b -/
  | gate (kind n row id : Nat) (o c : V3) (ts : List (Bool × V3 × V3))
  | call (c no o row mask : Nat) (ins : List Nat)
/-- ty 0 call input, 1, 2 halves of the output block, 3 hint, 4 public word; bit = 0 the word, j + 1 its bit j -/
structure Loc where (ty bit a b : Nat) deriving DecidableEq, Inhabited
structure Prog where
  nv : Nat
  ops : List Op
  loc : List (Nat × Loc)
  /-- exported elements (read by the accumulator) -/
  xi : List V3
  ct : List D
structure Client where
  cal : Nat → Nat → Pl Bool
  hnt : Nat → Nat → Bool
def Client.dead : Client := ⟨fun _ _ _ _ => false, fun _ _ => false⟩
def bitK (b : Bool) : K := if b then 1#64 else 0#64
/-- input i of call c: 0..3 cv, 8..15 block -/
def slot (W : Client) (c i : Nat) : K := word (W.cal c) (if i < 4 then i else i - 4)
def rdw (W : Client) (pub : Nat → K) (ty a b : Nat) : K :=
  if ty = 0 then slot W a b else if ty = 1 then word (W.cal a) (12 + b) ^^^ word (W.cal a) (16 + b)
  else if ty = 2 then word (W.cal a) (16 + b) ^^^ word (W.cal a) b else if ty = 3 then mk 64 (W.hnt a) else pub a
def rd (f : Nat → Nat → Nat → K) (q : Loc) : K := if q.bit = 0 then f q.ty q.a q.b else bitK ((f q.ty q.a q.b).getLsbD (q.bit - 1))
section
variable (one : K) (v : Nat → K)
def el (a : V3) : T := ⟨v a.x, v a.y, v a.z⟩
def linv (c : K) : List (Nat × K) → K
  | [] => kmul c one
  | t :: ts => kmul t.2 (v t.1) ^^^ linv c ts
def terms (c : V3) : List (Bool × V3 × V3) → T
  | [] => el v c
  | t :: ts => fadd (fmul (el v t.2.1) (el v (if t.1 then t.2.1 else t.2.2))) (terms c ts)
def BatchRelation.l (t : T) : List K := [t.c0, t.c1, t.c2]
/-- the views an operation defines -/
def defs : Op → List (Nat × K)
  | .lin x c ts => [(x, linv one v c ts)]
  | .gate 0 n _ _ o c ts => (o.l.zip (BatchRelation.l (terms v c ts))).take n
  | _ => []
def links (s : Nat → K) (mask : Nat) : List Nat → Nat → Nat → List (Nat × K)
  | [], _, _ => []
  | x :: l, i, r => if mask.testBit i then (if i / 4 = 1 then links s mask l (i + 1) (r + 1) else (r, v x ^^^ s i) :: links s mask l (i + 1) (r + 1)) else links s mask l (i + 1) r
/-- the rows of an operation: (row number, value that must vanish) -/
def rows (s : Nat → Nat → K) : Op → List (Nat × K)
  | .gate 0 .. => []
  | .gate k n r _ o c ts => ([r, r + 1, r + 2].zip (BatchRelation.l (if k = 1 then fadd (el v o) (terms v c ts) else terms v c ts))).take n
  | .call c _ _ r mask ins => links v (s c) mask ins 0 r
  | _ => []
end
def setAll (a : Array K) (l : List (Nat × K)) : Array K := l.foldl (fun a e => a.setIfInBounds e.1 e.2) a
/-- all variables: committed ones from their places, views in program order; variable 0 is zero -/
def Prog.env (P : Prog) (one : K) (f : Nat → Nat → Nat → K) : Array K :=
  P.ops.foldl (fun a op => setAll a (defs one (fun x => a.getD x 0) op)) (setAll (Array.replicate P.nv 0) (P.loc.map fun e => (e.1, rd f e.2)))
def Prog.val (P : Prog) (one : K) (f : Nat → Nat → Nat → K) (x : Nat) : K := (P.env one f).getD x 0
def Glue1 (P : Prog) (one : K) (f : Nat → Nat → Nat → K) : Prop := ∀ op ∈ P.ops, ∀ r ∈ rows (P.val one f) (f 0) op, r.2 = 0
def Prog.exports (P : Prog) (one : K) (f : Nat → Nat → Nat → K) : List T := P.xi.map (el (P.val one f))
/-- One slot of a lane. The gate rows hold on every call of the tiles, live or dead; the program rows hold on a live slot
(on a dead one, read as Client.dead with one = 0 and pub = 0, every row is 0). The matrix claims on the exports belong to the accumulator. -/
def Rows (P : Prog) (lv : Bool) (pub : Nat → K) (W : Client) : Prop :=
  (∀ c < (P.ct.length + 127) / 128 * 128, NPlaneb (W.cal c) (P.ct.getD c ⟨0, 0, 0, 0⟩)) ∧ (lv → Glue1 P 1 (rdw W pub))
/-- the variables an operation reads; ssa below is what the seal verifier's weights assume of a program, and the characterising equations of Prog.val follow from it. -/
def Op.reads : Op → List Nat
  | .lin _ _ ts => ts.map (·.1)
  | .gate _ _ _ _ _ c ts => c.l ++ ts.flatMap fun t => t.2.1.l ++ t.2.2.l
  | _ => []
def Op.views (op : Op) : List Nat := (defs 0 (fun _ => 0) op).map (·.1)
/-- views are defined once, in rising order, after what they read, inside the range, and have no place -/
def ssa (nv : Nat) (com : Nat → Bool) : List Op → Nat → Bool
  | [], _ => true
  | op :: l, m => op.views.all (fun x => x < nv && !com x && m < x && op.reads.all (· < x)) && op.views.Pairwise (· ≠ ·) && ssa nv com l (op.views.foldr max m)
end TowerProofs.Rows
