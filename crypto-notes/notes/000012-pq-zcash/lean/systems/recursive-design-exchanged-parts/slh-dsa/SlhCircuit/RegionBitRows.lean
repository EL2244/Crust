import BlakeMatrices.FieldsComputable
import SlhCircuit.Sha256SlhSpec
/-! Bit rows of the region and the texts they are compared with. Words are named by column. -/
namespace SlhRows
open TowerField
abbrev Lf := List (Nat × K × Nat)
def evL (ρ : Nat → K) : Lf → K
  | [] => 0#64
  | e :: l => (ρ e.1 &&& e.2.1).rotateLeft e.2.2 ^^^ evL ρ l
/-- a & b = c; o is advice (the word that the row sets) -/
structure Row where (a b c : Lf) (o : Nat)
def Row.Holds (ρ : Nat → K) (r : Row) : Prop := evL ρ r.a &&& evL ρ r.b = evL ρ r.c
inductive X | h (w o : Nat) | k (c : W) | x (a b : X) | rr (a : X) (n : Nat) | sr (a : X) (n : Nat) | sl (a : X) (n : Nat) | m (a : X) (c : W)
deriving DecidableEq
inductive Y | w (w : Nat) | k (c : K) | x (a b : Y) | sr (a : Y) (n : Nat) | bc (w i : Nat) (m : K) | cat (a b : X)
def hf (a : K) (o : Nat) : W := (a >>> o).setWidth 32
def X.ev (ρ : Nat → K) : X → W
  | h w o => hf (ρ w) o | k c => c | x a b => a.ev ρ ^^^ b.ev ρ | rr a n => (a.ev ρ).rotateRight n | sr a n => a.ev ρ >>> n | sl a n => a.ev ρ <<< n | m a c => a.ev ρ &&& c
def Y.ev (ρ : Nat → K) : Y → K
  | w v => ρ v | k c => c | x a b => a.ev ρ ^^^ b.ev ρ | sr a n => a.ev ρ >>> n | bc v i m => if (ρ v).getLsbD i then m else 0#64 | cat a b => a.ev ρ ++ b.ev ρ
section
variable (u : Nat)
/-- sources of one bit; u is the column of ones -/
def cd (w j : Nat) : List Nat := if j < 64 then [if w = u then 64 * u else 64 * w + j] else []
def X.bt : X → Nat → List Nat
  | h w o, i => cd u w (o + i) | k c, i => if c.getLsbD i then [64 * u] else [] | x a b, i => a.bt i ++ b.bt i | rr a n, i => a.bt ((i + n) % 32)
  | sr a n, i => if n + i < 32 then a.bt (n + i) else [] | sl a n, i => if i < n then [] else a.bt (i - n) | m a c, i => if c.getLsbD i then a.bt i else []
def Y.bt : Y → Nat → List Nat
  | w v, i => cd u v i | k c, i => if c.getLsbD i then [64 * u] else [] | x a b, i => a.bt i ++ b.bt i | sr a n, i => if n + i < 64 then a.bt (n + i) else []
  | bc v j m, i => if m.getLsbD i then cd u v j else [] | cat a b, i => if i < 32 then b.bt u i else a.bt u (i - 32)
def btL : Lf → Nat → List Nat
  | [], _ => []
  | e :: l, i => (if e.2.1.getLsbD ((i + 64 - e.2.2 % 64) % 64) then cd u e.1 ((i + 64 - e.2.2 % 64) % 64) else []) ++ btL l i
def ins (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b :: l => if a < b then a :: b :: l else if a = b then l else b :: ins a l
def nil (l : List Nat) : Bool := (l.foldr ins []).isEmpty
def eqX (f : Lf) (l : Nat) (a : X) : Bool := (List.range 32).all fun i => nil (btL u f (l + i) ++ a.bt u i)
def eqY (f : Lf) (a : Y) : Bool := (List.range 64).all fun i => nil (btL u f i ++ a.bt u i)
abbrev M := StateT (List Row) Option
def nextR (p : Row → Bool) : M Nat := fun rs => match rs with | r :: t => if p r then some (r.o, t) else none | [] => none
def need {σ} (b : Bool) : StateT σ Option Unit := fun s => if b then some ((), s) else none
def isSum (l : Nat) (o a b : X) (r : Row) : Bool := let t := (o.x b).x a
  eqX u r.a l ((o.x b).m 0x7fffffff) && eqX u r.b l (o.x a) && eqX u r.c l ((t.m 0x7fffffff).x (t.rr 1))
def and64 (a b c : Y) : M Nat := nextR fun r => eqY u r.a a && eqY u r.b b && eqY u r.c ((Y.w r.o).x c)
def add2 (a b : Nat → X) : M Nat := nextR fun r => isSum u 0 (.h r.o 0) (a 0) (b 0) r && isSum u 32 (.h r.o 32) (a 32) (b 32) r
def skip : Nat → M Unit | 0 => pure () | n+1 => do let _ ← nextR fun _ => true; skip n
variable (l : Nat)
/-- l = 0 or 32: the half that is read -/
def add (a b : X) : M X := do let o ← nextR fun r => isSum u l (.h r.o l) a b r; pure (.h o l)
def and (a b c : X) : M X := do let o ← nextR fun r => eqX u r.a l a && eqX u r.b l b && eqX u r.c l ((X.h r.o l).x c); pure (.h o l)
def xS0 (a : X) := ((a.rr 2).x (a.rr 13)).x (a.rr 22)
def xS1 (a : X) := ((a.rr 6).x (a.rr 11)).x (a.rr 25)
def xs0 (a : X) := ((a.rr 7).x (a.rr 18)).x (a.sr 3)
def xs1 (a : X) := ((a.rr 17).x (a.rr 19)).x (a.sr 10)
def adds : List X → X → M X | [], c => pure c | y :: t, c => do let c ← add u l y c; adds t c
def t1 (s : St X) (t : List X) : M X := do let c ← and u l s.e (s.f.x s.g) s.g; let c ← add u l (xS1 s.e) c; adds u l t c
def t2 (s : St X) : M X := do let m ← and u l (s.a.x s.b) (s.a.x s.c) s.a; add u l (xS0 s.a) m
def round (s : St X) (t : List X) : M (St X) := do
  let x ← t1 u l s t; let y ← t2 u l s; let n ← add u l x y; let e ← add u l s.d x; pure ⟨n, s.a, s.b, s.c, e, s.e, s.f, s.g⟩
def nz (a b : X) : List X := if a = .k 0 then [] else [b]
def sched (w : List X) : M X := let g := fun i => w.getD i (.k 0)
  match nz (g 6) (g 6) ++ nz (g 15) (g 15) ++ nz (g 14) (xs0 (g 14)) ++ nz (g 1) (xs1 (g 1)) with | a :: t => adds u l t a | [] => pure (.k 0)
def loop : List Nat → St X × List X → M (St X × List X)
  | [], p => pure p
  | t :: ts, p => do let n ← sched u l p.2; let s ← round u l p.1 [p.1.h, .k (Kc t), n]; loop ts (s, n :: p.2.take 15)
def first (m : Nat → X) : List Nat → St X → M (St X)
  | [], s => pure s
  | t :: ts, s => do let s ← round u l s [s.h, .k (Kc t), m t]; first m ts s
def stX (p : Nat → Nat) : St X := ⟨.h (p 0) 32, .h (p 0) 0, .h (p 1) 32, .h (p 1) 0, .h (p 2) 32, .h (p 2) 0, .h (p 3) 32, .h (p 3) 0⟩
def msgX (v : Nat → Nat) (i : Nat) : X := if i % 2 = 0 then .h (v (i / 2)) 16 else ((X.h (v (i / 2)) 0).sl 16).x (.h (v (i / 2 + 1)) 48)
def outSum (o a b : X) : M Nat := nextR (isSum u l o a b)
/-- p 0..3 state, 4..12 block, 13..16 result -/
def gen (p : Nat → Nat) : M Unit := do
  let h := stX p; let m := msgX fun i => p (4 + i); let o := stX fun i => p (13 + i)
  let s ← first u l m (List.range 16) h; let q ← loop u l (List.range' 16 48) (s, ((List.range 16).map m).reverse); let s := q.1
  let _ ← outSum u l o.a h.a s.a; let _ ← outSum u l o.b h.b s.b; let _ ← outSum u l o.c h.c s.c; let _ ← outSum u l o.d h.d s.d
  let _ ← outSum u l o.e h.e s.e; let _ ← outSum u l o.f h.f s.f; let _ ← outSum u l o.g h.g s.g; let _ ← outSum u l o.h h.h s.h; pure ()
def barrel (m : Nat) : List Nat → Nat → M Nat
  | [], t => pure t
  | b :: bs, t => do let t ← and64 u (.bc m (10 + b) (-1)) ((Y.w t).x ((Y.w t).sr (3 * 2 ^ b))) (.w t); barrel m bs t
def adX (m t : Nat) : Nat → X
  | 0 => (((X.h m 10).m 31).sl 24).x (.h t 40) | 1 => .h t 8 | 2 => (X.h t 0).sl 24 | 3 => ((X.h m 15).m 7).sl 16 | _ => ((X.h m 4).m 63).sl 16
def ge (ma mb i : Nat) (y : K) (g : Y) : M Nat := and64 u ((Y.k y).x ((Y.bc ma i 0xffff).x (.bc mb i 0xffff0000))) ((Y.k y).x g) g
/-- p 0, 1 items, 2 bound, 3..19 shared words, 20 T -/
def pre (hp : Nat → Nat) (tree : Nat) (p : Nat → Nat) : M Unit := do
  let ta ← barrel u (p 0) [0, 1, 2, 3, 4] tree; let tb ← barrel u (p 1) [0, 1, 2, 3, 4] tree
  let w := if l = 0 then adX (p 0) ta else adX (p 1) tb
  let s ← first u l w [0, 1, 2, 3, 4] (stX hp); let x ← t1 u l s [s.h, .k (Kc 5)]; let y ← t2 u l s
  let c0 ← add u l x y; let c1 ← add u l x s.d; let c7 ← add u l (.k (Kc 6)) s.g; let c8 ← add u l (.k (Kc 7)) s.f; let c9 ← add u l (.k (Kc 8)) s.e
  let c10 ← add u l (xs0 (w 1)) (w 0); let y ← add u l (xs0 (w 2)) (w 1); let c11 ← add u l (xs1 (.k 816)) y; let c12 ← add u l (.k (Kc 17)) c11
  let c13 ← add u l (xs0 (w 3)) (w 2); let y ← add u l (xs0 (w 4)) (w 3); let c14 ← add u l (xs1 c11) y; let c15 ← add u l (.k (Kc 19)) c14
  let c16 ← and u l (.k 0) (.k 0) (w 4)
  let g ← ge u (p 0) (p 1) 1 0xcccccccc ((Y.k 0xffffffff).x ((Y.bc (p 0) 0 0x5555).x (.bc (p 1) 0 0x55550000)))
  let g ← ge u (p 0) (p 1) 2 0xf0f0f0f0 (.w g); let g ← ge u (p 0) (p 1) 3 0xff00ff00 (.w g)
  let _ ← nextR fun r => eqY u r.a (.w g) && eqY u r.b (.w (p 2)) && eqY u r.c (.k 0)
  need (g = p 20 && [c0, c1, s.a, s.b, s.c, s.e, s.f, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16] = (List.range 17).map fun i => .h (p (3 + i)) l)
def idle : List Nat → St X → M (St X)
  | [], s => pure s
  | t :: ts, s => do let s ← round u l s [s.h, .k (Kc t)]; idle ts s
/-- c shared words, ctl, x0 x1 in, y0 y1 out (this half's) -/
def step (hp : Nat → Nat) (hk : Nat) (cp : Nat → Nat) (ctl x0 x1 y0 y1 : Nat) : M Unit := do
  let c := fun i => X.h (cp i) l; let h := stX hp; let z := X.k 0
  let w5 := (((X.h ctl 0).m 15).sl 16).x (.h x0 48); let w6 := X.h x0 16; let w7 := ((X.h x0 0).sl 16).x (.h x1 48); let w8 := X.h x1 16; let w9 := ((X.h x1 0).sl 16).x (.k 0x8000)
  let a ← add u l w5 (c 0); let e ← add u l w5 (c 1)
  let s ← round u l ⟨a, c 2, c 3, c 4, e, c 5, c 6, z⟩ [c 7, w6]; let s ← round u l s [c 8, w7]; let s ← round u l s [c 9, w8]; let s ← round u l s [s.h, .k (Kc 9), w9]
  let s ← idle u l [10, 11, 12, 13, 14] s; let s ← round u l s [s.h, .k (Kc 15 + 816)]
  let w16 ← add u l w9 (c 10); let s ← round u l s [s.h, .k (Kc 16), w16]; let s ← round u l s [s.h, c 12]
  let w18 ← add u l (xs1 w16) (c 13); let s ← round u l s [s.h, .k (Kc 18), w18]; let s ← round u l s [s.h, c 15]
  let q ← loop u l (List.range' 20 43) (s, [c 14, w18, c 11, w16, .k 816, z, z, z, z, z, w9, w8, w7, w6, w5, c 16]); let s := q.1
  let n ← sched u l q.2; let x ← t1 u l s [s.h, .h hk l, n]; let y ← t2 u l s; let o0 ← add u l x y
  let o1 ← add u l h.b s.a; let o2 ← add u l h.c s.b; let o3 ← add u l h.d s.c
  skip (l / 16); let g := Y.bc ctl (24 + l / 2) (-1)
  let p0 ← and64 u g ((Y.cat o0 o1).x (.w x0)) (.w x0); let p1 ← and64 u g ((Y.cat o2 o3).x (.w x1)) (.w x1); skip (2 - l / 16)
  need (p0 = y0 && p1 = y1)
def fold2 (a : Nat → X) (k : W) (n : Nat) : M Nat := add2 u (fun l => (a l).m k) fun l => ((a l).sr n).m k
def keeps (p : Nat → Nat) (y : Nat) : List Nat → M Unit
  | [] => pure ()
  | i :: t => do let o ← and64 u (.k 0) (.k 0) (.cat (.k 0) ((if i < 32 then X.h (p (i / 16)) (60 - i % 16 * 4) else .h y (136 - 4 * i)).m 15)); need (o = p (2 + i)); keeps p y t
/-- p 0, 1 the node, 2..36 the digits -/
def dig (p : Nat → Nat) : M Unit := do
  let a ← fold2 u (fun l => (X.h (p 0) l).x (.k (-1))) 0x0f0f0f0f 4; let b ← fold2 u (fun l => (X.h (p 1) l).x (.k (-1))) 0x0f0f0f0f 4
  let y ← add2 u (.h a) (.h b); let y ← fold2 u (.h y) 0xff00ff 8; let y ← fold2 u (.h y) 0xffff 16
  let y ← nextR fun r => isSum u 0 (.h r.o 0) (.h y 0) (.h y 32) r; keeps u p y (List.range 35)
def both (f : Nat → M Unit) : M Unit := fun rs => match f 0 rs with | some _ => f 32 rs | none => none
def each {σ α} (f : α → StateT σ Option Unit) : List α → StateT σ Option Unit | [] => pure () | a :: t => do f a; each f t
end
/-- io words by number; runs (first word, length) -/
structure Lay where (ps : Nat → Nat) (runs : List (Nat × Nat))
def region (y : Lay) : M Unit := do
  let p := y.ps; let u := p 0; let hp := fun i => p (1 + i)
  let hk ← add2 u (fun _ => .k (Kc 63)) fun _ => .h (p 1) 32
  dig u fun i => p (6 + i)
  each (fun r => each (fun j => both fun l => let x := r.1 + 17 + 5 * j; step u l hp hk (fun i => p (r.1 + i)) (p (x + 4)) (p (x + l / 16)) (p (x + l / 16 + 1)) (p (x + 5 + l / 16)) (p (x + 6 + l / 16))) (List.range r.2)) y.runs
  each (fun g => both fun l => gen u l fun i => p (43 + 17 * (2 * g + l / 32) + i)) (List.range 11)
  each (fun g => both fun l => pre u l hp (p 5) fun i => p (417 + 21 * g + i)) (List.range 16)
end SlhRows
