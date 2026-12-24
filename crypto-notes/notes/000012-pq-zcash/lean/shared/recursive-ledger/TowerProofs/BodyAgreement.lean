import TowerProofs.ReferenceInstructions
import Std.Data.HashMap
/-! agree: a decompiled verifier body implements a reference instruction list. Atoms are views of registers. Definitions only. -/
namespace TowerProofs.ReferenceVerifier
open TowerProofs.SlotProgramsModel
inductive Fact | row (r : Row) | div (a b : Fm) | tab (t : Nat) (f : List (List Fm)) | zero (r : Row) | nz (b : Fm) | spl (b : Fm) deriving DecidableEq
def rk (r : Row) : Nat := r.ps.foldl (fun s p => (hash (s, key p.1, key p.2)).toNat / 4) (key r.c * 8)
def Fact.h : Fact → Nat
  | .row r => rk r | .zero r => rk r + 1 | .div a b => (hash (key a, key b)).toNat / 4 | .nz b => key b * 8 + 2 | .spl b => key b * 8 + 3 | .tab t f => f.flatten.foldl (fun s x => (s * 33 + key x) % 1000000000000037) t
structure KB where
  K : Array (Fact × Nat) := #[]
  H : Std.HashMap Nat Nat := {}
def KB.find (k : KB) (x : Fact) : Option Nat := match k.K[k.H.getD x.h 0]? with | some y => if y.1 = x then some y.2 else none | none => none
def KB.put (k : KB) (x : Fact) (r : Nat) : KB := match k with | ⟨K, H⟩ => let n := K.size; ⟨K.push (x, r), H.insert x.h n⟩
variable (VT : Array (Array Q)) (vid : Array Q → Nat × Q)
def im (v i : Nat) : Q := (VT.getD v #[]).getD i 0
/-- views 0..127 are the powers of Frobenius -/
def frOk : Bool := (List.range 128).all fun j => im VT 0 j = Q.of (2 ^ j) ∧ (List.range 128).all fun i => im VT ((j + 1) % 128) i = im VT j i * im VT j i
def vterm (M : Array Q) (e : Nat × Q) : Option (Nat × Q) := if e.1 = 0 then some (0, Q.apl (M.getD · 0) e.2 128) else
  let v := (e.1 - 1) % 4096; let N := if v = 0 ∧ e.2 = 1 then M else mat fun i => Q.apl (M.getD · 0) (e.2 * im VT v i) 128; let u := vid N
  if u.1 < 4096 ∧ (List.range 128).all fun i => N.getD i 0 = if u.2 = 1 then im VT u.1 i else u.2 * im VT u.1 i then some (e.1 - v + u.1, u.2) else none
def fterm (j : Nat) (e : Nat × Q) : Option (Nat × Q) := let v := (e.1 - 1) % 4096
  if e.1 = 0 then some (0, sq j e.2) else if v < 128 then some (e.1 - v + (v + j) % 128, sq j e.2) else (vterm VT vid (VT.getD j #[]) (e.1, 1)).map fun x => (x.1, sq j e.2 * x.2)
def each (f : Nat × Q → Option (Nat × Q)) : Fm → Option Fm
  | [] => some []
  | e :: l => do some ((← f e) :: (← each f l))
def app (v : Nat) (l : Fm) : Option Fm := if v < 128 then each (fterm VT vid v) l else if v < 4096 ∧ plain l then some (l.map fun e => (e.1 + v, 1 * e.2)) else each (vterm VT vid (VT.getD v #[])) l
def formS (c : Q) : List (Q × Nat × Fm) → Option Fm
  | [] => some [(0, c)]
  | t :: l => do some (scale t.1 (← app VT vid t.2.1 t.2.2) ++ (← formS c l))
def name (k : KB) (r : Nat) (x : Fact) : List Fm × KB := match k.find x with | some q => ([pl q], k) | none => ([pl r], k.put x r)
def trim : List Fm → List Fm
  | [] => []
  | x :: l => let t := trim l; if x = [] ∧ t = [] then [] else x :: t
variable (th : Nat)
/-- committed forms of at most th terms are inlined -/
def ar (k : KB) (r : Nat) : SlotProgramsModel.Ins Fm → List Fm × KB
  | .form ts c => ([((formS VT vid c ts).map nf).getD (pl r)], k)
  | .dot ps c => let x := nrm ps c; if x.ps = [] ∧ x.c.length ≤ th then ([x.c], k) else name k r (.row x)
  | .enf ps c => ([], k.put (.zero (nrm ps c)) 0)
  | .div a b => name (k.put (.nz b) 0) r (.div a b)
  | .tab t f => name k r (.tab t (f.map trim))
  | _ => ([pl r], k)
inductive SE | w (x : Fm) | skip (n : Nat) | com | coin (o : List Fm) | read (l j : Nat) (b ws : List Fm) deriving DecidableEq
def nost : List HI → Bool
  | [] => true
  | .stm :: _ => false
  | _ :: p => nost p
def regs (r n : Nat) : List Fm := (List.range' r n).map pl
def walk (ns n0 : Nat) : List HI → Array Fm → Nat → KB → List SE × KB
  | .ar i :: p, X, nr, k => let y := ar VT vid th k X.size (i.map (X.getD · [])); walk ns n0 p (X ++ y.1) nr y.2
  | .snd :: p, X, nr, k => let r := X.size; let y := walk ns n0 p (X ++ regs r 1) nr k; (.w (pl r) :: y.1, y.2)
  | .cns l :: p, X, nr, k => let y := walk ns n0 p X nr k; (.skip l.length :: y.1, y.2)
  | .com :: p, X, nr, k => let y := walk ns n0 p X (nr + 1) k; (.com :: y.1, y.2)
  | .stm :: p, X, nr, k => let r := X.size; if ¬ (nr = 1 ∧ nost p) then ([], k) else let y := walk ns n0 p (X ++ regs r ns) (nr + 1) k; (.com :: .read nr 0 [] (regs r ns) :: y.1, y.2)
  | .coin u :: p, X, nr, k => let r := X.size; if n0 < u.length then ([], k) else let y := walk ns n0 p (X ++ regs r (2 + 4 * u.length)) nr k; (.coin (regs r (2 + 4 * u.length)) :: y.1, y.2)
  | .opn l nw qs _ :: p, X, nr, k => let r := X.size; if l = 1 then ([], k) else let s := qs.zipIdx.map fun q => SE.read l q.1.j (q.1.st.map fun s => X.getD s.1 []) (regs (r + nw * q.2) nw)
      let y := walk ns n0 p (X ++ regs r (nw * qs.length)) nr k; (s ++ y.1, y.2)
  | _, _, _, k => ([], k)
/-- long sums are cut into rows -/
def split (k : KB) : Nat → Row → Option Row
  | 0, _ => none
  | f + 1, r => let n := r.ps.length; let l := (n - 1).log2
    if 3 < n ∧ (max 1 (n / 8) < 2 ^ (l + 1) - n ∨ 1024 < n) then (k.find (.row ⟨r.ps.drop (n - min 1024 (2 ^ l)), []⟩)).bind fun q => split k f ⟨r.ps.take (n - min 1024 (2 ^ l)), nf (r.c ++ pl q)⟩ else some r
/-- a lane register (view 128 = low half), and a value as its two lanes -/
def lane (r : Nat) : Fm := [(4096 * r + 129, 1)]
def cell (r : Nat) : Fm := [(4096 * r + 129, 1), (4096 * (r + 1) + 129, Q.of (2 ^ 64))]
def KB.cel (k : KB) (x : Fm) : Fm := ((k.find (.spl x)).map cell).getD x
abbrev Val := Row × List (List Fm)
structure Memo where
  M : Array (Tm × Fm) := #[]
  P : Std.HashMap Nat Nat := {}
def Memo.put (m : Memo) (p : Nat) (x : Tm × Fm) : Memo := match m with | ⟨M, P⟩ => let n := M.size; ⟨M.push x, P.insert p n⟩
@[inline] def bnd {α β} (x : Option (α × Memo)) (f : α → Memo → Option β) : Option β := match x with | some (a, m) => f a m | none => none
theorem bnd_eq {α β} (x : Option (α × Memo)) (f : α → Memo → Option β) : bnd x f = x.bind fun y => f y.1 y.2 := by cases x <;> rfl
variable (ptr : Tm → Nat) (k : KB) (V : Array Fm)
def memo (t : Tm) (m : Memo) (f : Memo → Option (Fm × Memo)) : Option (Val × Memo) := match m.M[m.P.getD (ptr t) m.M.size]? with
  | some x => if @decide _ (withPtrEqDecEq x.1 t fun _ => inferInstance) then some ((⟨[], x.2⟩, []), m) else none
  | none => bnd (f m) fun y m => some ((⟨[], y⟩, []), m.put (ptr t) (t, y))
def lin (x : Option (Val × Memo)) : Option (Fm × Memo) := bnd x fun y m => if y.1.ps = [] then some (y.1.c, m) else none
def sev : Tm → Memo → Option (Val × Memo)
  | .var n, m => some ((⟨[], V.getD n []⟩, []), m)
  | .con c, m => some ((⟨[], nf [(0, c)]⟩, []), m)
  | t@(.add a b), m => memo ptr t m fun m => bnd (lin (sev a m)) fun x m => bnd (lin (sev b m)) fun y m => some (nf (x ++ y), m)
  | t@(.sc c a), m => memo ptr t m fun m => bnd (lin (sev a m)) fun x m => some (nf (scale c x), m)
  | t@(.frob j a), m => memo ptr t m fun m => bnd (lin (sev a m)) fun x m => if j < 128 then do some (nf (← app VT vid j (k.cel x)), m) else none
  | t@(.view M a), m => memo ptr t m fun m => bnd (lin (sev a m)) fun x m => do some (nf (← each (vterm VT vid M) (k.cel x)), m)
  | t@(.div a b), m => memo ptr t m fun m => bnd (lin (sev a m)) fun x m => bnd (lin (sev b m)) fun y m => do some (pl (← k.find (.div x y)), m)
  | .pair a b r, m => bnd (lin (sev a m)) fun x m => bnd (lin (sev b m)) fun y m => bnd (sev r m) fun z m => some ((⟨(x, y) :: z.1.ps, z.1.c⟩, []), m)
  | t@(.dot a), m => memo ptr t m fun m => bnd (sev a m) fun x m => do let r ← split k 99 (nrm x.1.ps x.1.c); match k.find (.row r) with | some q => some (pl q, m) | none => if r.ps = [] then some (r.c, m) else none
  | .ent a r, m => bnd (lin (sev a m)) fun x m => bnd (sev r m) fun z m => some ((⟨[], []⟩, (x :: z.2.headD []) :: z.2.tail), m)
  | .sep r, m => bnd (sev r m) fun z m => some ((⟨[], []⟩, [] :: z.2), m)
  | t@(.tab i a), m => memo ptr t m fun m => bnd (sev a m) fun x m => do some (pl (← k.find (.tab i (x.2.map trim))), m)
def sevs : LV → List Fm → Memo → Option Memo
  | [], [], m => some m
  | t :: l, x :: u, m => do let y ← lin (sev VT vid ptr k V t m); if y.1 = x then sevs l u y.2 else none
  | _, _, _ => none
def sl' (v n : Nat) : List Fm := (List.range' v n).map (V.getD · [])
def rds (l nw v : Nat) : List ((Nat × LV) × Nat) → List SE → Memo → Option (List SE × Memo)
  | [], s, m => some (s, m)
  | q :: r, .read l' j b ws :: s, m => if l' = l ∧ j = q.1.1 ∧ ws = sl' V (v + nw * q.2) nw ∧ b.all (isBit VT) then (sevs VT vid ptr k V q.1.2 b m).bind (rds l nw v r s) else none
  | _, _, _ => none
def unpad : List SE → List SE
  | .w _ :: s | .skip _ :: s => unpad s
  | s => s
def pfx (a s : List SE) (m : Memo) : Option (List SE × Memo) := if s.take a.length = a then some (s.drop a.length, m) else none
def al1 (s : List SE) (m : Memo) : Ins → Option (List SE × Memo)
  | .snd v n => pfx ((sl' V v n).map .w) s m
  | .com => pfx [.com] s m
  | .stm nr v n => if nr = 1 then pfx [.com, .read nr 0 [] (sl' V v n)] s m else none
  | .lag n => pfx (List.replicate n (.skip 1)) s m
  | .opn l nw qs v => if l ≠ 1 then rds VT vid ptr k V l nw v qs.zipIdx s m else none
  | .coin G v n => match unpad s with
    | .coin o :: s => if n + 1 ≤ o.length + (n = 1 : Bool).toNat ∧ 2 ≤ o.length ∧ (0 < G ∧ G ≤ 64) ∧ sl' V v n = (List.range n).map (fun i => o.getD (if G = 0 ∨ i = 0 then i else i + 1) []) ∧
        (((each (vterm VT vid (mat fun i => if i < G then Q.of (2 ^ i) else 0)) (o.getD 1 [])).bind fun x => k.find (.zero ⟨[], x⟩)).isSome) then some (s, m) else none
    | _ => none
  | .chk t => do let x ← sev VT vid ptr k V t m; let r ← split k 99 (nrm x.1.1.ps x.1.1.c); let _ ← k.find (.zero r); some (s, x.2)
  | .nz t => do let x ← lin (sev VT vid ptr k V t m); let _ ← k.find (.nz x.1); some (s, x.2)
def al : List Ins → List SE → Memo → Bool
  | [], _, _ => true
  | i :: l, s, m => match al1 VT vid ptr k V s m i with | some y => al l y.1 y.2 | none => false
/-- np registers are given (format digest, class bits); variables below np are these -/
def agree (ns n0 np : Nat) (body : List HI) (ref : List Ins) : Bool := let y := walk VT vid th ns n0 body (regs 0 np).toArray 0 {}
  frOk VT && sl' V 0 np = regs 0 np && al VT vid ptr y.2 V ref y.1 {}
end TowerProofs.ReferenceVerifier
