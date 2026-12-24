import LinkTest.BlockSemantics
import Std.Data.HashMap
/-! The load test's core: forms in normal form under the linear facts; search over rows and blocks. -/
namespace PrimeDesign.CircuitLink
def ins (x : Nat × K) : Form → Form
  | [] => if x.2 = 0 then [] else [x]
  | u :: r => if x.1 = u.1 then (if x.2 = u.2 then r else (u.1, x.2 ^^^ u.2) :: r) else if u.1 < x.1 then (if x.2 = 0 then u :: r else x :: u :: r) else u :: ins x r
def add (f g : Form) : Form := f.foldr ins g
def scl (c : K) (f : Form) : Form := if c = 1 then f else f.map fun x => (x.1, if x.2 = 1 then c else kmul c x.2)
abbrev Sb := Array (Option Form)
def nrm (m : Sb) : Nat → Form → Form
  | n + 1, x :: r => match m.getD x.1 none with | some f => nrm m n (add (scl x.2 f) r) | none => x :: nrm m n r
  | _, f => f
def N (m : Sb) (f : Form) : Form := let g := add f []; nrm m ((g.headD (0, 0)).1 + 1) g
structure KR where (ps : List (Form × Form)) (c : Form) deriving DecidableEq
def KR.Holds (y : Tab) (r : KR) : Prop := r.ps.foldr (fun p s => kmul (ev y p.1) (ev y p.2) ^^^ s) 0 = ev y r.c
def Row.ks (r : Row) : List KR := if ∀ p ∈ r.ps, p.1.b = [] ∧ p.1.c = [] then [F3.a, F3.b, F3.c].map fun j => ⟨r.ps.map fun p => (p.1.a, j p.2), j r.c⟩ else []
def cst (one : Nat) : Form → Option K | [] => some 0 | [x] => if x.1 = one then some x.2 else none | _ => none
/-- Products with a constant factor go to the right side. -/
def canon (one : Nat) (m : Sb) (r : KR) : KR :=
  let s := r.ps.foldr (fun p s => let a := N m p.1; match cst one a with
    | some x => ⟨s.ps, if x = 0 then s.c else add (scl x p.2) s.c⟩
    | none => let b := N m p.2; match cst one b with | some x => ⟨s.ps, if x = 0 then s.c else add (scl x a) s.c⟩ | none => ⟨(a, b) :: s.ps, s.c⟩) (KR.mk [] r.c)
  ⟨s.ps, N m s.c⟩
def kinv (a : K) : K := if a = 1 then 1 else ((63).repeat (fun x : K × K => let s := kmul x.1 x.1; (s, kmul x.2 s)) (a, 1)).2
def put (m : Sb) : Form → Sb
  | x :: r => let v := kinv x.2; if (if x.2 = 1 then v else kmul v x.2) = 1 then m.setIfInBounds x.1 (some (scl v r)) else m
  | [] => m
/-- A hint: in large files, linear facts of networks stay rows. -/
def stay (one : Nat) (f : Form) : Bool := one < 256 && 3 ≤ f.length && f.all fun x => x.2 = 1 ∧ x.1 ≠ one ∧ x.1 % 256 ∉ [184, 185, 186, 187, 190, 191, 192]
def pass (one : Nat) (x : Sb × List KR) : Sb × List KR :=
  x.2.foldl (fun (m, l) r => let s := canon one m r; if s.ps = [] ∧ !stay one s.c then (put m s.c, l) else (m, s :: l)) (x.1, [])
def passes (one : Nat) : Nat → Sb × List KR → Sb × List KR
  | 0, x => x
  | n + 1, x => let k := x.2.length; let p := pass one x; if p.2.length = k then p else passes one n p
def hsh (f : Form) : UInt64 := f.foldl (fun h x => mixHash (mixHash h (.ofNat x.1)) (.ofBitVec x.2)) 7
def index {α : Type} (l : List α) (f : α → UInt64) : Std.HashMap UInt64 (List Nat) := l.zipIdx.foldr (fun x h => h.alter (f x.1) fun o => some (x.2 :: o.getD [])) {}
/-- ia, ib, ax, us are hints: rows by first factors, adders by inputs, rising chains. -/
structure Ctx where (z : Cf) (one nb : Nat) (ad : Bool) (sig : List (Nat × Nat)) (m : Sb) (kq : Array KR) (ia ib ax il : Std.HashMap UInt64 (List Nat)) (us : List (List Form)) (ord : Array Nat)
/-- The context under the further facts hs = 0. -/
def Ctx.under (X : Ctx) (hs : List Form) : Ctx :=
  let l := hs.map (KR.mk []) ++ X.kq.toList; let p := passes X.one l.length (X.m, l)
  { X with m := p.1, kq := p.2.toArray, ia := index p.2 fun r => hsh (r.ps.headD default).1, ib := index p.2 fun r => hsh (r.ps.headD default).2,
           il := p.2.zipIdx.foldr (fun x h => if x.1.ps = [] then (x.1.c.take 2).foldr (fun t h => h.alter (hsh [t]) fun o => some (x.2 :: o.getD [])) h else h) {},
           ax := index (List.range X.nb) fun q => mixHash (hsh (N p.1 [(256 * q + 188, 1)])) (hsh (N p.1 [(256 * q + 189, 1)])) }
def chains (f : File) : List (List Form) :=
  let nx := f.rows.filterMap fun r => match r.ps with | [p] => if p.1 = r.c ∧ r.c = ⟨p.2.a, [], []⟩ then some (p.2.a, add p.2.b [(f.one, 1)]) else none | _ => none
  let t : Std.HashMap UInt64 Form := .ofList (nx.map fun p => (hsh p.1, p.2)); let s := index nx (hsh ·.2)
  (nx.filter fun p => p.2 ≠ [(f.one, 1)] ∧ !s.contains (hsh p.1)).map fun p => ((700).repeat (fun l : List Form => match t[hsh (l.headD [])]? with | some v => v :: l | none => l) [p.1]).reverse
def base (ord : Array Nat) (z : Cf) (f : File) : Ctx := Ctx.under ⟨z, f.one, f.nb, f.add, f.sig, .replicate (256 * f.nb) none, (f.rows.flatMap (·.ks)).toArray, {}, {}, {}, {}, chains f, ord⟩ []
def Ctx.rows (X : Ctx) (i : Std.HashMap UInt64 (List Nat)) (a : Form) : List KR := (i.getD (hsh a) []).filterMap (X.kq[·]?)
/-- The facts contradict one another. -/
def Ctx.bad (X : Ctx) : Bool := N X.m [(X.one, 1)] = []
/-- A search with a block pointer; true if some way passes. -/
def G (α : Type) := Nat → (α → Nat → Bool) → Bool
instance : Monad G where pure a := fun s k => k a s; bind g f := fun s k => g s fun a t => f a t k
def chk (b : Bool) : G Unit := fun s k => b && k () s
def pickAny {α β : Type} (l : List α) (f : α → Option β) : G β := fun s k => l.any fun a => match f a with | some b => k b s | none => false
def once (g : G Unit) : G Unit := fun s k => g s (fun _ _ => true) && k () s
def seek (n : Nat) : G Unit := fun _ k => k () n
/-- The first block from the pointer on, in the order ord, that passes. -/
def next (ord : Array Nat) (nb : Nat) {β : Type} (f : Nat → Option β) : G β := fun s k =>
  match (List.range' s (nb - s)).findSome? fun i => let q := ord.getD i i; if q < nb then (f q).map (i, ·) else none with | some x => k x.2 (x.1 + 1) | none => false
end PrimeDesign.CircuitLink
