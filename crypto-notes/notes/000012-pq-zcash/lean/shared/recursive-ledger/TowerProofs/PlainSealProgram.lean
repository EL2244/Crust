import TowerProofs.KeyVerifierSpec
import TowerProofs.NodeIndexMaps
/-! The seal with plain Keccak layers and a packed table, from the last stage to the ring switch, as a program on values. Definitions only. -/
namespace TowerProofs.ReferenceVerifier
inductive VP (α : Type) | ret (a : α) | rej | rcv (n : Nat) (k : (Nat → Q) → VP α) | ch (g : Nat) (k : Q → VP α) | chv (n : Nat) (k : (Fin n → Q) → VP α)
namespace VP
variable {α β : Type}
def bind : VP α → (α → VP β) → VP β
  | ret a, f => f a | rej, _ => rej | rcv n k, f => rcv n fun m => (k m).bind f | ch g k, f => ch g fun m => (k m).bind f | chv n k, f => chv n fun m => (k m).bind f
/-- a schedule: n words sent, or n coins behind g (+ X) bits -/
abbrev Sc := List (Option Nat × Nat)
def run (Z : Nat → Q) : VP α → Sc → Nat → Option α
  | ret a, [], _ => some a
  | rcv n k, x :: l, o => if x = (none, n) then run Z (k fun i => if i < n then Z (o + i) else 0) l (o + n) else none
  | ch g k, x :: l, o => if x = (some g, 1) then run Z (k (Z o)) l (o + 1) else none
  | chv n k, x :: l, o => if x = (some 0, n) then run Z (k fun i => Z (o + i)) l (o + n) else none
  | _, _, _ => none
def ins (X : Nat) : Sc → Nat → List Ins
  | [], _ => []
  | (g, n) :: l, v => g.elim (.snd v n) (fun g => .coin (g + X) v n) :: ins X l (v + n)
def len (l : Sc) : Nat := (l.map (·.2)).sum
def gd (a : Array Q) (i : Nat) : Q := a.getD i 0
def tb (n : Nat) (f : Nat → Q) : Array Q := Array.ofFn (n := n) fun i => f i
def ls (l : List α) (f : α → Q) : Q := l.foldl (fun a x => a + f x) 0
def sm (n : Nat) (f : Nat → Q) : Q := ls (List.range n) f
def acc (n : Nat) (l : List (Nat × Q)) : Array Q := l.foldl (fun a x => a.modify x.1 (· + x.2)) (Array.replicate n 0)
/-- first coin = low bit -/
def eqA : List Q → Array Q
  | [] => #[1]
  | x :: r => let a := eqA r; tb (2 * a.size) fun i => (if i % 2 = 0 then 1 + x else x) * gd a (i / 2)
def crds : List Q → List Q → Q → VP (List Q × Q)
  | [], rs, v => ret (rs, v)
  | c :: l, rs, v => rcv 2 fun m => ch 1 fun x => crds l (rs ++ [x]) (v + c * (m 0 + m 1) + x * (m 0 + x * m 1))
def qrs : Nat → List Q → Q → VP (List Q × Q)
  | 0, rs, v => ret (rs, v)
  | n + 1, rs, v => rcv 2 fun m => ch 1 fun x => qrs n (rs ++ [x]) (m 0 + x * (v + m 1 + x * m 1))
/-- halvings of an inner product of e terms; gives value, product of the coins, weights of both sides -/
def halv : Nat → Nat → Q → VP (Q × Q × Array Q × Array Q)
  | 0, _, v => rcv 1 fun a => ch 0 fun r => ret (v + r * a 0, 1, #[r], #[a 0])
  | n + 1, e, v => rcv 2 fun m => ch 1 fun x => (halv n ((e + 1) / 2) (m 0 + x * (v + x * m 1))).bind fun o => let h := (e + 1) / 2
      ret (o.1, o.2.1 * x, tb e fun i => if i < h then gd o.2.2.1 i else gd o.2.2.1 (i - h) * x, tb e fun i => if i < h then gd o.2.2.2 i * x else gd o.2.2.2 (i - h))
/-- bit x = 64 lane + z. Cover of chi: entry, left operand, right operand; the 11 sources of a bit of the linear layer -/
def cE (x : Nat) : Nat := x / 320 * 192 + [0, 1, 1, 2, 0].getD (x / 64 % 5) 0 * 64 + x % 64
def cL (e : Nat) : Nat := e / 192 * 320 + [1, 3, 4].getD (e / 64 % 3) 0 * 64 + e % 64
def cR (x : Nat) : Nat := x / 320 * 320 + [2, 2, 4, 0, 0].getD (x / 64 % 5) 0 * 64 + x % 64
def nb (d x : Nat) : Nat := 64 * KeccakPerm.nx (x / 64) d + x % 64
def src (x : Nat) : List Nat := @KeccakPerm.linB _ ⟨(· ++ ·)⟩ (fun j z => [64 * j + z]) (x / 64) (x % 64)
def back1 (U : Array Q) (s : Q) (al be : Array Q) : Array Q :=
  let W := acc 1600 ((List.range 960).map (fun e => (cL e, gd al e)) ++ (List.range 1600).flatMap fun x => let y := s * gd U x; [(cR x, gd be (cE x) * gd U x), (x, y), (nb 2 x, y)])
  acc 1600 ((List.range 1600).flatMap fun x => (src x).map (·, gd W x))
def layers (pre : List Q → Q) : Nat → List Q → Array Q → Q → VP (List Q × Array Q × Q)
  | 0, c, U, v => ret (c, U, v)
  | l + 1, c, U, v => (crds c [] (v + (sm 64 fun z => if (KeccakPerm.RC.getD l 0).testBit z then gd U z else 0) * pre c)).bind fun p => (halv 10 960 p.2).bind fun o => layers pre l p.1 (back1 U o.2.1 o.2.2.1 o.2.2.2) o.1
def gath (τ : List Nat) (m : Nat) : Nat := τ.foldr (fun t a => (m.testBit t).toNat + 2 * a) 0
def prd (j : Nat) : List Q → List Q → Q
  | a :: s, b :: t => (sq j a + b + 1) * prd j s t
  | _, _ => 1
end VP
open VP IndexMaps
/-- k.f.gg + 3 = lg clients, k.f.neu = tiles of calls, k.f.LN = lk of the first level - 5; In lane i = KA i + the word at place PS i -/
structure Vs where
  k : Vk
  (hb NU PB : Nat)
  PS : Nat → Option Nat
  KA : Nat → TowerField.K
namespace Vs
variable (s : Vs)
def LN : Nat := s.k.f.gg + 3
/-- order of the rounds of a layer on (client bits, slot bits), its inverse; place of (bit, place, client) bits in (coordinate, symbol) -/
def σ : List Nat := let n := s.LN; [0, 1, 2, n, n + 1, n + 2, n + 3] ++ List.range' 7 (n - 7) ++ List.range' (n + 6) s.k.LC ++ [n + 4, n + 5, 6, 3, 4, 5]
def σ' : List Nat := (List.range s.σ.length).map s.σ.idxOf
def τ : List Nat := let h := s.hb; [0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 10, 11, 11 + h, 12 + h, 13 + h] ++ List.range' 12 (h - 1) ++ List.range' (14 + h) 4
/-- rounds of the end batching: bits, then places, top first -/
def κ : List Nat := (List.range 6).reverse ++ (List.range' 6 s.PB).reverse
def mp (m z : Nat) : Q := (s.k.P.mp[m / 2]!)[64 * (m % 2) + z]!
/-- weight, half map, lane -/
abbrev En := List (Q × Nat × Nat)
def ents (om nu : List Q) : En := ((s.k.ord.zip om).flatMap fun x => match s.k.key[x.1]! with | m :: ln => ln.zipIdx.filterMap fun y => if y.1 = 4294967295 then none else some (x.2, 2 * m + y.2 / 2, y.1) | _ => []) ++
  (s.k.fx.toList.zip nu).flatMap fun x => x.1.zipIdx.filterMap fun y => if y.1 = 4294967295 then none else some (if y.2 = 2 ∨ y.2 = 3 ∨ y.2 = 5 then x.2 * Q.of 18446744073709551616 else x.2, 0, y.1)
def nm : Nat := 2 * s.k.P.mp.size
def mkU (E : En) (e : Array Q) : Array Q := let a := acc (25 * s.nm) (E.map fun x => (25 * x.2.1 + x.2.2 / 2 % 25, if x.2.2 % 2 = 1 then x.1 * gd e (x.2.2 / 50) else 0))
  tb 1600 fun x => sm s.nm fun m => let y := gd a (25 * m + x / 64); if y = 0 then 0 else y * s.mp m (x % 64)
def kb (i : Nat) (f : Nat → Q) : Q := let a := s.KA i; if a = 0 then 0 else sm 64 fun z => if a.getLsbD z then f z else 0
def pre (c : List Q) : Q := let a := eqA ((pick 0 c s.σ').drop (s.LN + 6)); sm s.k.f.neu (gd a)
structure Res where
  (v c0 c1 : Q) (sg : Array Q) (r0 r1 xr : List Q)
def pt (xr c : List Q) : List Q := pick 0 (xr.take (11 + s.hb) ++ c.take 7) s.τ
def back (c : List Q) (E : En) (v : Q) : VP Res := let n := 1600 * s.k.f.neu
  .rcv 1 fun v1 => (qrs (s.k.LC + 6) [] (v + v1 0)).bind fun b => (layers s.pre 24 (pick 0 (c ++ b.1) s.σ) (s.mkU E (eqA b.1)) b.2).bind fun y => .ch 0 fun mu =>
  let p := pick 0 y.1 s.σ'; let e := eqA (p.drop s.LN); let U := y.2.1
  (qrs (s.PB + 6) [] (v1 0 + (ls E fun x => if x.2.2 % 2 = 0 then x.1 * s.kb (x.2.2 / 2) (s.mp x.2.1) else 0) + mu * (y.2.2 + sm n fun i => gd e (i / 25) * s.kb i fun z => gd U (64 * (i % 25) + z)))).bind fun xi =>
  let xr := pick 0 xi.1 s.κ; let ez := eqA (xr.take 6); let ep := eqA (xr.drop 6); let dm := tb s.nm fun m => sm 64 fun z => gd ez z * s.mp m z; let du := tb 25 fun l => sm 64 fun z => gd ez z * gd U (64 * l + z)
  let ec := eqA ((s.pt xr c).take 5); let TF := tb 32 s.k.f.TF
  .rcv 32 fun w => if xi.2 = sm 32 fun i => gd ec i * w i then .chv 32 fun sg => let sg := Array.ofFn sg
    .ret ⟨sm 32 fun j => gd sg j * sm 32 fun i => gd TF i * sq j (w i), ls E fun x => if x.2.2 % 2 = 0 then x.1 * ((s.PS (x.2.2 / 2)).elim 0 (gd ep) * gd dm x.2.1) else 0,
      mu * sm n fun i => gd e (i / 25) * ((s.PS i).elim 0 (gd ep) * gd du (i % 25)), sg, c, p.take s.LN, xr⟩ else .rej
def hi (xr c : List Q) : Array Q := let a := eqA (c.drop 7); let u := eqA (xr.drop (11 + s.hb)); tb (a.size * s.NU) fun h => gd a (h / s.NU) * gd u (h % s.NU)
/-- the weight at the fold coins -/
def wt (o : Res) (GV : List Q) : Q := let e := eqA (GV.drop (13 + s.hb)); if ¬ (o.r0.length = s.LN ∧ o.r1.length = s.LN) then 0 else
  ls [(o.c0, o.r0), (o.c1, o.r1)] fun x => let t := (s.pt o.xr x.2).drop 5; let h := s.hi o.xr x.2; sm 32 fun j => gd o.sg j * (sq j x.1 * (prd j t GV * sm h.size fun i => sq j (gd h i) * gd e i))
def rr (n : Nat) : Sc := (List.replicate n [(none, 2), (some 1, 1)]).flatten
def sched : Sc := (none, 1) :: rr (s.k.LC + 6) ++ (List.replicate 24 (rr (s.LN + s.k.LC + 16) ++ [(none, 1), (some 0, 1)])).flatten ++ (some 0, 1) :: rr (s.PB + 6) ++ [(none, 32), (some 0, 32)]
/-- arguments: words and coins of this part, client coins (top bit first), weights of wires and fixed rows, claim, fold coins -/
def tv (t : Nat) (F : List (List Q)) : Q := let a := (F.getD · []); let Z := (a 0).toArray
  match run (gd Z) (s.back (a 1).reverse (s.ents (a 2) (a 3)) ((a 4).headD 0)) s.sched 0 with
  | none => 1
  | some o => if t = 0 then 0 else if t = 1 then o.v else s.wt o (a 5)
end Vs
end TowerProofs.ReferenceVerifier
