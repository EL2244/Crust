import TowerProofs.LaneVerifierSpec
import TowerProofs.CircuitPrograms
import Std.Data.HashMap
/-! The Keccak verifier (VK) as a generator. It reads the format, the leaf's verifier program and its cover file only. -/
namespace TowerProofs.ReferenceVerifier
open Fmt
/-- key w = (map, four lanes) of a view or hint wire; fx = six lanes; cov l = (pull, cover, t0, tv, tw) -/
structure Vk where
  f : Fmt
  P : KeccakPrograms.Prog
  (key fx : Array (List Nat))
  (DM LC NRB : Nat)
  ord : List Nat
  cov : Nat → Nat → Array Nat
namespace Vk
variable (k : Vk)
/-- items a slot -/
def ni : Nat := k.f.ns / 2 ^ (k.f.gg + 4)
def cm (x : Tm) : Tm := dot [] x
abbrev St := Array LV × Array (List (Tm × Tm))
@[inline] def fin (s : St) (w : Nat) : Tm × St := let x := cm (dot s.2[w]!.reverse (sum s.1[w]!)); (x, s.1.set! w [x], s.2.set! w [])
def pull (l : Nat) (v : Tm) (s : St) : Tm × St := let r := (k.cov l 0).foldl (fun (r : LV × St) i => let (o, a, b) := fin r.2 i
    match k.P.w[i]? with | some (KeccakPrograms.Wire.sum c ls _) => (.sc c o :: r.1, ls.foldl (fun a t => a.modify t.2 ((if t.1 = 1 then o else .sc t.1 o) :: ·)) a, b) | _ => (r.1, a, b)) ([v], s)
  (cm (sum r.1), r.2)
def poly (h : LV) (x : Tm) : Tm := let a := pw x 16; ip a ((R ((h.length + 15) / 16)).map fun i => ip a (sl h (16 * i) 16)) 0 4
def laur (v : Tm) : G (Tm × Tm × Tm) := do let h ← rcv 254; let th ← k.f.ch 8; let ti ← dv 1 th; pure (dot [(th, poly (h.drop 127) th), (ti, poly (h.take 127).reverse ti)] v, th, ti)
def kaps (ti : Tm) (q : LV) : LV := (R 15).map fun p => let l := 5 * (p / 3) + 2 * (p % 3); if p % 3 < 2 then dot [(fr ti 6, g q (l + 1))] (g q l) else cm (g q l)
def halves : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, e => if 1 < e then e :: halves n ((e + 1) / 2) else []
def stage (l : Nat) (x : LV × Tm × St) : G (LV × Tm × St) := let (v, s) := k.pull l x.2.1 x.2.2; let cu := k.cov l 1; let gg := k.f.gg
  if cu.size = 0 then pure (x.1, v, s) else do
  let y ← rep (fun i y => do let q := if i < gg then gg - 1 - i else i; let m ← rcv 2; let r ← k.f.ch 1; pure (y.1.set q r, dot [(g y.1 q, g m 0 + g m 1), (r, g m 0), (fr r 1, g m 1)] y.2)) (gg + 3) 0 (x.1, v)
  let z := halves 40 cu.size; let u ← rep (fun _ u => do let m ← rcv 2; let r ← k.f.ch 1; pure (u.1 ++ [r], dot [(r, u.2), (fr r 1, g m 1)] (g m 0))) z.length 0 ([], y.2)
  let a ← rcv 1; let r ← k.f.ch 1; let t ← dv 1 (prod 1 u.1)
  let w := (z.zip u.1).foldr (fun (e, x) (w : LV × LV) => (w.1 ++ (w.1.take (e / 2)).map (· * x), w.2.map (· * x) ++ w.2.take (e / 2))) ([r * t], [g a 0 * t])
  pure (y.1, t * dot [(r, g a 0)] u.2, (w.1.zip w.2).zipIdx.foldl (fun s (x, e) => let a := s.1.modify cu[e]! (x.1 :: ·)
    (a, (List.range' (k.cov l 2)[e]! ((k.cov l 2)[e + 1]! - (k.cov l 2)[e]!)).foldl (fun b j => b.modify (k.cov l 3)[j]! ((x.2, a[(k.cov l 4)[j]!]!.getLastD 0) :: ·)) s.2)) s)
def grp {α} (l : List (List Nat × α)) : List (List Nat × List α) := ((l.foldl (fun (m : Std.HashMap (List Nat) (List α)) x => m.insert x.1 (x.2 :: m.getD x.1 [])) {}).toList.map fun x => (x.1, x.2.reverse)).mergeSort fun a b => a.1 ≤ b.1
def lt (apw cr : LV) : LV := let pi := fun i => g apw (i / 5 + 5 * ((2 * (i % 5) + 3 * (i / 5)) % 5)); let w := (R 25).map fun i => pi i * g cr (KeccakPerm.rho i)
  let c1 := (R 5).map fun x => dot ((R 5).map fun y => (pi (x + 5 * y), g cr ((KeccakPerm.rho (x + 5 * y) + 1) % 64))) (sum ((R 5).map fun y => g w ((x + 2) % 5 + 5 * y))); (R 25).map fun i => g w i + g c1 ((i + 4) % 5)
def klay : Nat → (v th : Tm) → (kap tau om r tp : LV) → G (Tm × List LV)
  | 0, v, _, _, _, _, _, _ => pure (v, [])
  | l + 1, v, th, kap, tau, om, r, tp => do
    let f := k.f; let NE := f.gg + k.LC; let x := (R 6).scanl (fun x j => x * fr th j) 1
    let v := dot [(g kap 0 * sum ((R 7).filterMap fun j => if (KeccakPerm.RC.getD l 0).testBit (2 ^ j - 1) then some (g x j) else none), sum tp)] v
    let y ← rcv 7; let gp := pw (← f.ch 3) 8; let h ← rcv 381; let h := h.take 127 ++ ip gp (y ++ [fr v 7 + sum ((R 7).map fun j => fr (g y j) (7 - j))]) :: h.drop 127; let z ← f.ch 9
    let sk := (R 8).scanl (fun s _ => cm (s + fr s 1)) z; say (.nz (g sk 7)); let mono := fun n o => (R n).foldl (fun (x : LV) i => x ++ [g x ((i + 1) &&& i) * g sk (o + ((i + 1) ^^^ i).log2)]) [1]
    let xl := mono 15 0; let c ← f.cubs (NE + 6) (ip (mono 23 4) ((R 24).map fun i => ip xl (sl h (16 * i) 16))); let rho := c.1; let L := (R 128).map fun d => Tm.div (g sk 7) (z + .con (f.om d))
    let gj := (R 8).map fun j => prod (ip om L 0 j * (g gp j * sum ((R 4).map fun i => .sc (f.th i) (fr (g tau i) j)))) (rho.zipIdx.map fun (p, i) => if i < NE then fr (g r i) j + p + 1 else p * fr th (5 + NE - i + j) + p + 1)
    let b ← rcv 25; ck ((R 25).map fun i => let x := g kap (3 * (i / 5) + i % 5 / 2); let x := if i % 5 % 2 = 1 then x * fr th 6 else x
      (dot ((R 8).map fun j => (g gj j, fr x j)), dot [(g b (KeccakPerm.nx i 1) + 1, g b (KeccakPerm.nx i 2))] (g b i))) c.2
    let apw := pw (← f.ch 5) 25; let E := eqt (rho.drop NE); let r := rho.take NE; let tp := eqt (r.drop f.gg) f.neu
    if l = 0 then pure (ip apw b, [apw, E, L, r, tp]) else do
      let (v, th, ti) ← k.laur (ip apw b); let a := th * (fr ti 6 + 1)
      klay l v th (kaps ti (lt apw ((E.take 63).scanl (fun c e => dot [(th, c), (e, a)]) (prod 1 ((rho.drop NE).zipIdx.map fun (p, i) => p * fr ti (5 - i) + p + 1))))) ((R 4).map fun i => .con (f.v i)) L r tp
def run : G LV := do
  let f := k.f; let gg := f.gg; let no := 2 ^ 32 - 1; let P ← f.pins 0 0 (f.lv.headD ⟨0, 0, 0, 0, 0, 0, 0⟩); let S ← new f.ns (.stm 1 · f.ns); say (.lag 128); let na := k.P.az.length
  let rc ← f.coins 5 (gg + 3 + k.NRB); let nu := (List.range' 1 (na + k.fx.size - 1)).foldl (fun (n : Array Tm) i => n.push (n[i - 2 ^ i.log2]! * g rc (gg + 3 + i.log2))) #[1]
  let x ← rep (fun i => k.stage (k.DM - i)) k.DM 0 (rc.take (gg + 3), 0, k.P.az.zipIdx.foldl (fun a (w, i) => a.modify w (nu[i]! :: ·)) (k.P.w.map fun _ => []), k.P.w.map fun _ => [])
  let rc := x.1; let (v, s) := k.pull 0 x.2.1 x.2.2; let hf := fun h => mat fun i => if i / 64 = h then Q.of (2 ^ (i % 64)) else 0; let (lo, hi) := (hf 0, hf 1)
  let PB := ({ f with nm := 0, np := 4 * k.ni }.pubs (S.flatMap fun x => [.view lo x, .view hi x]) rc).tail
  let r ← f.rounds (k.LC + 6) (dot (k.ord.filterMap fun i => match k.P.w[i]? with | some (KeccakPrograms.Wire.pub j) => some ((fin s i).1, g PB j) | _ => none) (sum (v :: k.P.fx.zipIdx.map fun (x, i) => .sc x.2.2 nu[na + i]!)))
  let rb := r.1.reverse; let e := (eqt rb (64 * f.nU)).toArray
  let lw := grp (k.fx.toList.zipIdx.flatMap fun (x, i) => x.zipIdx.filterMap fun (l, j) => if l = no then none else some ([l], if j = 2 ∨ j = 3 ∨ j = 5 then Tm.sc (Q.of (2 ^ 64)) nu[na + i]! else nu[na + i]!))
  let gr := grp ((k.ord.flatMap fun i => match k.key[i]! with
      | m :: ln => let o := (fin s i).1; ((ln.filter (· ≠ no)).map (· / 50)).eraseDups.map fun t => (m :: ln.map fun l => if l ≠ no ∧ l / 50 = t then l % 50 else no, (o, e[t]!))
      | _ => []) ++ lw.map fun q => ([0, q.1.head! % 50, no, no, no], (sum q.2, e[q.1.head! / 50]!)))
  let A := grp (gr.flatMap fun q => let x := dot q.2; q.1.tail.zipIdx.filterMap fun (l, u) => if l = no then none else some ([l, q.1.head!, u / 2], x))
  let lanes := fun io (wz : LV) => (R 25).map fun l => dot (A.filterMap fun q => if q.1.head! = 2 * l + io then some (sum q.2, cm (sum (wz.zipIdx.map fun (w, z) => .sc (k.P.mp[q.1[1]!]!)[64 * q.1[2]! + z]! w))) else none)
  let v1 ← rcv 1; let (v, th, ti) ← k.laur (r.2 + g v1 0); let q := sl rb k.LC 6 ++ [g rc gg]; let T0 := eqt (rb.take k.LC) f.nU
  let (v, y) ← k.klay 24 v th (kaps ti (lanes 1 (pw ti 64))) (eqt (rc.drop (gg + 1))) (eqt q) (rc.take gg ++ rb.take k.LC) (T0.take f.neu)
  let m ← f.ch 0; let xi ← f.rounds 11 (dot [(m, v)] (g v1 0)); let a ← rcv 2; let e5 := eqt (xi.1.take 5) 25; let e6 := eqt (xi.1.drop 5)
  ck [(ip e5 (lanes 0 e6), g a 0), (m * ip e5 (lt y[0]! ((R 64).map fun i => ip (y[1]!.rotateLeft i) e6)), g a 1)] xi.2
  let n ← f.ch 0; let s ← rcv 32; ck [(n, g a 1)] (ip (eqt ([3, 4, 8, 9, 10].map (g xi.1))) s + g a 0)
  f.pcs P ([], [], s) fun sg GV => let RS := GV.drop 6; let ic := [1, 2, 3, 0, 4, 5, 6, 7, 8].map (g RS); let wl := eql (ic.take 2); let e := eql (ic.drop 2); let es := eql (sl RS (9 + gg) 2)
    let U := eql (sl RS (11 + gg) (f.LN - 1 - gg)) ((f.nU + 3) / 4); let ET := (R f.nU).map fun u => g U (u / 4) * g es (u % 4)
    dot ((R 32).map fun j => let m := fun (x : Tm) (a b : LV) => prod x ((a.reverse.zip b).map fun y => fr y.1 j + y.2 + 1)
      (m (g sg j) ([0, 1, 2, 5, 6, 7].map (g xi.1)) GV, dot [(m (m 1 (rc.take gg) (RS.drop 9)) (q ++ rc.drop (gg + 1)) ic, ip T0 ET 0 j),
        (m (fr n j) (y[3]!.take gg) (RS.drop 9) * ip y[4]! ET 0 j * ip y[2]! e 0 j, sum ((R 4).map fun i => .sc (sq j (f.v i)) (g wl i)))]))
  pure S
def ref : List Ins := (k.run 0).2.2
end Vk
end TowerProofs.ReferenceVerifier
