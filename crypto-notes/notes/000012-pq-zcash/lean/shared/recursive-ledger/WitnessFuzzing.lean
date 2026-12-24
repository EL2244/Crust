import TraceKit
/-! Random edits of witnesses and bodies; an accepted block is judged by ground truth. The thief knows every opening. -/
open LedgerRules LedgerRules.ChainCircuits Tr
def rnd (s i : Nat) (m : Nat) : Nat := o.H 99 [s, i] / 8 % m
def edit (s : Nat) (ws : Array Nat) (ps : Array (Path Nat Bool)) (hs : Array (List (Row Nat U Bool))) (w : VW) : VW :=
  let x := ws[if rnd s 7 2 == 0 then rnd s 1 ws.size else 2 + rnd s 1 2]!; let n : U := #[0, 1, 2, 3, 10, 90, 100, 190, (0 : U) - 10, (0 : U) - 100, 0x2000000000000000, 77, 177][rnd s 2 13]!; let p (f : Ps → Ps) := { w with pos := w.pos.modify (rnd s 3 2) f }
  match (if rnd s 6 2 == 0 then rnd s 0 30 else #[3, 27, 27, 5, 6, 16, 24, 24, 25, 28][rnd s 0 10]!) with
  | 0 => { w with e := n } | 1 => { w with rt := x } | 2 => { w with hr := x } | 3 => { w with rho := x } | 4 => { w with gr := x } | 5 => { w with nw := !w.nw } | 6 => { w with cu := !w.cu }
  | 7 => p fun q => { q with vt := !q.vt, row := r0 x n } | 8 => { w with x1 := n } | 9 => { w with kF := x } | 10 => { w with w := n } | 11 => { w with cap := n } | 12 => { w with prev := { w.prev with s := n } }
  | 13 => { w with prev := { w.prev with owed := !w.prev.owed } } | 14 => { w with prev := { w.prev with rho := x } } | 15 => p fun q => { q with sp := !q.sp } | 16 => p fun q => { q with r := !q.r }
  | 17 => p fun q => { q with v := n } | 18 => p fun q => { q with o := x } | 19 => p fun q => { q with x := x } | 20 => p fun q => { q with z := x } | 21 => p fun q => { q with f := x } | 22 => p fun q => { q with t := x }
  | 23 => p fun q => { q with path := ps[rnd s 4 ps.size]! } | 24 => { w with hist := hs[rnd s 4 hs.size]! } | 25 => { w with hist := w.hist.modify (rnd s 4 3) fun r => { r with bs := r.bs.modify (rnd s 5 5) (!·) } }
  | 26 => { w with hist := w.hist.modify (rnd s 4 3) fun r => { r with ws := r.ws.set (rnd s 5 3) x } } | 27 => { w with rho := o.H DomainTagNumber.r [9, x], gr := x } | 28 => { w with hist := w.hist.drop 1 ++ w.hist.take 1 } | _ => { w with al := x }
def walk (two : Bool) (off : List Ck) (seed it : Nat) : Except String String := do
  let P := par two off; let (c, nl) ← world P; let n := (nl.getD · default)
  let old := mk c 3 [⟨500, [.sp (n 3), .out 500 10 20], 0, 9⟩]; let cl ← c.to 22; let c ← c.add [old]; let c ← c.to 22
  let hon := mk c 22 [⟨100, [.sp (n 0), .out 100 90 21], 0, 1⟩, ⟨500, [.sp (n 4)], 1, 2⟩] { ed := fun k w => if k = 0 then { w with x1 := 5 } else w }; let c := c.sign 100 hon 0 1
  let all := [old, hon, mk cl 22 [⟨500, [.sp (n 3), .sp (n 1)], 0, 9⟩], mk cl 22 [⟨500, [.sp (n 3)], 0, 9⟩], mk c 22 [⟨500, [.sp (n 3)], 0, 9⟩] { ed := fun _ w => { w with hist := ((Hs P).build o (c.blks.map (Blk.view o P ·)) (w.pos.map fun p => (p.sp, p.mkk A P, 2))).getD [] } }]; let vs := all.flatMap (·.vs.map (·.2))
  let ws := (0 :: vs.flatMap (fun w => [w.rt, w.hr, w.rho, w.gr, w.kF, w.al] ++ w.pos.flatMap fun p => [p.o, p.x, p.z, p.f, p.t, p.mkk A P]) ++ all.flatMap (fun t => t.b.pairs.flatMap fun g => [g.1, g.2]) ++ nl.map (·.cm P) ++ [o.H DomainTagNumber.u [9]]).eraseDups.toArray
  let ps := (vs.flatMap (·.pos.map (·.path))).toArray; let hs := (vs.map (·.hist)).toArray
  let used := nl.map (·.psi) ++ [(old.b.pairs.getD 1 (0, 0)).2]; let lv := c.blks.flatMap Blk.leaves; let mut ok := 0; let mut bad : List String := []
  for i in [0:it] do
    let s := o.H 98 [seed, i]; let r := rnd s; let ac (j : Nat) : Ac := #[Ac.sp (n 0), .sp (n 1), .sp (n 3), .sp (n 4), .sp (n 4), .out 100 90 21, .out 500 90 21, .out 500 10 20, .out 500 0 22, .out 500 0 23, .out 500 10 20, .sp { n 4 with v := 190 }, .out 500 (0 - 10) 24, .lk 4 2].getD (r j 14) (.out 500 0 1)
    let cs : List Ce := if r 10 6 == 0 then [⟨100, [.sp (n 0), .out 100 90 21], 0, 1⟩, ⟨500, [.sp (n 4)], 1, 2⟩] else if r 10 6 == 3 then [⟨500, [ac 12, ac 13], 0, 9⟩, ⟨500, [ac 15], 0, 9⟩] else if r 10 3 == 1 then [⟨#[100, 500][r 11 2]!, [ac 12, ac 13], 0, 1⟩, ⟨#[100, 500, 500][r 14 3]!, [ac 15], .ofNat (r 16 2), .ofNat (1 + r 17 2)⟩] else [⟨500, [ac 12, ac 13], 0, 1⟩]
    let h := #[22, 22, 22, 21, 20, 18, 12, 3][r 18 8]!
    let t := mk c h cs { bal := r 34 2 == 0, cap := #[2, 2, 0][r 35 3]!, fee := #[1, 0, 2, 50][r 19 4]!, coin := #[0, 0, 0, 9][r 20 4]!, ed := fun k w => (List.range (r (21 + k) 3)).foldl (fun w j => edit (s + 10 * k + j) ws ps hs w) (if k = 0 && r 25 4 > 0 then { w with x1 := 5 } else w) }
    let t := if r 26 4 == 0 then { t with b := { t.b with As := hon.b.As, cmF := if r 27 2 == 0 then t.b.cmF else hon.b.cmF }, ss := hon.ss, vs := (t.vs.zip hon.vs).map fun (a, b) => (a.1, { a.2 with prev := b.2.prev }) } else t
    let t := if r 28 8 == 0 then { t with b := { t.b with pairs := t.b.pairs.modify (r 29 3) fun g => if r 30 2 == 0 then (ws[r 31 ws.size]!, g.2) else (g.1, ws[r 31 ws.size]!) } } else t
    let t := if r 32 8 == 0 then { t with ss := t.ss.map fun x => { x with au := 500, hi := 9, lo := 0 } } else if r 32 8 == 1 then { t with b := { t.b with x := .ofNat (r 33 7) } } else t
    if (c.add [t]).toBool then
      ok := ok + 1
      let q := (t.vs.flatMap fun x => x.2.pos.map (·, x.2)).take t.b.pairs.length; let sp := (q.filter (·.1.sp)).map fun x => (x.1.cm A P x.2.rho, x.1); let ou := q.filter fun x => !x.1.sp && !x.1.vt; let lw := (t.vs.getLast?.map (·.2.w.toNat)).getD 0
      let f (b : Bool) (x : String) := if b then [x] else []
      let e := f ((sp.map (·.2.v.toNat)).sum != (ou.map (·.1.v.toNat)).sum + lw || t.b.fee.toNat > lw) "balance" ++ f (sp.any fun x => !lv.contains x.1) "invented" ++ f (sp.any (·.1 == (n 3).cm P) || !(sp.map (·.1)).Nodup) "respend" ++
        f (sp.any (·.1 == (n 1).cm P) || (sp.any (·.1 == (n 0).cm P) && !(t.b.pairs.map (·.1)).contains (hon.b.pairs.getD 1 (0, 0)).1)) "theft" ++ f (ou.any (fun x => used.contains (x.1.psi A P x.2.rho)) || !(ou.map fun x => x.1.psi A P x.2.rho).Nodup) "twin" ++
        f ((q.zip t.b.pairs).any fun (x, g) => g != (x.1.g0 A P (Hs P) x.2.rho t.b.x, x.1.g1 A P (Hs P) x.2.rho t.b.x)) "words" ++ f (sp.isEmpty && t.b.coin == 0) "inputless"
      bad := e ++ bad
  pure s!"two {two} off {(toString (repr off)).replace "LedgerRules.ChainCircuits.Ck." ""}: accepted {ok}, bad {bad.length} {bad.eraseDups}"
/-- hostile host: three cells, any owners, ranges, contents, lane input or lane output. The user approves every screen; any press on a bundle with the coin signs
    the lane. It wins if the user loses more than the payees named on screens (each output once), the fee and the lane output. -/
def host (off : List Ck) (seed it : Nat) : Except String String := do
  let C := if seed ≥ 300 then 4 else 2; let (c, nl) ← world (par false off); let P := { par false off with maxN := 12, C }; let c := c.as P; let n := (nl.getD · default); let mut ok := 0; let mut bad := 0; let rs := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
  for i in [0:it] do
    let r := rnd (o.H 97 [seed, i]); let coin := r 0 2 * 9; let vb : U := if coin == 0 then #[0, 0, 100][r 1 3]! else #[(0 : U) - 100, 0 - 100, 0][r 1 3]!; let chg := #[100, 500][r 2 2]!
    let cs : List Ce := (List.range 3).map fun k => let au := #[100, 100, 500, 600][r (10 + k) 4]!; let g := (rs.filter fun y => r (20 + k) 8 == 0 || y.1 ≤ k && k < y.2); let g := g.getD (r (30 + k) g.length) (0, 3)
      ⟨au, [if au != 600 && r (40 + k) 2 == 0 then .sp (n (if au == 100 then k else 3 + k % 2)) else .out 100 0 (50 + k), .out #[100, 500][r (60 + k) 2]! #[0, 98, 100][r (70 + k) 3]! (80 + k)] ++ (List.range (C - 2)).map (fun i => .out #[100, 500][r (90 + 2 * k + i) 2]! #[0, 0, 0, 2, 100][r (100 + 2 * k + i) 5]! (90 + 2 * k + i)), .ofNat g.1, .ofNat g.2⟩
    let t := mk c 3 cs { coin, vbal := vb, chg := some chg, fee := 2 }; let mut d := c; let mut lane := false; let mut seen : List Nat := []
    for (lo, hi) in rs do for tau in [none, some 600, some 500] do
      if let .ok (e, _) := d.press cs t t lo hi chg tau then d := e; lane := lane || coin != 0; seen := seen ++ List.range' lo (hi - lo)
    for _ in [0:1] do
      if (coin == 0 || lane) && (d.add [t]).toBool then
        ok := ok + 1; let all := cs.flatMap (·.as); let w := ((t.vs.getLast?.map (·.2.w.toNat)).getD 0 : Int)
        let loss : Int := (all.map fun | .sp y _ => if y.au == 100 then (100 : Int) else 0 | .out 100 v _ => - v.toNat | _ => 0).sum - toInt vb - (if chg == 100 then w - 2 else 0)
        let shown : Int := (((cs.zipIdx.filter (seen.contains ·.2)).flatMap (·.1.as)).map fun | .out 500 v _ => (v.toNat : Int) | _ => 0).sum + (if chg == 500 && seen.contains 2 then w - 2 else 0)
        if loss > shown + 2 then bad := bad + 1
  pure s!"host C {C} off {(toString (repr off)).replace "LedgerRules.ChainCircuits.Ck." ""}: accepted {ok}, bad {bad}"
def offs : List Ck := [.anc, .link, .cell, .new1, .newOk, .keep, .rho, .clrU, .hasU, .xe, .wmax, .capw, .fee, .rng, .g0, .g1, .path, .clr, .gapIn, .gapMk, .gapAt, .cover, .sOpen, .sHi, .sSig, .vzero, .age, .nodup]
-- arguments: seed (below 100 all checks on; 100-103 seven checks off in turn; 200-210 a lying host, from 204 with one check off), trials
def main (a : List String) : IO Unit := do
  let k := (a.getD 0 "0").toNat!; let it := (a.getD 1 "2000").toNat!
  if k ≥ 200 then IO.println (toString (host (([[], [], [], [], [.i_al_rng], [.dNet], [.sHi], [.sLo], [.dCell], [.i_msg_rng], [.dTmp]] : List (List Ck)).getD (k % 100) []) k it)) else if k < 100 then IO.println (toString (walk (k % 2 == 0) [] k it)) else for c in (offs.drop (7 * (k - 100))).take 7 do IO.println (toString (walk (c != .nodup) [c] k it))
