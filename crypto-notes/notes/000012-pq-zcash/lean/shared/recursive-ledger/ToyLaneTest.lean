import LedgerRules.Press
import LedgerRules.CoreGame
/-! The node with the toy lane on bytes: a deposit by cell, a mint, a lane output; each duty refused; bytes that are not the block. -/
open LedgerRules LedgerRules.ChainCircuits
def why : Except Ck α → String | .ok _ => "ok" | .error e => toString (repr e)
def laneTest (off : Option Ck) : List (String × String) := Option.getD (do
  let P : Par := { lgE := 2, L := 0, lag := 1, off := (off == some ·) }; let o := opsB 1 (P.chid 1); let Hs := hGap P false 12
  let w (i : Nat) := o.H 97 [o.num i]; let k := pak o box (w 0) 0; let pk := k.pk o P; let R := readsGap o
  let mk (ch : List (Blk W4)) q z (x : R.Sec) := do
    let p ← build o P box (·.a) (fun _ => true) (fun _ => k) 0 q z [] (R.dig x)
    pure ((← prove o P Hs (arch o P Hs ch) (fun _ => k.nk) p [] 1 ch.length).1, p.outs)
  let x0 : R.Sec := (70, [7], [], [(w 1, 9)]); let x1 : R.Sec := (0, [], [(w 2, 59)], []); let y : R.Sec := (5, [8], [], [(w 3, 5)])
  let (k0, ns) ← mk [] ⟨[], [(pk, 60, w 4)], -61, 1, w 5, [], ⟨7, 0⟩⟩ (w 6) x0
  let m0 ← (Pack.ids o P k0).head?; let Lb := lane1 o P R (fun i m => (i, m) == (7, m0) || (i, m) == (8, R.dig y) || i == 0) (fun i => if i == 7 then 70 else if i == 8 then 5 else 0) (fun _ => 2) (laneW o)
  let go (s : St W4 (Hs.S W4) × Lb.S) (k : List (Pack W4)) (ms : List Mint) (a : List (Option R.Sec)) (b : List R.Sec) (f : Bytes × Bytes → Bytes × Bytes := id) :=
    let l := k.map (·, [1]); let lb := lbC.enc (a, b); let z := f (lb, printBlk P l ms)
    let s' := (apply o P Hs s.1 k (ms.map (mintCm o))).toOption.getD s.1
    checkNode P o Hs {} Lb (fun _ _ => true) s (header P o s' l ms, laneW o lb) z.1 z.2
  let v (r : Except (Option Rej) ((St W4 (Hs.S W4) × Lb.S) × Blk W4 × List Mint)) := match r with | .ok _ => "ok" | .error e => toString (repr e)
  let s0 := (genesis o P Hs, Lb.init); let ms := R.mints m0 0 x0 ++ R.mints (R.dig y) 0 y
  let (s1, _) ← (go s0 [k0] ms [x0] [y]).toOption
  let a1 := (Arch.init o P Hs).push o P Hs [k0] (ms.map (mintCm o))
  let p ← build o P box (·.a) (fun _ => true) (fun _ => k) 0 ⟨[((0, 0), ← ns.head?)], [], 59, 1, w 5, [], {}⟩ (w 7) [] (R.dig x1)
  let (k1, _) ← prove o P Hs a1 (fun _ => k.nk) p [] 1 1
  let (k2, _) ← prove o P Hs a1 (fun _ => k.nk) (p.withMemo [] .z) [] 1 1; let cb (v : U) : R.Sec := (v, [], [], [(w 9, v)])
  let big : R.Sec := (5, [8], [], [(w 3, 6)]); let thief : R.Sec := (0, [], [(w 9, 59)], [])
  let dg (s : List Nat × List Nat × Int) := o.H DomainTagNumber.ln (o.num 2 :: o.num s.2.2 :: o.num s.1.length :: (s.1 ++ s.2.1).map fun i : Nat => o.num i)
  let Ls := Lb.sealed P (fun x => (x.drop 32, .ofNat (Codec.ofLE (x.take 32)))) dg
  let sl (s : List Nat × List Nat × Int) := why (Ls.block s0.2 0 (w4.enc (dg s) ++ lbC.enc ([some x0], [y])) (Blk.heads o P [k0]) ms)
  let (cd, en) ← enrol1 o P (fun s => (s, s)) 1 (w 0) 0; let kc := pakV o (cd.avk o 1 (w 0)) (cd.view o (w 0)) 0
  let pn (pub : Int) (coin : Nat) (l : W4) (x : Option R.Sec) := match (build o P box (·.a) (fun _ => true) (fun _ => kc) 0
      ⟨[((0, 0), ⟨kc.pk o P, w 1, w 2, 60⟩)], [], pub, (60 - pub).toNat, w 5, [], ⟨coin, 0⟩⟩ (w 7) [] l).bind fun p => pressL o P 1 (w 0) { R with dig := fun x => if x.1 == 99 then .z else R.dig x } (chkEmpty o P) cd en none true p.q x with
    | none => "refused" | some ((_, some (_, s)), m) => if s == 99 then "ok" else s!"surplus {s}, lane signs {m.isSome}" | _ => "ok"
  pure [("press withdrawal", pn 59 0 (R.dig x1) x1), ("press, other section", pn 59 0 (R.dig x1) thief), ("press, section hidden", pn 59 0 (R.dig x1) none),
    ("press, input to the miner", pn 0 8 (R.dig (5, [8], [], [])) (some (5, [8], [], []))), ("press plain", pn 0 0 .z none), ("press, digest 0", pn 0 0 .z (some (99, [], [], []))), ("sealed", sl s1.2), ("sealed on a false counter", sl (s1.2.1, s1.2.2.1, 0)), ("deposit, mints", v (go s0 [k0] ms [x0] [y])), ("withdrawal", v (go s1 [k1] [] [x1] [])),
    ("undo", toString ((show List Nat × List Nat × Int from Lb.undo s1.2 (Lb.mark s0.2)) == ([], [], 0))),
    ("mint under another key", v (go s0 [k0] (ms.map fun m => (m.1, w 9, m.2.2)) [x0] [y])), ("mint left out", v (go s0 [k0] (ms.take 1) [x0] [y])),
    ("mint from nothing", v (go s1 [] [(3, w 9, 1)] [] [])), ("withdrawal redirected", v (go s1 [k1] [] [thief] [])), ("section dropped", v (go s1 [k1] [] [none] [])),
    ("input twice", v (go s1 [] (R.mints (R.dig y) 0 y) [] [y])), ("mint over the input", v (go s0 [] (R.mints (R.dig big) 0 big) [] [big])),
    ("input not signed", v (go s0 [] [] [] [(5, [8], [(w 9, 5)], [])])),
    ("coinbase", v (go s1 [k1] (R.mints (R.dig (cb 3)) 0 (cb 3)) [x1] [cb 3])), ("coinbase too large", v (go s1 [k1] (R.mints (R.dig (cb 4)) 0 (cb 4)) [x1] [cb 4])),
    ("id 0", v (go s0 [] [] [] [(0, [0], [], [])])), ("withdrawal with no section", v (go s1 [k2] [] [none] [])),
    ("relay adds a mint", v (go s1 [k1] [] [x1] [] fun z => (z.1, printBlk P [(k1, [1])] [(3, w 9, 1)]))),
    ("relay edits lane bytes", v (go s1 [k1] [] [x1] [] fun z => (z.1 ++ [0], z.2))), ("relay cuts the block", v (go s1 [k1] [] [x1] [] fun z => (z.1, z.2.dropLast)))]) []
def main : IO Unit := do
  let b := laneTest none
  IO.println s!"lane: {b}"
  for c in [Ck.slot 2, .slot 3, .slot 4, .slot 6, .slot 7, .lnOnce, .slot 73, .slot 76] do IO.println s!"off {repr c}: now accepted {((laneTest c).filter fun y => y.2 == "ok" && !b.contains y).map (·.1)}"
