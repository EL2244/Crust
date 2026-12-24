import FeeChannel.HeadWitness
import FeeChannel.CheckMutants
/-! Mutants of the reader on heads (caps and passes), and random liars on fake blocks. Interpreter runs. -/
namespace LedgerRules.Safe.Demo
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.FeePay List
def ixG (X : FeePay Nat) (G tip : Nat) (l : List (Rwf Nat)) := X.indexH O kF.P G dgX 1 tip l []
def seH (n sd h : Nat) (v : SrvH Nat) (a : WalH Nat) (X := fb) (G := 1) (z := false) :=
  (X.syncH O (Po n) (HS kF) (au sd) (vr sd) G dgX (capH z) (fun x _ => z && bat? x) (fun _ => v.tip / 2 + 1) h v a).getD
    ((X.syncO O (Po n) (HS kF) (au sd) (vr sd) G dgX (capH z) (fun x _ => z && bat? x) (fun _ => v.tip / 2 + 1) v a).getD a)
/-- sessions (cursor, server), the fork test at f, a true session -/
def tryM (n sd f : Nat) (s : Sc) (l : List (Nat × SrvH Nat)) (X := fb) (G := 1) := balH (seH n sd 0 (ixG X G s.ch.length (rows s.ch))
  (X.backH O (Po n) (HS kF) (au sd) (vr sd) G f (l.foldl (fun a y => seH n sd y.1 y.2 a X G) {})) X G)
def sayH (n : Nat) (what : String) (f : Nat → List Nat) := s!"{n} heads off {f n}, on {f 0}: {what}"
def second (l l' : List (Rwf Nat)) (tip : Nat) : SrvH Nat := { ixG fb 1 tip l with cel := (ixG fb 1 tip l').cel, own := (ixG fb 1 tip l').own }
def below (n : Nat) : List Nat := Option.getD (do
  let r := mk (big s0) (py fB 30 5) 5 78; let good ← evil s0 r
  let s ← s0.run r (← evil s0 r id fun _ m => { m with fat := m.fat.map fun e => { e with tau := e.tau ^^^ 1 } }) 2
  let s ← s.send (s.ask 20 6 [] 4 79) 1
  let fake2 := rows s.ch ++ [(3, { (← (rows s.ch)[1]?).2 with memo := good.q.hd.memo })]
  let v := second fake2 fake2.reverse 4; let rs := (List.range 5).filterMap (fb.winM O kF.P (au 2) (vr 2) 1 v); let Y := fb.sysH O (Po n) (HS kF) (au 2) (vr 2)      -- Sys.round has the test too
  let a ← LightReaderBox.Sys.sync { Y with t := if n = 0 then Y.t else fun _ => 0 } (fb.askH O (Po n) (HS kF) (au 2) (vr 2) 1 v (rs.map (·.1)) [] fun _ _ => false) (fun _ => 3) (fun _ => 0) 0 4 {} (rs.flatMap (·.2)) false
  pure (balH (seH 0 2 0 (ixG fb 1 3 (rows s.ch)) (bkH kF.P 2 3 ⟨a, rs.map (·.1.2)⟩)))) [99]
def vT := ixH bsT
def onG (X : FeePay Nat) (G : Nat) (s : Sc) (lie : SrvH Nat → SrvH Nat) (n : Nat) := tryM n 2 99 s [(0, lie (ixG X G s.ch.length (rows s.ch)))] X G
def tw := twin.getD {}
def rnd (s i m : Nat) := mix 500 [s, i] % m
/-- three sessions on blocks that are fake from height f on (copies, mauled copies), with hidden list rows, denied or void reads and any allowed cursor -/
def fuzz (n sd s : Nat) : Bool := let f := rnd s 0 4 + 1
  let fake2 := bsT.take f ++ (range 3).filterMap fun i => bsT[rnd s (i + 1) 5]?.map fun b => (f + rnd s (i + 4) 2, if rnd s (i + 7) 3 = 0 then { b.2 with pairs := b.2.pairs.take 1 } else b.2)
  let ses (j : Nat) : Nat × SrvH Nat := let v := second fake2 (if rnd s (j + 10) 2 = 0 then fake2 else fake2.reverse) 6; let c := kF.P.x f * 2
    let l (w : Nat) : Lst := let y := fb.lists O kF.P 1 fake2 w; (if rnd s (20 * j + w + 20) 4 = 0 then [] else y.1, if rnd s (20 * j + w + 30) 4 = 0 then [] else y.2)
    let nf (e w : Nat) := if e * 2 < c then (if rnd s (w + j) 5 = 0 then none else vT.nf e w) else [some none, (ixG fb 1 6 fake2.reverse).nf e w, v.nf e w].getD (rnd s (w + j) 3) none
    (rnd s (j + 13) 4 * 2, { v with dig := fun w => dgX (l w), lst := fun w => some (l w), nf })
  let a := (range 3).foldl (fun a j => seH n sd (ses j).1 (ses j).2 a (z := sd == 1)) {}
  let g (a : WalH Nat) := some (seH n sd 4 vT (bkH (Po n) sd 4 a) (z := sd == 1))
  ((passes g 6 (bkH (Po n) sd f a)).map fun a => (balH a).mergeSort) == some (if sd = 1 then [2, 7, 24] else [10, 20, 30])
#eval [sayH 134 "a copy in a fake block retires the watch; the true list is read after it" fun n =>
    tryM n 2 3 taleF [(0, liarH fakeBs fakeBs.reverse fun w => if w = 2 then ((lF w).1, []) else lF w), (0, liarH fakeBs fakeBs lF)],
  sayH 135 "a fake first contact above a true thin payment" below,
  sayH 136 "the pair comes from a mauled copy at a fake height" fun n => tryM n 2 3 taleF [(0, second (bsT.take 3) ((fakeBs.drop 3).map (fun b => (3, { b.2 with pairs := [] })) ++ bsT) 4)],
  sayH 137 "the entry of another list place" (onG fb 2 taleF fun v => { v with ent := fun w _ => v.ent w 0 }),
  sayH 137 "the head of another list place" (onG fb 2 taleF fun v => { v with at0 := fun w _ => v.at0 w 1 }),
  sayH 138 "equal list rows, one entry twice" (onG (bent tw) 4 tw fun v => { v with ent := fun w _ => v.ent w 1 }),
  sayH 138 "equal prints, one head twice" (onG (bent0 taleF) 2 taleF fun v => { v with at0 := fun w _ => v.at0 w (w % 2) }),
  sayH 139 "equal list rows, another window" (onG (bent tw) 1 tw fun v => { v with ent := fun _ => v.ent 1 }),
  sayH 139 "equal prints, another window" (onG (bent0 taleF) 1 taleF fun v => { v with at0 := fun _ => v.at0 1 }),
  sayH 140 "a true head under another word" (onG fb 1 taleF fun v => { v with nf := fun e _ => some (bsT[2 * e + 1]?.map fun b => ((filed kF.P b).headD 0, fb.hed O b)) }),
  sayH 141 "absence under the hist of a fake header" fun n => tryM n 1 2 taleF [(2, { vT with nf := fun _ _ => some none })],
  sayH 142 "an owed session learns a note below the cursor" fun n => tryM n 1 4 taleF [(2, { vT with lst := fun _ => some ([], []) }), (0, { vT with nf := fun _ _ => none })],
  s!"lazy batons, one pass {balH a2}, passes {(passes (fun a => goH kF.P 1 true 2 vT (bkH kF.P 1 4 a)) 5 {}).map balH}",
  s!"random liars, wrong ends of 2 x 120 with slot 0, 134, 136, 141, 142 off: {[0, 134, 136, 141, 142].map fun n => ([1, 2].map fun sd => ((range 120).filter (!fuzz n sd ·)).length)}"].forM IO.println
end LedgerRules.Safe.Demo
