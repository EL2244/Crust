import LedgerRules.ExampleData
import LedgerRules.LiveLaw
import SharedAccounts.RosterRestore
/-! Scenes on the node and wallet code: toy hash mix on numbers, r = 3, d = 2. Seeds 11, 12 honest; 13, 14, 15 and the payer's keys are the adversary's. -/
namespace LedgerRules.Safe.SetupScenes
open LedgerRules.ChainCircuits LedgerRules.Safe.Demo List
abbrev kk := kitN mix false
abbrev o := kk.o
abbrev HS := hGap P0 false 4
def NS : Slot o P0 HS := .plain (hGap_sound o false P0_ok 4 kk.ord kk.num nofun) rfl
abbrev Au := quorum 3 2
def FF : Fam o P0 HS := .const Au NS P0_ok
def KL (s : Nat) : Nat × Nat := (o.H 0 [s], o.H DomainTagNumber.kw [s])
/-- the label of name 70 and hosts' word 69; low byte alg -/
def lab : Nat := eval% o.H DomainTagNumber.acc [0, 8, 70, 69] / 256 * 256 + 1
def xm : Mask Nat := ⟨Nat.xor, id, (·.drop 1)⟩
def chkO (avk vr : Nat) (q : SReq Nat) : Option (List (ChainCircuits.Shown Nat)) :=
  some ((q.paid o P0).map fun y => ⟨y.pk, 0, false, (range 4).any fun j => y.pk == (pakV o avk vr j).pk o P0⟩)
structure Sc where
  ch : List (Blk Nat)
  X : Tb Nat
  bad : List Nat
  js : List (Nat × Jn Nat)          -- joins pressed by honest seeds
  Lf : List (Fp Nat × List (Nat × Nat))
  Lg : List (Pr Nat × List (Nat × Nat))
  x : Card Nat
  (en vf mk0 pk X0 : Nat)
  e : U
  pt : Path Nat Bool
  L : List Nat
  y : Body Nat × Nat × Nat          -- the payment
  n : Note Nat                      -- the note paid
  w : Op Nat                        -- the roster shown
  sds : List Nat
def plan (ch : List (Blk Nat)) (ks : Nat → PK Nat) (q : Req (Note Nat) Nat) : Option (Plan Nat) := do
  let d ← draft o P0 (fun _ => true) (ks ·.2) (P0.x ch.length) q 77
  d.close o P0 Au .ofNat (range d.acts.length)
def prv (ch : List (Blk Nat)) (ks : Nat → PK Nat) (p : Plan Nat) (sig : List (Row Nat U Bool)) : Option (Pack Nat × Tb Nat) := do
  let r ← ChainCircuits.prove o P0 HS (arch o P0 HS ch) (ks · |>.nk) p sig 1 ch.length
  pure (r.1, r.2.filterMap fun | .own f w => some (f, w) | _ => none)
def dev (off : Nat) : Par := { P0 with off := (· == .slot off) }
def hot (j : Nat) : PK Nat := pak o Au 1 j
/-- off: the check deleted (223 the host's test, 221 the comparison); a: the attack (0 none) -/
def scene (off a : Nat) : Option Sc := do
  let P := dev off
  let sds := if a = 151 then [15, 14, 13] else if a = 143 then [11, 14, 13] else if a = 145 then [11, 11, 13] else [11, 12, 13]
  let J : Jn Nat := ⟨lab, if a = 9 then o.H DomainTagNumber.acc [0, 7, 71, 72, 81, 82, 83] else if a = 10 then 0 else 6, if a = 144 then 4 else if a = 146 then 3 else 2, 0, sds.map (leafOf o KL · lab), sds.map fun s => partOf o (findKey o s) (nu o lab), 0, 0, 0, 0⟩
  let kF := pakV o (J.pak o P 2).au (J.vf o P)
  let p0 ← plan [] hot (pay kk [] [((kF 0).pk o P0, 10), ((kF 1).pk o P0, 11), ((hot 1).pk o P0, 60), ((hot 2).pk o P0, 9)] (-100) 10 ((hot 0).pk o P0) 2)
  let r0 ← prv [] hot p0 (Au.sign o p0.tmp p0.tmp)
  let on (i : Nat) := p0.dr.outs[i]?.map fun n => { J with b := (kF i).bl, nk := (kF i).nk, rcm := n.rcm, psi := n.psi }
  let Js ← on (if a = 148 then 1 else 0)      -- sealed
  let Jw := { ← on 0 with t := if a = 146 then 2 else J.t }      -- shown
  let hon := if a = 151 then [] else if a = 145 then [(11, 0), (11, 1)] else [(11, 0), (12, 1)]
  let sit (J : Jn Nat) : Option (List (Nat × Jn Nat)) := let l := hon.map fun h => (h.1, { J with p := h.2 })
    -- comparison of the words drawn; then each presses, and a refusal is silent
    if off == 221 || l.all (fun h => l.all fun g => h.2.word o P KL 2 h.1 == g.2.word o P KL 2 g.1) then some (l.filter fun h => (join o P KL 3 2 h.1 h.2).isSome) else none
  let J2 ← on 1
  let js := (← sit Js) ++ (← sit Jw) ++ (← if a = 7 then sit J2 else some [])
  let tag (J : Jn Nat) (i s : Nat) := let J := { J with p := i }; if 13 ≤ s || js.contains (s, J) then (J.card o P KL 2 s).tag o 2 s else 0
  let u := Js.op o P 2 (sds.zipIdx.map fun s => tag Js s.2 s.1); let kA := pakV o (u.avk o 2) (u.vr o)
  let c1 := [[r0.1]]
  let p1 ← plan c1 kF (pay kk [(0, ← p0.dr.outs[0]?)] [(if a = 150 then (hot 3).pk o P0 else (kA 1).pk o P0, 6)] 0 4 ((kA 0).pk o P0) 0)
  let sl := sealOf o xm (p1.q.hd.As.getLastD 0) u J.cs
  let p1 := p1.withMemo (42 :: if a = 147 ∨ a = 1147 then sl.set 8 99 else if a = 149 then sl.set 10 99 else sl)
  let ps := if a = 147 then [0, 2] else [0, 1, 2]
  let Lf ← ((ps.map (sds.getD · 0)).filter (· < 13)).mapM fun s => (pressFd o P KL 2 s xm chkO p1.q (kF 0).bl (kF 0).nk).map ((⟨1, s, p1.q, (kF 0).bl, (kF 0).nk⟩ : Fp Nat), ·)
  let r1 ← prv c1 kF p1 (rowsL o 3 2 (.ofNat ps.length) J.lv (o.H DomainTagNumber.hv [u.vf]) (fun i => myLeaf o KL (sds.getD i 0) lab) ps)
  let n3 ← p0.dr.outs[3]?; let n0 ← p0.dr.outs[0]?
  let r1 ← if a = 152 then (plan c1 hot (pay kk [(2, n3)] [] 0 9 ((hot 0).pk o P0) 0)).bind (prv c1 hot · (Au.sign o 1 1)) else some r1
  let c2 := (if a = 223 then [] else [r1.1]) :: c1
  -- 7: a second founding on the same label and name; 8: a member posts a false seal under the same first word
  let u2 := if a = 7 then J2.op o P 2 (sds.zipIdx.map fun s => tag J2 s.2 s.1) else { u with lv := u.lv.set 1 (leafOf o KL 14 lab) }
  let k2 := if a = 7 then kF else hot; let n1 ← p0.dr.outs[1]?
  let p2 ← plan c2 k2 (if a = 7 then pay kk [(1, n1)] [] 0 11 ((pakV o (u2.avk o 2) (u2.vr o) 0).pk o P0) 0 else pay kk [(2, n3)] [] 0 9 ((hot 0).pk o P0) 0)
  let p2 := p2.withMemo (42 :: sealOf o xm (p2.q.hd.As.getLastD 0) u2 J.cs)
  let Lf := Lf ++ (← (if a = 7 then [11, 12] else []).mapM fun s => (pressFd o P KL 2 s xm chkO p2.q (kF 1).bl (kF 1).nk).map ((⟨2, s, p2.q, (kF 1).bl, (kF 1).nk⟩ : Fp Nat), ·))
  let r2 ← if a = 7 ∨ a = 8 then prv c2 k2 p2 (if a = 8 then Au.sign o 1 1 else rowsL o 3 2 3 J.lv (o.H DomainTagNumber.hv [u.vf]) (fun i => myLeaf o KL (sds.getD i 0) lab) ps) else some ([], [])
  let c3 := [r2.1].filter (· != []) :: if a = 222 then [] :: c1 else c2      -- 222: a fork drops F
  let w := Jw.op o P 2 []; let x := w.card o KL 2 11; let en := tag Jw 0 11
  let mk0 := if a = 152 then (hot 2).mkk o P0 n3 else (kF 0).mkk o P0 n0
  let pt := ((arch o P0 HS c2).find o P0 2 (HS.Nf (val o) mk0 0)).getD (noPath o P0)
  let sh ← shw o P HS 2 11 x en 3 w.vf mk0 0 pt
  let p3 ← plan c3 hot (pay kk [(1, ← p0.dr.outs[2]?)] [(sh.1, 50)] 0 10 ((hot 0).pk o P0) 0)
  let r3 ← prv c3 hot p3 (Au.sign o 1 1)
  let L := (chunks 2 2 ((leaves o P0 c3).map (root o DomainTagNumber.nd P0.dI))).map (root o DomainTagNumber.nd 1)
  let y ← r3.1.head?
  guard (off == 223 || hostOk o P0 sh.2 ((wbOf o P0 (lk r3.2) y.1 y.2.2 3 0).vw 0).rt L 1 1)
  pure ⟨[r3.1] :: c3, r0.2 ++ r1.2 ++ r2.2 ++ r3.2, [o.H DomainTagNumber.key [p0.tmp], o.H DomainTagNumber.key [1]] ++ [13, 14, 15].map fun s => (myLeaf o KL s lab).1, js, Lf, [],
    x, en, w.vf, mk0, sh.1, sh.2, 0, pt, L, y, ← p3.dr.outs[0]?, w, sds⟩
def Sc.ver (s : Sc) (y : Nat × Nat) : Bool := s.bad.contains y.1 || s.Lg.any (·.2.contains y) || s.Lf.any (·.2.contains y)
instance (ch : List (Blk Nat)) : Decidable (OneUse ch) := inferInstanceAs (Decidable (Pairwise _ _))
/-- The node takes the chain; every fact has a witness whose signatures were logged or are under the adversary's keys -/
def Sc.valid (s : Sc) : Bool := (runCh kk HS s.ch).isSome && decide (OneUse s.ch) && s.X.all (fun y => (R o P0 HS Au y.1 y.2).any (·.all s.ver)) &&
  s.ch.all fun b => b.flatten.all fun y => (y.1.facts o P0 y.2.2).all ((s.X.map (·.1)).contains ·)
/-- RESTORE: seeds 11, 12 and the bodies give cards, tags and rows; both press a sweep of the paid note (its delivery is by the memo) -/
def Sc.sweep (s : Sc) : Option Sc := (s.ch.flatMap (·.flatten)).findSome? fun b => do
  let us ← [11, 12].mapM fun d => (opn o 2 xm (findKey o d) b.1.toHd).map (d, ·)
  let u := (← us.head?).2; let kA := pakV o (u.avk o 2) (u.vr o)
  let p ← plan s.ch kA (pay kk [(3, s.n)] [((hot 4).pk o P0, 45)] 0 5 ((kA 0).pk o P0) 0)
  let Lg ← us.mapM fun v => let c := v.2.card o KL 2 v.1
    (press o P0 2 v.1 chkO c (v.2.tag o) none p.q).map fun g => ((⟨4, v.1, c, v.2.tag o, p.q⟩ : Pr Nat), g.2.2)
  let r ← prv s.ch kA p (rowsL o 3 2 u.t u.lv (o.H DomainTagNumber.hv [u.vr o]) (fun i => myLeaf o KL (((us.find? (·.2.p == i)).map (·.1)).getD 0) u.label) (us.map (·.2.p)))
  (some { s with ch := [r.1] :: s.ch, X := s.X ++ r.2, Lg }).filter Sc.valid
/-- the note is taken with rows at places ps, after one press of seed 11 at most -/
def Sc.take (s : Sc) (ps : List Nat) (one : Bool) : Bool := Option.isSome do
  let kA := pakV o (s.w.avk o 2) (s.w.vr o)
  let p ← plan s.ch kA (pay kk [(3, s.n)] [((hot 4).pk o P0, 45)] 0 5 ((kA 0).pk o P0) 0)
  let Lg := ((press o P0 2 11 chkO s.x s.en none p.q).filter fun _ => one).toList.map fun g => ((⟨4, 11, s.x, s.en, p.q⟩ : Pr Nat), g.2.2)
  let r ← prv s.ch kA p (rowsL o 3 2 s.w.t s.w.lv (o.H DomainTagNumber.hv [s.w.vr o]) (fun i => myLeaf o KL (s.sds.getD i 0) lab) ps)
  (some { s with ch := [r.1] :: s.ch, X := s.X ++ r.2, Lg }).filter Sc.valid
/-- 0 refused before a payment is mined; 1 paid and swept by the honest pair; 2 paid and LOST to them -/
def out (off a : Nat) : Nat := match (scene off a).filter Sc.valid with | none => 0 | some s => if s.sweep.isSome then 1 else 2
end LedgerRules.Safe.SetupScenes
