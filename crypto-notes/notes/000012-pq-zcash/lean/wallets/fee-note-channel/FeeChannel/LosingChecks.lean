import FeeChannel.HeadMutants
/-! The devices and readers with one check off lose, checked by the kernel: the weak device passes a plan that Check refuses, the node mines it, and a note is lost. -/
namespace LedgerRules.Safe.Demo
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.FeePay List
set_option maxRecDepth 100000
def loses (n : Nat) (x : Option (Sc × FeePay.Ask Nat × Plan Nat)) (loss : Sc → Bool) (next : Sc → Plan Nat → Option Sc := fun s _ => some s) : Bool :=
  (x.bind fun (s, r, p) => ((s.run r p 1).bind (next · p)).map (r, p, ·)).any fun (r, p, t) => dev n r p && !dev 0 r p && !strict r p && bareOk kF t.toScn && loss t
def s1Chain : List (Blk Nat) := eval% (s1 5).ch
theorem s1_pinned : s1 5 = Sc.pin s1Chain (some (s1 5)) := Option.some.inj (Sc.pin_eq (by decide +kernel))
def twinChain : List (Blk Nat) := eval% tw.ch
theorem twin_pinned : twin = some (Sc.pin twinChain twin) := Sc.pin_eq (by decide +kernel)
theorem device0 : (loses 103 (one s0 (mk (big s0) (py fB 30 0) 5 78) (outTo ({ · with pk := fM.pk }))) (noB 30)) = true := by decide +kernel
theorem device1 : (loses 104 (one s0 (mk (big s0) (py fB 30 0 (.inl fM)) 5 78)) (noB 30)) = true := by decide +kernel
theorem device2 : (loses 106 (one s0 (mk (big s0) (py fB 30 0) 5 78) id fun _ m => { m with fat := m.fat.map fun e => { e with tau := e.tau ^^^ 1 } }) (noB 30)) = true := by decide +kernel
theorem device3 : (loses 107 (one (s1 5) ((s1 5).ask 20 6 [] 4 79) id fun _ m => { m with bx := (m.bx.1 ^^^ 1, m.bx.2) }) (noB 20)) = true := by rw [s1_pinned]; decide +kernel
theorem device4 : (loses 107 (one (s1 5) ((s1 5).ask 20 6 [] 4 79) id fun _ m => { m with p := m.p ^^^ 1 }) (noB 20)) = true := by rw [s1_pinned]; decide +kernel
theorem device5 : (loses 108 late (noB 20)) = true := by decide +kernel
theorem device6 : (loses 109 (do
    let (s, p) ← byM (mDeposit [] 0) (feeTo (b0 0 0).2); one s (mk (b0 (p.q.hd.A O) 9 :: big s) (py fB 20 0 (.inr (ev0 p))) 4 79)) (noB 20)) = true := by decide +kernel
theorem device7 : (loses 110 (do
    let r := mk (big s0) (py fM 30 0) 5 78; let p ← evil s0 r; let s ← s0.run r p 1
    one s (mk (s.held.filter (·.2.v == 4) ++ big s) (py fB 20 0 (.inr (ev0 p))) 4 79)) (noB 20)) = true := by decide +kernel
theorem device8 : (loses 111 (do
    let (s, p) ← byM (mDeposit [py fM 9 0] 9) (outTo fun n => (b0 n.psi 9).2); let n ← (p.q.acts false).find? (·.v == 9)
    one s (mk (b0 n.psi 9 :: big s) (py fB 20 0 (.inr { ev0 p with os := [owOf (val O) (au 1) (ev0 p).bl] })) 4 79)) (noB 20)) = true := by decide +kernel
theorem device9 : (loses 112 (one s0 (mk (big s0) (py fB 30 0) 5 78) (feeTo ⟨fM.pk, 0, 1, 0⟩)) (fun s => !(vals s.held).contains 4)) = true := by decide +kernel
theorem device10 : (loses 112 (one s0 (mk (big s0) (py fM 30 0) 5 78) (feeTo (b0 0 0).2)) (noB 20) fun s p => do
    let r := mk (b0 (p.q.hd.A O) 4 :: big s) (py fB 20 0 (.inr (ev0 p))) 4 79; let y ← evil s r; guard (dev 0 r y && strict r y); s.run r y 1) = true := by decide +kernel
theorem device11 : (loses 114 (do
    let (s, p) ← byM (mDeposit [py fM 9 0] 9) (outTo ({ · with pk := gift.pk O kF.P })); let n ← (p.q.acts false).find? (·.v == 9)
    let s ← s.send (mk [(gift, n)] (py fB 3 5) 5 81) 1; let q := (← s.lg.head?).1; let b ← (rows s.ch).getLast?
    let g ← (fb.outgoing O kF.P (fb.ovk O (vr 1)) b.2).head?; let e ← fb.evid O kF.P (HS kF) (au 1) (vr 1) [(gift, n)] b.2 g
    one s (mk (s.held.filter (fun y => y.2.psi == q.hd.A O) ++ big s) (py fB 20 6 (.inr e)) 55 79) ({ · with cap := 5 }))
    (fun s => (vals s.held).contains 54 && !(light s).contains 54)) = true := by decide +kernel
theorem device12 : (loses 115 (one {} depositAsk id fun _ m => { m with fat := [] })
    (fun s => (vals s.held).contains 90 && !(light s).contains 90)) = true := by decide +kernel
theorem device13 : (loses 119 (do
    let s ← s0.send (s0.ask 30 5 [] 15 78) 2; let r := s.ask 10 6 [] 3 79
    one s (mk (r.ins.take 1) (← r.to.head?) 3 79) fun d => { d with hd.n := 2, acts := d.acts.set 1 none }) (noB 10)) = true := by decide +kernel
theorem device14 : (loses 122 (let r := (s1 5).ask 20 6 [] 4 79; one (s1 5) { r with ins := r.ins.reverse }) (noB 20)) = true := by decide +kernel
/-- Control: a long and a short payment, unedited, pass Check, are mined, and reach the payee. -/
theorem device_keeps : [(one s0 (mk (big s0) (py fB 30 0) 5 78), 30), (one (s1 5) ((s1 5).ask 20 6 [] 4 79), 20)].all (fun x => x.1.any fun (s, r, p) =>
    dev 0 r p && strict r p && (s.run r p 1).any fun t => bareOk kF t.toScn && !noB x.2 t) = true := by rw [s1_pinned]; decide +kernel
/-- readers on whole blocks and in key mode, on a chain that the node accepts: (check off, check on) -/
def reads (n : Nat) (s : Option Sc) (f : Nat → Sc → List Nat := gotV) := (s.filter (bareOk kF ·.toScn)).map fun s => (f n s, f 0 s)
theorem reader116 : (reads 116 ((byM (mDeposit [py fB 9 0] 9) (outTo ({ · with pk := fM.pk }))).map (·.1))).map (fun r => (r.1.length, r.2)) = some (1, []) := by decide +kernel
theorem reader117 : reads 117 ((byM (mDeposit [py fB 9 0] 9) id fun _ m => { m with fat := m.fat.map ({ · with tau := 0 }) }).map (·.1)) = some ([9], []) := by decide +kernel
theorem reader120 : reads 120 (late.bind fun (s, r, p) => s.run r p 1) = some ([30, 20], [30]) := by decide +kernel
theorem reader123 : reads 123 (some taleF) (lied 2 fun v => { v with ent := fun w _ => v.ent w 0 }) = some ([], [30, 20, 10]) := by rw [taleF_eq]; decide +kernel
theorem reader124 : reads 124 twin (lied 4 (fun v => { v with ent := fun w _ => v.ent w 1 }) bent) = some ([30], [30, 20]) := by rw [twin_pinned]; decide +kernel
theorem reader125 : reads 125 twin (lied 1 (fun v => { v with ent := fun _ => v.ent 1 }) bent) = some ([30], [30, 20]) := by rw [twin_pinned]; decide +kernel
theorem reader126 : reads 126 (some taleF) (lied 2 fun v => { v with nf := fun _ _ => some ((rows taleF.ch).getLast?) }) = some ([20, 10], [30, 20, 10]) := by rw [taleF_eq]; decide +kernel
theorem reader127 : reads 127 (some taleF) (lied 2 fun v => { v with lst := fun _ => some [] }) = some ([], [30, 20, 10]) := by rw [taleF_eq]; decide +kernel
theorem reader128 : reads 128 (some taleF) (lied 2 (fun v => { v with ent := fun w i => (v.ent w i).map maul }) (h := 1)) = some ([], [30, 20, 10]) := by rw [taleF_eq]; decide +kernel
/-- readers on heads: (check off, check on) -/
def both (f : Nat → List Nat) (n : Nat) := (f n, f 0)
theorem heads134 : both (fun n => tryM n 2 3 taleF [(0, liarH fakeBs fakeBs.reverse fun w => if w = 2 then ((lF w).1, []) else lF w), (0, liarH fakeBs fakeBs lF)]) 134 = ([30], [30, 20, 10]) := by tale_decide [lF, fakeBs, bsT]
theorem heads135 : both below 135 = ([20], []) := by decide +kernel
theorem heads136 : both (fun n => tryM n 2 3 taleF [(0, second (bsT.take 3) ((fakeBs.drop 3).map (fun b => (3, { b.2 with pairs := [] })) ++ bsT) 4)]) 136 = ([30], [30, 20, 10]) := by tale_decide [fakeBs, bsT]
theorem heads137 : both (onG fb 2 taleF fun v => { v with at0 := fun w _ => v.at0 w 1 }) 137 = ([30], [30, 20, 10]) := by rw [taleF_eq]; decide +kernel
theorem heads138 : both (onG (bent0 taleF) 2 taleF fun v => { v with at0 := fun w _ => v.at0 w (w % 2) }) 138 = ([30], [30, 20, 10]) := by rw [taleF_eq]; decide +kernel
theorem heads139 : both (onG (bent0 taleF) 1 taleF fun v => { v with at0 := fun _ => v.at0 1 }) 139 = ([30], [30, 20, 10]) := by rw [taleF_eq]; decide +kernel
theorem heads140 : both (onG fb 1 taleF fun v => { v with nf := fun e _ => some (bsT[2 * e + 1]?.map fun b => ((filed kF.P b).headD 0, fb.hed O b)) }) 140 = ([10], [30, 20, 10]) := by tale_decide [bsT]
theorem heads141 : both (fun n => tryM n 1 2 taleF [(2, { vT with nf := fun _ _ => some none })]) 141 = ([90, 7], [7, 24, 2]) := by tale_decide [vT, bsT]
theorem heads142 : both (fun n => tryM n 1 4 taleF [(2, { vT with lst := fun _ => some ([], []) }), (0, { vT with nf := fun _ _ => none })]) 142 = ([90, 7], [7, 24, 2]) := by tale_decide [vT, bsT]
/-- one pass is not enough when own channel notes are tried on own heads alone -/
theorem one_pass : balH a2 = [7, 3, 24] ∧ (passes (fun a => goH kF.P 1 true 2 vT (bkH kF.P 1 4 a)) 5 {}).map balH = some [7, 24, 2] := by tale_decide [a2, a1, vT, bsT]
/-- The counter of syncH can bind: on a server that names tip 0 and serves higher rows it gives none, while the session ends. StoredH covers that session. -/
theorem counter_binds : let s : SrvH Nat := { vT with tip := 0 }
    goH kF.P 1 false 0 s {} = none ∧ ∃ a, fb.SyncH O kF.P (HS kF) (au 1) (vr 1) 1 dgX (capH false) (fun x _ => false && bat? x) (fun _ => 3) 0 s {} a := by
  intro s
  have k : (((range' 0 (s.tip / 1 + 1 - 0)).mapM (fb.winM O kF.P (au 1) (vr 1) 1 s)).any fun rs => ((fb.sysH O kF.P (HS kF) (au 1) (vr 1)).sync
    (fb.askH O kF.P (HS kF) (au 1) (vr 1) 1 s (rs.map (·.1)) [] fun x _ => false && bat? x) (fun _ => 3) (fun x => if x.rx then 0 * 1 else min 0 (capH false x)) 0 9 {}
    (rs.flatMap (·.2) ++ []) false).isSome) = true := by unfold s; tale_decide [vT, bsT]
  obtain ⟨rs, e, k⟩ := (Option.any_eq_true ..).1 k
  obtain ⟨v, k⟩ := Option.isSome_iff_exists.1 k
  exact ⟨Option.isNone_iff_eq_none.1 (by unfold s; tale_decide [vT, bsT]), _, rs, e, v, LightReaderBox.Sys.Sync.iff.2 ⟨9, k⟩, rfl⟩
end LedgerRules.Safe.Demo
#print axioms LedgerRules.Safe.Demo.device6
#print axioms LedgerRules.Safe.Demo.heads142
