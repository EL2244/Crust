import TowerProofs.LaneVerifierSpec
/-! The top verifier (fingerprint, no mask) as a generator. f.cls 12 = 0; c12 = the first slot that lies in a row; 2^lb slots a batch; statement = the list filled with zeros, 2 words an item. -/
namespace TowerProofs.ReferenceVerifier.Fmt
variable (f : Fmt)
/-- coins drawn in the order h, sub, E, read in the order sub, E, h -/
def rot (n : Nat) (r : LV) : LV := (r.take n).drop 6 ++ (r.take n).take 6 ++ r.drop n
def plainT : Nat → LV → Tm → G (List Cl)
  | 0, _, _ => pure []
  | l + 1, c, v => do
    let NT := lg f.neu + f.gg; let NI := 9 + NT
    let s ← rep (fun i s => do let m ← rcv 2; let x ← f.ch 1; pure (s.1 ++ [x], dot [(g c i, g m 0 + g m 1), (x, g m 0), (fr x 1, g m 1)] s.2)) (NI + 13) 0 ([], v)
    let m ← rcv 3; ck [(g m 0, g m 1)] (g m 2 + s.2); let al ← f.ch 2; let rho := rot NI s.1
    let F := fun a b => [eqt (sl rho (NI + 7) 6), [1], eqt (sl rho NI 7), a, b, pw al 4, [1], [1]]; let eu := eqt (sl rho 3 (NT - f.gg)) f.neu; let lo := sl rho (3 + NT) 6
    let v := dot [(al, g m 0), (fr al 1, g m 1)] (g m 2) + tabT (7 + l) (F [1] (f.cfv l eu (eqt lo))); let e := fun v => f.fin l v (F [] []) (sl rho (3 + NT - f.gg) f.gg) eu (lo ++ rho.take 3)
    if l = 0 then (fun c => [c]) <$> e v else do
      let vw ← rcv 1; let q ← f.rounds 13 (g vw 0); let wv ← rcv 1; ck [(tabT (3 + l) (F (eqt (q.1.drop 7)) (eqt (q.1.take 7))), g wv 0)] q.2
      let c ← e (v + g vw 0); (· ++ [c]) <$> plainT l (s.1.take NI ++ q.1) (g wv 0)
def prT (F : Nat → Tm) : Nat → Nat → Tm
  | 0, i => F i
  | k + 1, i => prT F k i * prT F k (i + 2 ^ k)
def ptree : Nat → LV → Tm → G (LV × Tm)
  | 0, c, v => pure (c, v)
  | k + 1, c, v => do
    let s ← rep (fun i s => do let m ← rcv 2; let x ← f.ch 1; pure (s.1 ++ [x], dot [(g c i, g m 0 + g m 1), (x, g m 0), (fr x 1, g m 1)] s.2)) c.length 0 ([], v)
    let m ← rcv 2; ck [(g m 0, g m 1)] s.2; let t ← f.ch 0; ptree k (s.1 ++ [t]) (dot [(t, g m 0 + g m 1)] (g m 0))
def tailT (v : Tm) (rp : LV) (om : LV → Tm) : G Cl := do
  let n := f.sp; let c ← f.cubs n v; let rho := c.1; let m ← rcv 4; ck [(om rho, dot [(g m 0, g m 1)] (g m 2))] c.2
  let s := eqt (← f.coins 1 2); let r ← f.rounds (10 + lg f.nu) (ip s m); let rc := r.1; let eu := eqt (sl rc 9 (lg f.nu)) f.nu; let e6 := eqt (rc.take 6); let rs := g rc (9 + lg f.nu); let e := eqt (sl rc 6 3)
  let e7 := (R (8 * f.nu - 7)).map fun i => g eu (i / 8) * g e (i % 8)
  pure ⟨r.2, [eqt (sl rho (n - 6) 6), eqt (sl rho (n - 12) 6), eqt (rho.take (n - 12)) ((f.pns + 4095) / 4096), [], [], s, e6, e7], rp, [rs, g e7 (8 * f.nu - 8) * g e6 0 * (rs + 1)],
    (R (2 * f.C + f.H)).map fun u => g eu (u / 2) * (if u % 2 = 0 then rs + 1 else rs), rc.take 9⟩
def eqp (a b : LV) : Tm := prod 1 ((a.zip b).map fun y => y.1 + y.2 + 1)
variable (c12 lb : Nat)
def midT (S : LV) : G Cl := do
  let c ← f.coins (f.gg + lb) 2; let s := S.toArray; let t ← f.ptree (f.gg + lb) [] (prT (fun i => dot [(g c 1, s.getD (2 * i + 1) 0)] (g c 0 + s.getD (2 * i) 0)) (f.gg + lb) 0)
  let d ← f.coins (lg (f.gg + f.sp)) (f.sp + f.gg + 1); let be := g d (f.sp + f.gg); let r ← f.cubs f.gg (be * (t.2 + g c 0))
  f.tailT r.2 r.1 fun rho => dot [(eqp (sl d f.sp f.gg) r.1, { f with cls := fun s => if s = 12 then c12 else f.cls s }.omega d rho),
    (be * eqp (t.1.take f.gg) r.1, eqp (List.replicate (f.sp - 1 - lb) 0 ++ t.1.drop f.gg) rho * dot [(g rho (f.sp - 1), g c 1 + 1)] 1)]
def runT : G LV := do
  let P ← f.pins 0 0 (f.lv.headD ⟨0, 0, 0, 0, 0, 0, 0⟩); let S ← new f.ns (.stm 1 · f.ns); say (.lag 14)
  let L ← f.plainT 4 (← f.coins 5 (22 + lg f.neu + f.gg)) 0
  let a ← f.midT c12 lb S; let b ← f.batch [] (f.pubs S a.rl) a L; f.pcs P b (f.conj a L b.1 b.2.1); pure S
def refT : List Ins := (f.runT c12 lb 0).2.2
end TowerProofs.ReferenceVerifier.Fmt
