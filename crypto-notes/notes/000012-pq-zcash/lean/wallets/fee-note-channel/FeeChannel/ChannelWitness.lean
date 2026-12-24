import FeeChannel.InstanceScenes
import FeeChannel.LightWallet
/-! Non-vacuity of FeePay.found_any, lit_any, mine_any, exact, kernel-checked: A deposits, then from keys and chain alone pays B fat, thin, thin (evidence rebuilt; 64 B memo). -/
namespace LedgerRules.Safe.Demo
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.FeePay List
set_option maxRecDepth 100000
deriving instance Lean.ToExpr for Hd
deriving instance Lean.ToExpr for ChainCircuits.Body
/-- a scene with its chain written out -/
def Sc.pin (c : List (Blk Nat)) (x : Option Sc) : Sc := { x.getD {} with ch := c }
theorem Sc.pin_eq {c} {x : Option Sc} (h : x.map (·.ch) = some c) : x = some (Sc.pin c x) := by
  obtain ⟨s, rfl, rfl⟩ := Option.map_eq_some_iff.1 h; rfl
theorem Sc.some_bind {s : Sc} {f : Sc → Option Sc} : some s >>= f = f s := rfl
def taleChain : List (Blk Nat) := eval% taleF.ch
def tale1 := Sc.pin (taleChain.drop 3) (Sc.send {} depositAsk 3)
def tale2 := Sc.pin (taleChain.drop 2) (tale1.send (tale1.ask 30 5 [42] 5 78) 2)
def tale3 := Sc.pin (taleChain.drop 1) (tale2.send (tale2.ask 20 6 [43] 4 79) 1)
def tale4 := Sc.pin taleChain (tale3.send (tale3.ask 10 7 [] 3 80) 1)
/-- the tale block by block, each block built on the written chain below it -/
theorem taleF_eq : taleF = tale4 := by
  have h1 : Sc.send {} depositAsk 3 = some tale1 := Sc.pin_eq (by decide +kernel)
  have h2 : tale1.send (tale1.ask 30 5 [42] 5 78) 2 = some tale2 := Sc.pin_eq (by decide +kernel)
  have h3 : tale2.send (tale2.ask 20 6 [43] 4 79) 1 = some tale3 := Sc.pin_eq (by decide +kernel)
  have h4 : tale3.send (tale3.ask 10 7 [] 3 80) 1 = some tale4 := Sc.pin_eq (by decide +kernel)
  rw [taleF, h1, Sc.some_bind, h2, Sc.some_bind, h3, Sc.some_bind, h4, Option.getD_some]
/-- evaluates a closed statement about the tale on its written chain; the names are the definitions that lead to the tale -/
macro "tale_decide" "[" ts:ident,+ "]" : tactic => `(tactic| (delta $ts.getElems*; rw [taleF_eq]; decide +kernel))
theorem taleF_bare : bareOk kF taleF.toScn = true := by rw [taleF_eq]; decide +kernel
theorem taleF_len : taleF.ch.length = 4 := by rw [taleF_eq]; decide +kernel
abbrev FF := Fam.const box (NS kF) kF.ok
def pressF (l : SReq Nat × List (PyF Nat)) := press kF.o kF.P 1 1 (fb.chk kF.o kF.P l.2) (cd 1) ((cd 1).tag kF.o 1 1) none l.1
def pfOf (l : SReq Nat × List (PyF Nat)) : Pf Nat := (⟨0, 1, cd 1, (cd 1).tag kF.o 1 1, l.1⟩, .inl l.2, ((pressF l).map (·.2.2)).getD [])
def callsF (l : SReq Nat × List (PyF Nat)) := devC (NS kF).sc (au 1) l.1 ++ chkC kF.o kF.P fb l.2 (au 1) (vr 1) l.1
def readF (sd : Nat) := readC kF.o kF.P fb (au sd) (vr sd) (HS kF) (NS kF).nfC (taleF.ch.length / kF.P.E + 1) (rows taleF.ch) []
def moreF := taleF.lg.flatMap callsF ++ adrC kF.o fb (full kF.o kF.P fb aB) ++ (readF 1 ++ readF 2)
/-- the light Sync from nothing on the true server (windows of 2 blocks) -/
def syncF (sd : Nat) := fb.sync kF.o kF.P (HS kF) (au sd) (vr sd) 2 (fun l => mix 400 (l.flatMap fun y => [y.1, y.2])) (fun _ => taleF.ch.length / kF.P.E + 1) taleF.ch.length
  (fb.index kF.o kF.P 2 (fun l => mix 400 (l.flatMap fun y => [y.1, y.2])) taleF.ch.length (rows taleF.ch) []) {}
def tF : BT Nat := eval% BT.of kF (calls kF moreF taleF.toScn)
theorem tF_ok : BT.ok kF tF (calls kF moreF taleF.toScn) = true := by tale_decide [moreF, readF]
theorem fb_law : PS.Law kF.o fb.toPS := ⟨toy_law.1, toy_law.2, toy_law.3, by decide⟩
abbrev HasF := FeePay.Has kF.o kF.P (HS kF) fb (arch kF.o kF.P (HS kF) taleF.ch) taleF.ch []
def LitF (sd : Nat) (x : It Nat) : Prop := ∃ a, syncF sd = some a ∧ x ∈ a.S
def inS (n : Note Nat) : It Nat → Bool | .hld _ y => y.2 == n | _ => false
theorem rows_of_ok {Sg D ch Z} (H : (FF).Ok Sg D (leaves kF.o kF.P ch) (views kF.o kF.P ch) Z []) (zb : Z.map (·.b) = bodies ch) :
    Z.map (fun y => (y.t, y.b)) = rows ch := by
  have := rows_eq (ch := ch.map (·, [])) (Fm := FF) (by simpa [viewsM, views, Fam.mb, Function.comp_def] using H) (by simpa [Function.comp_def] using zb)
  simpa [Function.comp_def] using this
theorem taleF_ok : ∃ b ∈ rows taleF.ch, b.1 = 3 ∧ b.2.memo.length = 2 ∧
    (∃ g, g.fat = false ∧ g.v = 10 ∧ (b, g) ∈ fb.got kF.o kF.P (HS kF) (au 2) (vr 2) (rows taleF.ch) ∧ HasF (au 2) (vr 2) (fb.note kF.o g) ∧
      (b, { g with j := 0 }) ∈ fb.walk kF.o kF.P (HS kF) (fb.outgoing kF.o kF.P (fb.ovk kF.o (vr 1))) (rows taleF.ch) ∧ LitF 2 (.rcv b g)) ∧
    (∃ n k, n.v = 24 ∧ HasF (au 1) (vr 1) n ∧ LitF 1 (.hld 3 (k, n))) ∧ ∃ n k, n.v = 2 ∧ n.psi = b.2.A kF.o ∧ HasF (au 1) (vr 1) n ∧ LitF 1 (.hld 3 (k, n)) := by
  obtain ⟨c, Z, zb, H, _⟩ := (bare_ex taleF_bare moreF).of_nc (BT.nc tF_ok)
  obtain ⟨⟨_, cn⟩, _⟩ := bareOk_iff taleF_bare
  have k : (taleF.log.all (fun e => e.1 != au 1 || taleF.lg.any fun l => (pressF l).isSome && (pfOf l).2.2.any (·.2 == e.2)) &&
    taleF.lg.any fun l => (pressF l).any fun r => (rows taleF.ch).any fun b => l.1.hd.m kF.o kF.P == b.2.m kF.o kF.P && b.1 == 3 && b.2.memo.length == 2 &&
      (r.1.outs.zip r.2.1).any (fun x => x.1.v == 10 && !x.2.first && x.2.fp != zero kF.o && x.2.fp == fb.fp kF.o (full kF.o kF.P fb aB).pk (dg kF.o (full kF.o kF.P fb aB))) &&
      (r.1.outs.zip r.2.1).any (fun x => x.1.v == 24 && (x.2.fp == zero kF.o && x.2.kept)) && r.1.chg.any fun n => (atFee n b.2.fee.toNat).v == 2 && n.psi == b.2.A kF.o &&
      (syncF 1).any fun a => r.1.ins.any (fun n => a.S.any (inS n)) && (rows taleF.ch).all fun y => (fb.own kF.o kF.P (au 1) (vr 1) y).all (a.S.contains ·)) = true := by
    tale_decide [syncF]
  simp only [Option.any_eq_true, any_eq_true, all_eq_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true', contains_iff_mem] at k
  obtain ⟨lg, l, ml, r, pr, b, mb, ⟨⟨⟨⟨e, t⟩, a⟩, x, mx, ⟨⟨v, f⟩, nz⟩, ef⟩, u, mu, w, kp, ku⟩, n, cn', ⟨vn, pn⟩, s1, e1, ⟨i, mi, y, my, iy⟩, ow⟩ := k
  have H' : (FF).Ok _ _ _ _ Z [] := H.fam c
  have er := rows_of_ok H' zb
  obtain ⟨z, mz, rfl⟩ := mem_map.1 (er ▸ mb)
  have sb : moreF ⊆ calls kF moreF taleF.toScn := fun _ m => mem_append_left _ (mem_append_right _ m)
  have sc {l} (m : l ∈ taleF.lg) : callsF l ⊆ calls kF moreF taleF.toScn := fun _ q => sb (mem_append_left _ (mem_append_left _ (mem_flatMap.2 ⟨l, m, q⟩)))
  have hon : FeePay.Hon kF.o kF.P fb (calls kF moreF taleF.toScn) FF (· ∈ taleF.log) Z (au 1) := fun y my lo hi s => by
    obtain ⟨l, ml, p, u, mu, e⟩ := (lg _ s).resolve_left (· rfl)
    obtain ⟨r, p⟩ := Option.isSome_iff_exists.1 p
    obtain ⟨ks, a, b, q, f⟩ := Pf.run (Fm := FF) (X := fb) (d := 1) (x := pfOf l) c ⟨_, none, r.1, r.2.1, by rw [pfOf, p]; exact p, fun _ _ _ _ => id⟩ (sc ml) mu
    exact ⟨_, _, ks, a, b, q.trans e, fun _ => f y (H'.body y my).1⟩
  obtain ⟨p1, _, p2⟩ := found_any (ms := []) (as := [aB]) (N' := NS kF) c fb_law H' er (PS.filed_chain cn) c (fun _ _ _ _ => id) pr (sc ml)
    (fun _ q => sb (mem_append_left _ (mem_append_right _ (by simpa using q)))) hon mz e
  have rd := append_subset.1 (append_subset.1 sb).2
  have l1 := lit_any (ms := []) c H' er cn.arch.2.1 rd.1 nofun
  have l2 := lit_any (ms := []) c H' er cn.arch.2.1 rd.2 nofun
  have ex {sd} (l : Lit kF.o kF.P (HS kF) fb [] (arch kF.o kF.P (HS kF) taleF.ch) taleF.ch (au sd) (vr sd)) {x} :
      LitF sd x ↔ Rc kF.o kF.P (HS kF) fb (au sd) (vr sd) (rows taleF.ch) [] x := by
    obtain ⟨a, e, ⟨k, _⟩ | ⟨_, ⟨⟩, _⟩⟩ := exact (G := 2) (dg := fun l => mix 400 (l.flatMap fun y => [y.1, y.2])) c.ok.on (by decide) .nil l.td l.nd
    exact ⟨fun ⟨_, u, m⟩ => (k x).1 (Option.some.inj (u.symm.trans e) ▸ m), fun r => ⟨a, e, (k x).2 r⟩⟩
  obtain ⟨m1, m2⟩ := mine_any (N' := NS kF) c H' er fb_law c (fun _ _ _ _ => id) pr (sc ml) rd.1 l1 hon mz e (.inr (by
    cases y with
    | hld t y => exact ⟨t, y, (ex l1).1 ⟨s1, e1, my⟩, beq_iff_eq.1 iy ▸ mi⟩
    | _ => cases iy))
  obtain ⟨k1, m1⟩ := (m1 n cn').resolve_right fun ⟨_, _, y, my, _, _, _, q⟩ => q fun x m => (ex l1).1 ⟨s1, e1, ow y my x m⟩
  obtain ⟨_, k2, m2⟩ := (m2 u mu).resolve_right fun ⟨_, q, _⟩ => by rw [q] at ku; cases ku
  refine ⟨_, mb, t, a, ?_, ⟨_, k2, w, ((p2 u mu).resolve_right fun ⟨_, _, q, _⟩ => q kp).2, (ex l1).2 (t ▸ m2)⟩, _, k1, vn, pn, p1 n cn', (ex l1).2 (t ▸ m1)⟩
  obtain ⟨g, q1, _, q2, q3, q4⟩ := (p2 x mx).resolve_left (nz ·.1)
  obtain ⟨⟨l, r, q5, q6⟩, q7⟩ := (q4 aB (.head _) (by decide) (by decide) ef).resolve_right fun ⟨_, _, bad⟩ => toy_ok _ _ bad
  have q8 : ((z.t, z.b), { g with j := 77 }) ∈ fb.got kF.o kF.P (HS kF) (au 2) (vr 2) (rows taleF.ch) := by rw [q5, append_cons]; exact walk_mono q6
  exact ⟨{ g with j := 77 }, (congrArg (·.first) q1).symm.trans f, (congrArg (·.v) q2).symm.trans v, q8, q2 ▸ q7, q3, (ex l2).2 ((l2.rcv _ _).2 q8)⟩
end LedgerRules.Safe.Demo
#print axioms LedgerRules.Safe.Demo.taleF_ok
