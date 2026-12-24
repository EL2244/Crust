import WalletProgram.CalmWindowLaws
import WalletProgram.StandardConfigEnds
import WalletProgram.SyncEngineLaws
import WalletProgram.DuePlanGrows
import WalletProgram.BuiltValidity
import WalletProgram.FullBlocks
import WalletProgram.SinglePoolPlan
/-! LawD on the recursive design, streaming host. -/
variable [WalletNet.Prims]
namespace LedgerRules.ConsentProgram.PressSources
open LedgerRules.HushGames (Net Univ)
/-- PREMISE, the prover: on true advice a due plan is proved; the own prover's bytes read back -/
structure Prover {N : Net} {E : Env} (L : Link N E) (S : Read (N := N) (E := E)) (U : Univ L.prog) (G : HushGames.Env N) (X : LawEg L U) (calm tk : Nat → Prop) : Prop where
  prove : ∀ (d : Debt L S U G calm tk) {c e l sg fee} hs s pf, d.Due c → X.At e true c → d.W l → l ≤ c.length → Sgd L U (fun _ => True) d.k d.p sg → sg.length = 1 → Fee d.p fee → let n := E.aim l d.p none
    ∃ f, (L.fn d.g).prove (L.ora e hs s pf) d.k (vw L S d.g d.k c).chain d.p sg fee n = some f ∧ (c.reverse[n - 1]?).map S.anc = some (E.anc f)
  make : ∀ (d : Debt L S U G calm tk) {q : E.Q} {c e l hs s pf f} a rd co, q.plan = d.p → d.Due c → X.At e true c → d.W l → l ≤ c.length → Sgd L U (fun _ => True) d.k d.p q.sigs → q.sigs.length = 1 → Fee d.p q.fee →
    (L.fn d.g).prove (L.ora e hs s pf) d.k (vw L S d.g d.k c).chain d.p q.sigs q.fee (E.aim l d.p none) = some f → ∃ w ∈ (L.make a d.k q f none rd co).1, E.is w f = true
end LedgerRules.ConsentProgram.PressSources
namespace WalletNet.PlanLaws
open LedgerRules LedgerRules.ChainCircuits LedgerRules.HushGames LedgerRules.HushGames.OnceLinks LedgerRules.Safe LedgerRules.ConsentProgram.PressSources List
variable {cf : Conf} {X : Xt} (U : Univ (linkK cf X true).prog) (G : HushGames.Env (netW cf X)) (En : ConsentProgram.LawEg (linkK cf X true) U)
abbrev DebtK := Debt (linkK cf X true) (readK cf X true) U G (calmK cf)
abbrev Prover := ConsentProgram.PressSources.Prover (linkK cf X true) (readK cf X true) U G En (calmK cf)
variable {U G En} {tk : Nat → Prop}
theorem debt_short (ck : Clock cf) (d : DebtK U G tk) : Short cf d.p d.c.length := by
  obtain ⟨_, _, _, _, b, -⟩ := d.blt; have := short_of ck (d.short ▸ d.is) b; rwa [(vw_ok d.c).2.1] at this
theorem debt_born (d : DebtK U G tk) : d.g.born < d.c.length := by
  obtain ⟨_, ins, _, _, b, h, -⟩ := d.blt; obtain ⟨n, m⟩ := exists_mem_of_ne_nil _ (law_ins b).2; obtain ⟨e, q, -⟩ := h n m; exact born_lt (ne_nil_of_mem q)
def lawD_K {F sp} (t : FitH cf X F sp) (t' : FitP cf X F sp) (O : DOk (S := setup cf X) F) (dq : cf.dq = X.b0.d) (off : ∀ k, cf.d.P.off k = false) (Lo : LiveOk cf X) (sl : SlhOk FixedLane.prim) (al : X.b0.alg < 256) (ck : Clock cf) (sc : 0 < cf.scale) (eo : cf.d.eo = false)
    {Y a} (i : U.In Y) (g : OnceLinks.Good (setup cf X) a) (s1 : (heldC cf X true F sp Y).Sub a) (s2 : (planC cf X true F sp Y).Sub a) (sm : (meanF cf X true Y).Sub a) (sj : (jobC cf X true Y).Sub a) (V : ConsentProgram.LawV (linkK cf X true) (readK cf X true) U G fun _ => True)
    (P : Prover U G En tk) : LawD (linkK cf X true) (readK cf X true) U G En where
  calm := calmK cf; tk := tk; rk _ _ := 0; fu u := decide (436 < u); bp := bpK cf
  par := ⟨rfl, rfl, (by decide : 39 ≤ 40), rfl⟩
  time := ⟨law_time, (by decide : 7000 ≤ 7500), (by decide : 600000 / 3 ≤ 200000)⟩
  job := law_job i sj g
  word _ _ := rfl
  pool f is b := (law_pool f is b).2
  grid := ⟨fun _ _ _ _ => Nat.le_refl _, fun _ _ _ => Nat.zero_le _, fun _ _ l u => decide_eq_true (Nat.lt_of_lt_of_le (of_decide_eq_true u) l)⟩
  full _ u z f h := decide_eq_true (law_full t sc u z f h)
  one d := by
    obtain ⟨_, _, _, _, b, -⟩ := d.blt
    exact ⟨law_need (fun y m => by obtain ⟨_, -, _, -, e⟩ := d.sng _ (mem_map_of_mem m); have : y.t = (OnceLinks.one _ _ _).t := congrArg OnceLinks.Key.t e; rw [this, OnceLinks.one]; split <;> exact Nat.le_refl _) _, (law_rounds eo _).1, debt_born d, fun _ _ _ => (debt_short ck d).fee, (law_rounds eo _).2, law_leave (law_pool 0 d.is b).1⟩
  aim d l m a b _ := have := law_aim (l := l) (m := m) ck (debt_short ck d) d.calm d.win ⟨a.1, by have : l + 39 / 5 ≤ d.en := a.2; omega⟩ ⟨b.1, by have : m + 39 / 5 ≤ d.en := b.2; omega⟩; ⟨this.1, fun _ => this.2.1, this.2.2⟩
  grow d _ _ du u w _ sp q e := have s := debt_short ck d
    law_grow t t' i s1 s2 g d.host (e ▸ d.plan) (e ▸ (fnd_ins t t' i s1 s2 g d.fnd).2.1) (e ▸ s.pure) u du.2.2.1 (Nat.le_trans (Nat.le_of_lt (debt_born d)) du.2.1.length_le) (du.2.2.2.2.2 q e)
      (e ▸ short_lives ck s d.calm d.win w.1 (Nat.le_of_add_right_le w.2)) fun y m x v => let ⟨k, p, a, _, b, c⟩ := sp y m x v; ⟨k, p, a, b, e ▸ c⟩
  prove := P.prove
  make := P.make
  fee d _ _ _ _ _ p z e := by obtain ⟨_, _, _, _, b, -⟩ := d.blt; obtain ⟨_, _, _, -, -, p⟩ := p; exact law_fee ck (d.short ▸ d.is) b p e z
  valid _ := V trivial
  dev d _ _ co m cd ac := by
    obtain ⟨_, _, _, _, b, -⟩ := d.blt; obtain ⟨pg, w, sg, z, a1, a2, a3, a4⟩ := law_dev O dq off Lo sl al i g sm d.one d.is b d.plan m cd ac d.r d.o d.rd co
    exact ⟨pg, w, sg, z, a1, a2, a3, fun s n e _ => a4 s n e⟩
variable {pk h} (r : Set cf X pk h)
def Set.debtC (G : HushGames.Env (netW cf X)) (Y : Lst (linkK cf X true).prog) : Cs := .join [r.1.1.validC true G Y, meanF cf X true Y, jobC cf X true Y]
variable (cf X h) in
/-- dials of the live end -/
structure Dials : Prop where (lo : LiveOk cf X) (sl : SlhOk FixedLane.prim) (al : X.b0.alg < 256) (ck : Clock cf) (sc : 0 < cf.scale) (m : ∀ c, (cf.d.sel c).P.C ≤ (h c).2.1)
theorem lawD_gives (D : Dials cf X h) : Gives r.debtC fun G U => (∀ c, U.ch c → c.length + 1 < 2 ^ cf.d.P.dH) → Tmp cf X true G U → ∀ En tk, Prover U G En tk → ∃ Y : LawD (linkK cf X true) (readK cf X true) U G En, Y.calm = calmK cf ∧ Y.tk = tk :=
  have gV := lawV_built r.1.1 true r.br2 (fun n => by rw [r.par]; exact r.at n) r.eo D.m
  ⟨fun G Y => .join (by simp [gV.1, meanF_wf, jobC_wf]), fun G ms _ f s g rm tm _ _ P => have v := s.of_join (.head _)
    ⟨lawD_K r.fitH r.fitP r.dok r.dq r.off D.lo D.sl D.al D.ck D.sc r.eo (of_in G ms) g (v.of_join (.head _)) (v.of_join (.tail _ (.head _))) (s.of_join (by simp)) (s.of_join (by simp)) (gV.2 G ms _ f v g rm tm) P, rfl, rfl⟩⟩
/-- the standard configuration, started with the standard clock (lg) -/
theorem dialsB {R} (pin as) (p : Ports) (b : ∀ y, FixedLane.br y = 1) (sl : SlhOk FixedLane.prim) (a : let cf := cfB (13, 8, R) pin as; cf.life = {} ∧ 0 < cf.m ∧ 0 < cf.scale) :
    Dials (cfB (13, 8, R) pin as) (xB (13, 8, R) pin as) fun _ => (13, 8, R) := have r := setB (13, 8, R) pin as p
  ⟨liveOk_of r.dok r.pg.la (by rw [allB]; exact forall_mem_singleton.2 (by show 0 < 2; decide)) rfl rfl fun l => ⟨b _, r.at l, r.par l, .inr ⟨rfl, rfl⟩⟩, sl, (by show 1 < 256; decide : (rowB (psN 8 2) .z).alg < 256),
    ⟨a.1, rfl, rfl, a.2.1, fun _ _ => LedgerRules.HostCore.exp_mono (r.F.N 0).toSound, r.br2⟩, a.2.2, fun _ => by show Par.stdEight.C ≤ 8; decide⟩
end WalletNet.PlanLaws
#print axioms WalletNet.PlanLaws.lawD_gives
#print axioms WalletNet.PlanLaws.dialsB
