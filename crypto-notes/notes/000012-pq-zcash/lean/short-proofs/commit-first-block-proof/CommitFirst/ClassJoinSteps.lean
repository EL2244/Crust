import CommitFirst.CensusHybridStep
import CommitFirst.HeadLocalPremises
import CommitFirst.JointCipherEvent
import CommitFirst.ClassGoodEvent
/-! The step, hybrid, joint-event and local results for the log read by tag classes: Q 2^-lam + Q (Q + 5) 2^-257. -/
set_option autoImplicit false
set_option linter.deprecated false
namespace CommitFirst
def bndC (lam Q : ℕ) : ℚ := Q * (1 / 2 ^ lam + (Q + 5) / 2 / 2 ^ 256)
theorem sq_leC (lam Q : ℕ) : (Q : ℚ) ^ 2 / 2 ^ 258 ≤ bndC lam Q := by
  have := Nat.cast_nonneg (α := ℚ) Q
  rw [sq, mul_div_assoc, show (2 : ℚ) ^ 258 = 4 * 2 ^ 256 from (pow_add 2 2 256).trans (by norm_num), ← div_div]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_of_le (by positivity) (div_le_div_of_nonneg_right (by linarith) (by positivity))) this
/-- The bound in bits: with rounds at 2^-132, the bound for an ideal cipher reaches 1 between 1.35 and 1.36 times 2^128 calls, which is above 2^128.4 -/
theorem bndC_one : let b := fun Q : ℕ => (1 + 1 / 2 ^ 235) * (bndC 132 Q + Q / 2 ^ 202)
    b (135 * 2 ^ 128 / 100) < 1 ∧ 1 < b (136 * 2 ^ 128 / 100) ∧ 2 ^ 642 < (135 * 2 ^ 128 / 100) ^ 5 := by decide +kernel
variable [Fact (ByteVerifier.cOk = true)]
/-- the array of a shape and its early data, fixed once -/
noncomputable def NC := ByteVerifier.TagClasses.goodD_rom.choose
section
open Finset Classical TowerProofs RecursiveGate RecursiveGate.CipherLift Rows
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum TowerProofs.Rows.instDecidableEqD TowerProofs.Rows.instDecidableEqIn TowerProofs.Rows.instDecidableEqOut
/-- **the joint event by classes** -/
theorem joint_C {g : Gt} {lane lam Adm} {img : TerminalVerifier.D4 → ByteVerifier.Img} {Wit : TerminalVerifier.D4 → (ℕ → TowerField.K) → (ℕ → TowerField.K) → Prop} (t : g.ok = true) (H : ∀ c, Adm c → (img c).Ok ∧
    (img c).s.lane = lane ∧ lam ≤ (img c).s.lam ∧ ∀ x v, RelF (img c).b (parseF (img c).b) (LayoutChecks.cnOf (img c).l) v x → Wit c x v) (D : ∀ c, Adm c → 0 < (img c).s.d ∧ 0 < (img c).s.d2)
    {α : Type} {Q : ℕ} (A : OP _ _ α) (a : ∀ ω, (A.calls (bun.ideal.ans ω)).length ≤ Q) : bun.ideal.Pr (fun ω => ∃ C, C <+: ents bun.ideal ω A ∧
      ¬ (g.Good C.toFinset ∧ ByteVerifier.TagClasses.GoodC lane Adm img Wit NC (C.filterMap tv) ∧ ByteVerifier.TagClasses.Good (fun _ => True) (ByteVerifier.lgOf (C.filterMap tv) []))) ≤
      BlakeCipher.ρ * (Q / 2 ^ 131 + (2053 + 33 * g.R.ids.toFinset.card) * Q ^ 2 / 2 ^ 256) + (1 + 1 / 2 ^ 235) * (bndC lam Q + Q / 2 ^ 202) :=
  joint t (sq_leC lam Q) (fun h => ByteVerifier.TagClasses.GoodC lane Adm img Wit NC h ∧ ByteVerifier.TagClasses.Good (fun _ => True) (ByteVerifier.lgOf h [])) (ByteVerifier.TagClasses.goodD_rom.choose_spec _ _ _ _ _ H D _ Q) A a
end
section
open TowerProofs TowerField RecursiveVerifier.WholeMessageStep LedgerRules.RecursiveRows CompiledCircuits RecursiveGate RecursiveGate.RootCheck ByteVerifier
variable {g : Gt} {r : Rgy} {Adm : TerminalVerifier.D4 → Prop} {img : TerminalVerifier.D4 → Img} {ht : TerminalVerifier.D4 → LayoutChecks.Hint} {lane lam Q : ℕ} {q}
attribute [local irreducible] chkW parseF UniformProbability.Pr
theorem good_bndC (D : ∀ i, Adm i → 0 < (img i).s.d ∧ 0 < (img i).s.d2) (H : ∀ i, Adm i → (img i).Ok ∧ (img i).s.lane = lane ∧ lam ≤ (img i).s.lam) {α : Type} (W : ByteVerifier.OP α) (d : W.Dep Q) :
    UniformProbability.Pr (fun G => ¬ ByteVerifier.TagClasses.GoodC lane Adm img (WitF img) NC (W.trace G)) ≤ bndC lam Q := by
  refine le_trans (UniformProbability.Pr_mono ?_) (ByteVerifier.TagClasses.goodD_rom.choose_spec lane lam Adm img (WitF img) (fun i a => ⟨(H i a).1, (H i a).2.1, (H i a).2.2, fun _ _ => id⟩) D _ _ W d)
  exact fun _ n k => n k.1
variable (t : g.ok = true) (f : g.top r r.top = true) (c : g.cap r.top ≤ CompiledCircuits.wd (g.R.C r.top) 2)
  (s : g.kids r.top = [q] ∧ g.X.tp r.top = false ∧ (g.F r.top).take 4 = ((g.F r.top).drop 4).take 4)
  (H : ∀ i, Adm i → (img i).Ok ∧ (img i).s.lane = lane ∧ lam ≤ (img i).s.lam ∧
    fitF (LayoutChecks.cnOf (img i).l) 4 (img i).b (g.R.C r.top) r.top (r.rk + 2) (ht i) = true) (D : ∀ i, Adm i → 0 < (img i).s.d ∧ 0 < (img i).s.d2)
variable (g r Adm img ht q) in
/-- the node accepts a block under G, h holds its check's calls, and the table that h names fails the cut -/
def LostC (G : ByteVerifier.In → ByteVerifier.Out) (h : Hs) : Prop := ∃ i o e P p, Adm i ∧ nodeR o P r true e (VfF g.R (chkG G (img i) i)) p = true ∧
  (∀ z ∈ (chkW (img i).s i (img i).b (wireOf r o e P p)).trace G, z ∈ h) ∧
  ¬ CutAt g r q (RootCheck.head e o r 0 0 true (anc o p) (opens o P p)) (digest o r true (anc o p) (opens o P p) e)
    (tabOf (img i).b (LayoutChecks.cnOf (img i).l) (ht i) (ByteVerifier.TagClasses.cellsOf (img i) h i (wireOf r o e P p)))
include t f c s H
theorem cut_ofC {G h N} (v : ∀ e ∈ h, e.2 = G e.1) (gf : ByteVerifier.TagClasses.GoodC lane Adm img (WitF img) N h) : ¬ LostC g r Adm img ht q G h := by
  rintro ⟨i, o, e, P, p, ad, k, hs, n⟩
  obtain ⟨a, b⟩ := on_of v _ fun z m => List.mem_map_of_mem (hs z m)
  rw [← (H i ad).2.1] at gf
  obtain ⟨x, y, R⟩ := gf.wire ad a (b.trans (of_decide_eq_true (node_pre t f k).1))
  have R : WitF img i (pubs (digest o r true (anc o p) (opens o P p) e)) _ := R.stm fun j l => by
    rw [y j l, pubs, ← wire_x _ (e.drop (8 * (r.n - 10)))]; unfold wireOf; generalize wire _ _ = w
    interval_cases j <;> rfl
  exact n ⟨node_rows t f k (H i ad).2.2.2 c R, node_kid t f k (H i ad).2.2.2 c R (.inr rfl) (fun _ => .inl) s⟩
include D
theorem node_stepC {α : Type} (W : ByteVerifier.OP α) (d : W.Dep Q) :
    UniformProbability.Pr (fun G => LostC g r Adm img ht q G (W.trace G)) ≤ bndC lam Q :=
  (UniformProbability.Pr_mono fun _ l gf => cut_ofC t f c s H (trace_ok W) gf l).trans (good_bndC D (fun i a => ⟨(H i a).1, (H i a).2.1, (H i a).2.2.1⟩) W d)
/-- the same, G the slice of an ideal cipher that A asks both ways -/
theorem node_icC {α : Type} (A : TowerProofs.OP _ _ α) (a : ∀ ω, (A.calls (CipherLift.bun.ideal.ans ω)).length ≤ Q) :
    CipherLift.bun.ideal.Pr (fun ω => LostC g r Adm img ht q (oc (CipherLift.cf ω)) (OracleSwitch.view CipherLift.bun.ideal tv ω A)) ≤
      (1 + 1 / 2 ^ 235) * (bndC lam Q + Q / 2 ^ 202) := by
  rw [← Ideal.PrC_empty]
  refine (CipherLift.bun.ideal.PrC_mono fun ω _ l gf => cut_ofC t f c s H (fun y j => ?_) gf l).trans (to_ic (β := bndC lam Q) (sq_leC lam Q)
    (¬ ByteVerifier.TagClasses.GoodC lane Adm img (WitF img) NC ·)
    (good_bndC D fun i a => ⟨(H i a).1, (H i a).2.1, (H i a).2.2.1⟩) A a)
  obtain ⟨x, j', u⟩ := List.mem_filterMap.1 j
  unfold tv at u; split at u <;> cases u
  next u =>
  have ow : CipherLift.own x.2.1 = (x.2.1, 0) := dif_neg fun z => by have := u.2.1; omega
  exact view_val (CipherLift.shows (CipherLift.bun.ideal.log_gr ω A ∅ nofun)) ⟨x.2.2, by
    rw [u.1, ow]; exact CipherLift.bun.ideal.calls_log ω A ∅ x j', by rw [u.1, ow]⟩
theorem node_hybC {l ix idle}
    (k : CounterCensusModel.cenOk (g.R.C r.top) (if g.wd r.top then 0 else g.cap r.top) (g.cap r.top) l ix idle = true)
    (z : ∀ i j, idle j = true → (ht i).D (256 * j + 167) = []) {α : Type} (W : ByteVerifier.OP α) (d : W.Dep Q) :
    UniformProbability.Pr (fun G => let O := oc (hyb G); ∃ i o e P p, Adm i ∧ nodeR o P r true e (VfF g.R (chkG O (img i) i)) p = true ∧
      (∀ y ∈ (chkW (img i).s i (img i).b (wireOf r o e P p)).trace O, y ∈ W.trace G) ∧
      ¬ CutC (hyb G) g r q (RootCheck.head e o r 0 0 true (anc o p) (opens o P p)) (digest o r true (anc o p) (opens o P p) e)
        (tabOf (img i).b (LayoutChecks.cnOf (img i).l) (ht i) (ByteVerifier.TagClasses.cellsOf (img i) (W.trace G) i (wireOf r o e P p)))) ≤
      bndC lam Q := by
  refine (UniformProbability.Pr_mono fun G ⟨i, o, e, P, p, ad, a, hs, n⟩ => ⟨i, o, e, P, p, ad, ?_, (sl_run (chkW_sl ..)).2 ▸ hs,
    fun ⟨u, v⟩ => n ?_⟩).trans (node_stepC t f c s H D W d)
  · rwa [show chkG G (img i) i = chkG (oc (hyb G)) (img i) i from funext₂ fun _ _ => by
      rw [chkG, chkG, (sl_run (chkW_sl ..)).1]]
  have x := fun a m j => CounterCensusModel.xof_any (j := j) (hyb_off G) a m
  have b := CounterCensusModel.census_any k u.1 (hyb_off G)
  rw [CounterCensusModel.sw_tab (z i)] at b
  rw [CutC, CounterCensusModel.WB_any (hyb_off G), show xh (xof (hyb G)) _ = xh (xof realC) _ from funext fun j => by rw [xh, x _ _ _ j.2, xh]]
  simp only [x _ _ 0 (by omega)]
  exact ⟨⟨b, CounterCensusModel.tab_off k (z i) u.1⟩, ⟨u.1, u.2, (node_pre t f a).2.2.1⟩, v⟩
end
section
open TowerProofs TowerField RecursiveVerifier.WholeMessageStep LedgerRules.RecursiveRows CompiledCircuits RecursiveGate RecursiveGate.RootCheck ByteVerifier DerivationTables
variable (g : Gt) (Ex : ℕ → Asg → Prop) (B : Log Wi ChildLayoutSteps.Cell) (m : Img) (i : TerminalVerifier.D4) (ht : LayoutChecks.Hint) (h : Hs)
/-- the run of the wire w on the pairs h names the cells v, and they meet the rows: the two-stage extractor returns v from every passing set -/
def NamedC (w : ByteArray) (v : ℕ → K) : Prop := ∃ R ∈ (decW m.s i m.b w).run (Gh h), d4 (pad R.M[0]! 4) 0 = .rd w 0 ∧
  ∃ a ∈ chP (Gh h) m.s.lane (msgs m.s R) 0 i, m.Got (fun x u => u = v ∧ RelF m.b (parseF m.b) (LayoutChecks.cnOf m.l) u x) (ByteVerifier.TagClasses.trOf m.s (lgOf h []) R a)
variable (r : Rgy) (o : LedgerRules.Ops LedgerRules.ChainCircuits.W4) (P : LedgerRules.ChainCircuits.Par) (p : LedgerRules.ChainCircuits.Pack LedgerRules.ChainCircuits.W4) (e : List UInt8)
/-- The hypothesis: the log B has no collision and holds the header; the log h is of real BLAKE3 and holds the check's calls; and an accepted run names cells whose tree of proofs below is finite and has no bad event -/
def LocC : Prop := ¬ sig.Col B ∧ (RootCheck.Has (xof realC) B (r.ka.l ++ (hdOf r o P p e).m) ∧ (∀ y ∈ h, y.2 = realB y.1) ∧ Sees m r o P p e realB h i) ∧
  ((chkW m.s i m.b (wireOf r o e P p)).run (Gh h) = 0 → ∃ v X, NamedC m i h (wireOf r o e P p) v ∧ g.R.Gd (g.rd Ex) B X r.top (tabI m ht v))
/-- The conclusion: Gt.Lists holds, headed by the table of the unique cells that the run names -/
def ListsC (l : List (ℕ × Asg)) : Prop := ∃ v, (∀ u, NamedC m i h (wireOf r o e P p) u ↔ u = v) ∧ ListsL g Ex B (hdOf r o P p e) (tabI m ht v) l
variable {g Ex B m i ht h r o P p e}
attribute [local irreducible] decW ByteVerifier.check chP parseF
theorem NamedC.eq {w v} (n : NamedC m i h w v) : v = ByteVerifier.TagClasses.cellsOf m h i w := by
  obtain ⟨R, a, -, b, x, y⟩ := n
  rw [ByteVerifier.TagClasses.cellsOf, a, Option.bind_some, x]; exact y.ext.1.symm
theorem NamedC.rel {v} (n : NamedC m i h (wireOf r o e P p) v) : RelAt m r o P p e v := by
  obtain ⟨R, -, q, b, -, y⟩ := n
  refine (y.ext.1 ▸ y.ext.2).stm fun j l => ?_
  rw [Img.stm, show (ByteVerifier.TagClasses.trOf _ _ R b).1.M[0]! = pad R.M[0]! (4 + 4 * m.s.mt) by simp [ByteVerifier.TagClasses.trOf, trOf, msgs, Sh.rounds],
    show (pad R.M[0]! _)[j]! = (pad R.M[0]! 4)[j]! by simp (disch := omega) [ByteVerifier.pad], pubs,
    ← wire_x _ (e.drop (8 * (r.n - 10))), ← show _ = TerminalVerifier.D4.rd (wire _ _) 0 from q]
  interval_cases j <;> rfl
theorem named_ofC {Adm img Nm w} (g : ByteVerifier.TagClasses.GoodC (img i).s.lane Adm img (WitF img) Nm h) (a : Adm i) (o : (chkW (img i).s i (img i).b w).On h)
    (r : (chkW (img i).s i (img i).b w).run (Gh h) = 0) : ∃ v, NamedC (img i) i h w v := by
  replace o := on_bind2 _ o
  rw [chkW, run_bind] at r
  rcases e : Option.filter _ _ with _ | R <;> rw [e] at o r; · cases r
  obtain ⟨p, q⟩ := Option.mem_filter_iff.1 e
  obtain ⟨b, x, y⟩ := g i R a o r
  exact ⟨_, R, p, of_decide_eq_true q, b, x, y⟩
attribute [local irreducible] chkW
theorem LocC.f {lane} (t : g.ok = true) (f : topF g r lane m ht = true) (k : nodeR o P r true e (VfF g.R (chkG realB m i)) p = true)
    (u : LocC g Ex B m i ht h r o P p e) : ∃ v, (∀ u, NamedC m i h (wireOf r o e P p) u ↔ u = v) ∧ RelAt m r o P p e v ∧
      LocF g Ex B r (hdOf r o P p e) (tabI m ht v) := by
  obtain ⟨cl, ⟨hb, re, se⟩, u⟩ := u
  obtain ⟨v, X, n, y⟩ := u ((on_of re _ fun z m => List.mem_map_of_mem (se z m)).2.trans (of_decide_eq_true
    (node_pre t (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 f).1).1 k).1))
  exact ⟨v, fun _ => ⟨fun x => x.eq.trans n.eq.symm, (· ▸ n)⟩, n.rel, cl, hb, X, y⟩
theorem nodeC {lane} (t : g.ok = true) (f : topF g r lane m ht = true) (k : nodeR o P r true e (VfF g.R (chkG realB m i)) p = true)
    (u : LocC g Ex B m i ht h r o P p e) : (hdOf r o P p e).id = r.top ∧ ∃ l, ListsC g Ex B m i ht h r o P p e l := by
  obtain ⟨v, n, R, cl, hb, X, y⟩ := u.f t f k
  simp only [topF, Bool.and_eq_true, decide_eq_true_eq] at f
  obtain ⟨X, L, x⟩ := node_lists t f.1.1 k f.1.2 f.2.1 R hb cl y
  exact ⟨(node_pre t f.1.1 k).2.2.2.2.2.1, _, v, n, X, L, rfl, x⟩
theorem treeC [S : DerivationTables.Shp] {c z ct a key Cs G lane} (u : fitB = true) (t : (gtH c z ct a key).ok = true) (s : Same Cs G) :
    let g := gtH c z ct a key; r.top = 65 → topF g r lane m ht = true → nodeR o P r true e (VfF g.R (chkG realB m i)) p = true →
    LocC g (g.Blocks Cs) B m i ht h r o P p e → ∃ l, (Tree c z l G (digest o r true (anc o p) (opens o P p) e) ∧ TrH c z G l) ∧
      ListsC g (g.Blocks Cs) B m i ht h r o P p e l := fun q f k y =>
  have ⟨v, n, R, l⟩ := y.f t f k; (treeF u t s q f k R l).imp fun _ => .imp_right fun x => ⟨v, n, x⟩
variable {Adm : TerminalVerifier.D4 → Prop} {img : TerminalVerifier.D4 → Img} {Nm} {C : List (Rows.In × ChildLayoutSteps.Cell)} {D : Finset (Rows.In × ChildLayoutSteps.Cell)}
variable (g Ex Adm img Nm C D i ht r o P p e) in
/-- Gt.Holds: one list C of entries shows real BLAKE3, is off joint_C's event, holds the check's and the header's calls and those of the tables below -/
def HoldsC : Prop := (∀ y, y ∈ D ↔ y ∈ C) ∧ (CipherLift.Shows D realC ∧ g.Good D ∧ ByteVerifier.TagClasses.GoodC (img i).s.lane Adm img (WitF img) Nm (C.filterMap tv)) ∧
  (WB realC (CipherLift.Has D) (wi (r.ka.l ++ (hdOf r o P p e).m), xo realC (wi (r.ka.l ++ (hdOf r o P p e).m))) ∧
    ∀ z ∈ (chkW (img i).s i (img i).b (wireOf r o e P p)).trace realB, CipherLift.Has D (cu z.1)) ∧
  ∀ v, NamedC (img i) i (C.filterMap tv) (wireOf r o e P p) v → CipherLift.Unf g.R (g.rd Ex) g.Calls D r.top (tabI (img i) ht v)
/-- Gt.Holds.loc: the joint event gives the local premise -/
theorem HoldsC.loc (ad : Adm i) (q : r.top ∈ g.R.ids) (x : HoldsC g Ex i ht r o P p e Adm img Nm C D) :
    LocC g Ex (· ∈ CipherLift.W D) (img i) i ht (C.filterMap tv) r o P p e := by
  obtain ⟨hD, ⟨sh, gd, gt⟩, ⟨hb, hs⟩, u⟩ := x
  have ow : ∀ y, Tg y → CipherLift.own y = (y, 0) := fun y q => dif_neg fun z => by have := q.2.1; omega
  have re : ∀ y ∈ C.filterMap tv, y.2 = realB y.1 := fun y j => by
    obtain ⟨x, j', q⟩ := List.mem_filterMap.1 j
    unfold tv at q; split at q <;> cases q
    next q => exact realB_eq ▸ view_val sh ⟨x.2, by rw [q.1, ow _ q]; exact (hD _).2 j', by rw [q.1, ow _ q]⟩
  have se : Sees (img i) r o P p e realB (C.filterMap tv) i := fun z j => by
    obtain ⟨s, x⟩ := hs z j
    have q : Tg (eIn z.1) := ⟨rfl, (chkW_sl ..).trace z j⟩
    rw [show CipherLift.zi (cu z.1) = eIn z.1 from rfl, ow _ q] at x
    have : (z.1, _) ∈ C.filterMap tv := List.mem_filterMap.2 ⟨_, (hD _).1 x, if_pos q⟩
    have k := (re _ this).trans (trace_ok _ z j).symm
    dsimp only at k this
    rwa [k] at this
  refine ⟨gd.2.1, ⟨CipherLift.holds sh hb, re, se⟩, fun a => ?_⟩
  obtain ⟨v, n⟩ := named_ofC gt ad (on_of re _ fun z m => List.mem_map_of_mem (se z m)).1 a
  exact ⟨v, ((u v n).gd (fun _ _ => rfl) sh gd q).imp fun _ y => ⟨n, y⟩⟩
end
end CommitFirst
#print axioms CommitFirst.bndC_one
#print axioms CommitFirst.joint_C
#print axioms CommitFirst.node_icC
#print axioms CommitFirst.node_hybC
#print axioms CommitFirst.nodeC
#print axioms CommitFirst.treeC
#print axioms CommitFirst.HoldsC.loc
