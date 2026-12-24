import ServiceChild.ServiceJoin
import ServiceChild.UniqueRun
import LedgerRules.ConfigEventAll
import LedgerRules.UniqueRun
/-! hv with the decode of the witness's own run; one table a witness, for both children. -/
namespace CompiledCircuits.Cfg
open TowerField LedgerRules.ChainCircuits LedgerRules.Safe TowerProofs TowerProofs.SliceQuantum TowerProofs.AgreeCount CompiledCircuits.IndexedVerifierText LedgerRules.ChainCircuits.CachedHistory
variable {c : Cfg} {b : ByteArray} {cap j : ℕ} {p : Prog} {L : Lay} {gh g : Prog × Lay} {m : HiddenVerifierText.Map} {D : Lg} (h : c.ts = 1)
def DecSK (c : Cfg) (D : Lg) (σ : Asg) (T : ℕ → ℕ → UInt64) : Prop := ∃ f, ServiceTables.Got c.chid D σ f ∧ T = (ChildRows.tabOf 12 c.chid [] ((ServiceTables.RH c.chid).W f)).T
def AllSK (pk : W4) (D : Lg) : Prop := ∀ {T cap find pv m p L}, ServiceTables.checkAsk (ServiceTables.SP pk) T cap find pv m p L = true → ServiceTables.DownK pk T cap m pv D
variable (b cap L D m) in
open RowChecker Leaf in
def DownSK (R : Rel Ck) : Prop := ∀ w, w 168 = 1#64 → (∀ i < cap, BK (Hy (TowerProofs.ChildLayoutSteps.prim (· ∈ D))) (blk w i)) → (glueC b).Sat w → ∃ T, c.DecSK D (w ∘ m.c) T ∧ Chains (ox h) (R.port (LedgerRules.ChainCircuits.val (ox h)) (wit L decW w)) (c.tabSv T)
attribute [local irreducible] ServiceTables.text ServiceTables.checkAsk ServiceTables.okAll ServiceOmPolys.omOk ServicePolyTest.omOk HiddenChild.text HiddenChild.checkAsk HiddenChild.okAll OmPolyForm.omOk CompiledPolyTest.omOk Rel.checkCL ServiceTables.Got HiddenChild.Got
omit h in
theorem Chains.tab {o q} {t u : ChildRows.Tab} (r : t.R = u.R) (e : t.T = u.T) (a : Chains o q t) : Chains o q u := by
  obtain ⟨_, _, _, _, _⟩ := t; obtain ⟨_, _, _, _, _⟩ := u; cases r; cases e; exact a
open RowChecker Leaf in
theorem chains_at {R : Rel Ck} (hN : R.Natural) (k : R.checkCL c.cvx [ServiceTables.stm c.serv] b cap j false p L [gh] = true) (sv : ∀ i < 55, gh.2.var (193 + i) = vr (m.c (193 + i))) {B w x W} (f : ∀ z y y', B (z, y) → B (z, y') → y = y')
    (z1 : w 168 = 1#64) (z2 : ∀ i < cap, BK (Hy B) (blk w i)) (z3 : (glueC b).Sat w) (ab : ∀ i < 55, w (m.c (193 + i)) = x.getD i 0)
    (H : (∀ j < 8, ChildRows.port x (11 + 6 * j) = 0 ∨ ChildRows.port x (11 + 6 * j) = 1) → (ChildRows.tabOf (F := FF) 12 c.chid x W).Holds) : Chains (ox h) (R.port (LedgerRules.ChainCircuits.val (ox h)) (wit L decW w)) (c.tabSv (ChildRows.tabOf 12 c.chid [] W).T) := by
  obtain ⟨f', r1, r2⟩ := hy_fun f
  have ec : cmpC realC = cmpC f' := by funext a b d e g; exact congrArg Prod.fst (real_graph _ _ _ _ _ _ _ (r2 _ _ _ _ _ fun s => absurd s.2 (by decide)))
  have r := (c.instQ h c.chid QuadByteHash.p12).x.real
  obtain ⟨_, _, ⟨-, -, rfl⟩, -, b3, b4⟩ := leaf_rows r1 ⟨r.de, r.ed, ec ▸ r.H, ec ▸ r.M, r.num, r.lt⟩ z1 z2 z3 hN k
  rw [List.take_of_length_le (List.drop_eq_nil_iff.1 b4)] at b3
  have px : ∀ i < 55, ChildRows.port x i = ⟨ev w (gh.2.var (193 + i))⟩ := fun i l => by rw [sv i l, ev_vr, ab i l]; rfl
  exact (chains_of h (t := ChildRows.tabOf 12 c.chid x _) (σ := fun i => ev w (gh.2.var i)) ⟨rfl, rfl⟩ px b3 H).tab (by decide : 2 ^ 12 = 4096) rfl
theorem s_know {R : Rel Ck} (hN : R.Natural) (k : c.checkSv R b cap j p L gh m g = true) (d : AllSK c.chid D) : DownSK b cap L m D h R := fun w z1 z2 z3 => by
  simp only [checkSv, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at k
  obtain ⟨⟨⟨⟨k, k3⟩, sv⟩, -⟩, -⟩ := k
  have d := d k3
  obtain ⟨-, ab, f, ca, H⟩ := d.2 w ⟨z1, z2, tableC_holds z3⟩
  exact ⟨_, ⟨f, ca, rfl⟩, chains_at h hN k sv d.1 z1 z2 z3 ab H⟩
/-- on the log of any cipher and adversary a witness has one decoded table -/
theorem dec_one {γ σ T T'} {A : OP _ (Rows.In × TowerProofs.ChildLayoutSteps.Cell) γ} {ω} : let D := TowerProofs.ChildLayoutSteps.bun.ideal.log ω A ∅; (c.DecK D σ T → c.DecK D σ T' → T = T') ∧ (c.DecSK D σ T → c.DecSK D σ T' → T = T') :=
  ⟨fun ⟨_, a, u⟩ ⟨_, b, v⟩ => by rw [u, v, HiddenChild.got_one a b], fun ⟨_, a, u⟩ ⟨_, b, v⟩ => by rw [u, v, ServiceTables.got_one a b]⟩
variable (pk : W4) {γ : Type} {Q : ℕ} (q : Q ≤ 2 ^ 131) (A : OP _ (Rows.In × TowerProofs.ChildLayoutSteps.Cell) γ) (hQ : ∀ ω, (A.calls (TowerProofs.ChildLayoutSteps.bun.ideal.ans ω)).length ≤ Q)
theorem pr_imp {p : Prop} {E : _ → Prop} {e : ℝ} (n : 0 ≤ e) (f : p → TowerProofs.ChildLayoutSteps.bun.ideal.Pr (fun ω => ¬ E ω) ≤ e) : TowerProofs.ChildLayoutSteps.bun.ideal.Pr (fun ω => ¬ (p → E ω)) ≤ e := by
  by_cases y : p; exact (Ideal.Pr_mono _ fun _ => mt fun a _ => a).trans (f y); simpa [y, Ideal.Pr] using n
include q hQ
/-- the history child alone: all byte strings and dials under one chain id word -/
theorem allQK : TowerProofs.ChildLayoutSteps.bun.ideal.Pr (fun ω => ¬ ∀ (c : Cfg) (h : c.ts = 1), c.chid = pk → ∀ (R : Rel Ck) b cap j p L gh m g, R.Natural → c.checkQ R b cap j p L gh m g = true → DownQK b cap L gh m (TowerProofs.ChildLayoutSteps.bun.ideal.log ω A ∅) h R) ≤ BlakeCipher.ρ * (Q * (1 / 2 ^ 160) + 1 / 2 * Q ^ 2 / 2 ^ 256) :=
  have ρ : 0 ≤ BlakeCipher.ρ := (by norm_num [BlakeCipher.ρ]); (Ideal.Pr_mono _ fun _ => mt fun d c h e _ _ _ _ _ _ _ _ _ n k => by subst e; exact have u := Bool.and_eq_true_iff.1 k; q_know h n k (d ⟨(Bool.and_eq_true_iff.1 u.1).2, u.2⟩)).trans
    (pr_imp (p := HiddenChild.okAll (HiddenChild.chid pk) = true ∧ CompiledPolyTest.omOk (HiddenChild.SP pk) = true) (by positivity) fun y => HiddenChild.child_know y.1 ((CompiledPolyTest.omOk_eq _).symm.trans y.2) q A hQ)
/-- the service child alone -/
theorem allSK : TowerProofs.ChildLayoutSteps.bun.ideal.Pr (fun ω => ¬ ∀ (c : Cfg) (h : c.ts = 1), c.chid = pk → ∀ (R : Rel Ck) b cap j p L gh m g, R.Natural → c.checkSv R b cap j p L gh m g = true → DownSK b cap L m (TowerProofs.ChildLayoutSteps.bun.ideal.log ω A ∅) h R) ≤ BlakeCipher.ρ * (Q * (1 / 2 ^ 140) + 1 / 2 * Q ^ 2 / 2 ^ 256) :=
  have ρ : 0 ≤ BlakeCipher.ρ := (by norm_num [BlakeCipher.ρ]); (Ideal.Pr_mono _ fun _ => mt fun d c h e _ _ _ _ _ _ _ _ _ n k => by subst e; exact have u := Bool.and_eq_true_iff.1 k; s_know h n k (d ⟨(Bool.and_eq_true_iff.1 u.1).2, u.2⟩)).trans
    (pr_imp (p := ServiceTables.okAll (ServiceTables.chid pk) = true ∧ ServicePolyTest.omOk (ServiceTables.SP pk) = true) (by positivity) fun y => ServiceTables.child_know y.1 ((ServicePolyTest.omOk_eq _).symm.trans y.2) q A hQ)
end CompiledCircuits.Cfg
#print axioms CompiledCircuits.Cfg.allQK
#print axioms CompiledCircuits.Cfg.allSK
#print axioms CompiledCircuits.Cfg.s_know
#print axioms CompiledCircuits.Cfg.dec_one
