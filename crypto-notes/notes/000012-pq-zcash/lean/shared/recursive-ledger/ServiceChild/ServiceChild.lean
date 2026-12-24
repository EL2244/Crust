import ServiceChild.ServiceJoin
import ServiceChild.KeyedSteps
import LedgerRules.QuadCallCollisions
/-! The service child for the closed test: the event that each table passing the check is downed in the log for the chain id word, and its bound (allV); one decoded table per assignment, with its named calls (svL, tabV). -/
set_option autoImplicit false
namespace CompiledCircuits.Cfg
open TowerField LedgerRules.ChainCircuits LedgerRules.Safe TowerProofs TowerProofs.SliceQuantum LedgerRules.ChainCircuits.CachedHistory LedgerRules.RecursiveRows List
def AllV (pk : W4) (G : Lg) : Prop := ∀ {T cap find pv m p L}, ServiceTables.checkAsk (ServiceTables.SP pk) T cap find pv m p L = true → ServiceTables.DownC pk T cap m pv G
variable {c : Cfg} (h : c.ts = 1) {b : ByteArray} {cap j : ℕ} {p : Prog} {L : Lay} {gh g : Prog × Lay} {m : HiddenVerifierText.Map}
/-- the table's calls, keyed steps only on chains from KA0 -/
noncomputable def svL (T : ℕ → ℕ → UInt64) : Cs W4 := rt (ox h) ChildRows.KA0 ((c.tabSv T).calls (ox h))
theorem rowC_x (I : Inst) (r) : rowCQuad I.x.o 13 r = rowsC I.o 13 [r] := (append_nil _).symm
theorem svL_wf (T) : ∀ a ∈ svL h T, (∃ k y w, a = CachedHistory.dg (ox h) k y w) ∨ WfQuad a.1 a.2 := fun a u => by
  obtain ⟨i, -, u⟩ := mem_flatMap.1 (rt_sub u)
  have z : ∀ x m : UInt64, (x &&& m).toNat ≤ m.toNat := fun x m => UInt64.toNat_and .. ▸ Nat.and_le_right
  split at u
  · refine (mem_cons.1 u).imp (fun e => ⟨_, _, _, e⟩) fun u => ?_
    rw [rowC_x] at u
    exact calls_wf' c.nt c.chid c.chid QuadByteHash.p12 (two := false) (files := fun _ => []) (n := 0) (Nat.zero_le _)
      (forall_mem_singleton.2 ⟨Nat.lt_succ_of_le (z _ 0xffffff), Nat.lt_succ_of_le (z _ 0xffffff), Nat.lt_succ_of_le (z _ 0xff)⟩) a (mem_append_right _ u)
  · cases u
theorem kid_rt {o : LedgerRules.Ops W4} {P u t D} (a : Chains o ((hR true).port (val o) u) t) (r : rt o ChildRows.KA0 (t.calls o) ⊆ D) : CachedHistory.Kid o P true 13 (rt o ChildRows.KA0 D) (u.w 0) ((range 8).map (frow u)) true :=
  fun y m b => ⟨_, ((a _ _ rfl rfl _ (Subset.refl _) y m b).rt .top).mono (rt_rt r)⟩
attribute [local irreducible] ServiceTables.text ServiceTables.checkAsk ServiceTables.okAll ServiceOmPolys.omOk ServicePolyTest.omOk Rel.checkCL
variable (k : c.checkSv (hR true) b cap j p L gh m g = true)
include k
theorem allV {γ : Type} {Q : ℕ} (q : Q ≤ 2 ^ 131) (A : OP _ (Rows.In × TowerProofs.ChildLayoutSteps.Cell) γ) (hQ : ∀ ω, (A.calls (TowerProofs.ChildLayoutSteps.bun.ideal.ans ω)).length ≤ Q) :
    TowerProofs.ChildLayoutSteps.bun.ideal.Pr (fun ω => ¬ AllV c.chid (TowerProofs.ChildLayoutSteps.bun.ideal.log ω A ∅)) ≤ BlakeCipher.ρ * (Q * (1 / 2 ^ 140) + 1 / 2 * Q ^ 2 / 2 ^ 256) :=
  have u := Bool.and_eq_true_iff.1 k; ServiceTables.child_all (pk := c.chid) (Bool.and_eq_true_iff.1 u.1).2 ((ServicePolyTest.omOk_eq _).symm.trans u.2) AgreeCount.mca_hcs q A hQ
theorem tabV {G} (d : AllV c.chid G) : ∃ tb : Asg → ℕ → ℕ → UInt64, ∀ w, w 168 = 1#64 → (∀ i < cap, Leaf.BK (CompiledCircuits.MaskedVerifierText.Hy (TowerProofs.ChildLayoutSteps.prim (· ∈ G))) (RowChecker.blk w i)) → (glueC b).Sat w → let u := wit L decW w
    c.DecSv G (ev w (gh.2.var 247)) (tb w) ∧ ∀ D, svL h (tb w) ⊆ D → CachedHistory.Kid (ox h) c.P true 13 (rt (ox h) ChildRows.KA0 D) (u.w 0) ((range 8).map (frow u)) true := by
  choose! tb t using downSv h (h_nat true) k d
  exact ⟨tb, fun w a b e => (t w a b e).imp_right fun y _ => kid_rt y⟩
end CompiledCircuits.Cfg
#print axioms CompiledCircuits.Cfg.svL_wf
#print axioms CompiledCircuits.Cfg.allV
#print axioms CompiledCircuits.Cfg.tabV
