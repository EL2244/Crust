import Proofs.HostPlan
import HostPrograms.BundlePlan
/-! Lemmas on load, account addresses and page. -/
set_option linter.deprecated false
namespace PrimeDesign.ScreenTakes
open PlanSweep
variable {E : Env} {C : Ev → Prop} {Q : Kem} {c : Cfg}
theorem load_open {d y} (h1 : Ok E C (load d) y) : ∃ k, Hs E C .wf [d.sd, num 19, d.text, d.label, num d.alg, num d.copy.isSome.toNat] k ∧ y.1.key = d.kg k ∧ y.2.alg = d.alg ∧
    (d.copy = none ∧ y.2 = y.1.acct ∧ Hs E C .wf [d.sd, num 20, d.text, d.label, num d.alg, num 0] y.2.vr ∨ ∃ ps ls, d.copy = some (y.2.t, y.2.ks, ps) ∧
      Ok E C (y.2.ks.mapM leaf) ls ∧ Hs E C .wf (0 :: num 22 :: d.text :: d.label :: num d.alg :: num y.2.t :: (ls ++ ps)) y.2.vr) := by
  simp only [load, F, ok_bind, ok_h] at h1
  obtain ⟨k, a, v, b, h1⟩ := h1
  refine ⟨k, a, ?_⟩
  cases e : d.copy <;> simp only [e, ok_bind, ok_need, ok_pure, ok_h] at h1 b
  · obtain ⟨_, _, rfl⟩ := h1; exact ⟨rfl, rfl, .inl ⟨rfl, rfl, b⟩⟩
  · obtain ⟨_, _, _, _, ls, f, w, g, rfl⟩ := h1; exact ⟨rfl, rfl, .inr ⟨_, ls, rfl, f, g⟩⟩
theorem q_load (d) : Quiet E (load d) := by unfold load F leaf; dsimp only; cases d.copy <;> dsimp only <;> quiet
theorem addr_run {a : Acct} {w} (h1 : Ok E A a.avk w) (j) : ∃ u, Ok E A (a.addr j) u := by
  simp only [Acct.addr, ok_bind, ok_pure, ok_h, hs_all]; exact ⟨_, _, h1, _, rfl, _, rfl, _, rfl, _, rfl, rfl⟩
theorem addr_inj (g : Good E C) {a b : Acct} {i j p q} (h1 : Ok E C (a.addr i) p) (h2 : Ok E C (b.addr j) q) (e : p.2.2 = q.2.2) : a = b ∧ i = j := by
  simp only [Acct.addr, ok_bind, ok_pure, ok_h] at h1 h2
  obtain ⟨_, a1, _, a2, _, a3, _, _, _, a5, rfl⟩ := h1
  obtain ⟨_, b1, _, b2, _, b3, _, _, _, b5, rfl⟩ := h2
  cases e
  cases (List.cons.inj (g.hs a5 b5).2).1
  have := (g.hs a3 b3).2; simp only [List.cons.injEq, and_true] at this; obtain ⟨rfl, rfl⟩ := this
  exact ⟨AuthorityProofs.avk_inj g a1 b1, (List.cons.inj (List.cons.inj (g.hs a2 b2).2).2).1⟩
attribute [local irreducible] Acct.addr Quiet in
theorem q_page (a j) : Quiet E (page Q a j) := by unfold page keys F; dsimp only; quiet'
end PrimeDesign.ScreenTakes
