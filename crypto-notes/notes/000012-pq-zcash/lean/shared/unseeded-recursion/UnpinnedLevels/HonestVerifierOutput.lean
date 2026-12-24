import UnpinnedLevels.HonestTableNamed
/-! The honest log, unpinned shapes: output and roots of the verifier, read off the run. -/
set_option linter.deprecated false
namespace RecursiveGate
open TowerProofs TowerField RecursiveVerifier RecursiveVerifier.WholeMessageStep
variable {α : Type} {G : Sg} {W b : List K} {j : ℕ} {ρ : List Rows.D} {a : α} {h : Hv} {e l3 : List K} {w : Shw}
theorem tc_sr2 {g} : ∀ n {c l f W b j}, b = W ∨ 0 < n → Tc G ((sr dE (chF g) n c l).andThen f) W b j ρ a → ∃ o V, o.1 = cnf G (min g 1) j n ∧ Tc G (f o) V V (j + n) ρ a
  | 0, _, _, _, _, _, _, .inl rfl, h => ⟨_, _, rfl, h⟩
  | n + 1, _, _, _, _, _, j, _, h => by
    rw [sr] at h; obtain ⟨c, y, V, e, ⟨⟩, h⟩ := tc_chal (tc_s h); rw [bat] at h; obtain ⟨o, V, u, h⟩ := tc_sr2 n (.inl rfl) h
    refine ⟨_, V, ?_, by rw [add_comm n, ← add_assoc]; exact h⟩
    simp only [u, cnf, Rn, List.range_succ_eq_map, List.map_cons, List.map_map, Function.comp_def, add_zero, cn, gd e, add_assoc, add_comm 1]
theorem tc_opu (r) : ∀ {n : Ln} {de l V A v c W ρ} {φ : _ → α}, h.OfU G (min w.s.gf 1) r n.k (l + 1) c → Tc G ((w.pU.opu ch (r.map (·.lw dE)) (n.lw de) l V A v).bind fun k => .ret (φ k)) W W c ρ a →
    (∀ j < r.length, ρ[j]? = some (h.rt (l + 1 + j))) ∧ a = φ (h.cl r (l + 1), h.g) := by
  induction' r with m r ih <;> rintro n de l V A v c W ρ φ f t <;> simp only [List.map_cons, List.map_nil, Pn.opu, ask, IOP.bind, then_bind, readF_bind, bind3] at t
  · rw [Tc] at t; obtain ⟨_, _, _, e2, -, t⟩ := tc_chal t; rw [IP.andThen] at t; obtain ⟨_, t⟩ := tc_rd _ t; obtain ⟨_, _, _, -, t⟩ := tc_sr _ t
    rw [Hv.OfU, gd e2] at f; split at t; exacts [⟨nofun, by rw [f]; exact Eq.symm t⟩, t.elim]
  obtain ⟨_, _, rfl, e1, t⟩ := t; obtain ⟨_, _, _, e2, -, t⟩ := tc_chal t; replace t := tc_s t; rw [IP.andThen] at t; obtain ⟨_, _, _, -, -, t⟩ := tc_chal t; rw [IP.andThen] at t
  obtain ⟨_, t⟩ := tc_rd _ t; obtain ⟨q, _, u, t⟩ := tc_sr2 _ (.inl rfl) t; obtain ⟨f1, f2, f⟩ := f
  rw [gd e2, ← e1 (List.getElem?_eq_some_iff.1 e2).1] at f1; rw [Hv.cl, f2, ← u]
  exact (ih (φ := fun k => φ (q.1 :: k.1, k.2)) f t).imp_left fun a j v => by cases j; exact congrArg some f1.symm; rw [← add_assoc, add_right_comm]; exact a _ (Nat.lt_of_succ_lt_succ v)
theorem tc_zU {mb c f} (t : Tc G (((w.bU mb).z3 c).andThen f) W W j ρ a) : ∃ y V, y.1 = (if w.s.zk then cn G j (min w.s.gf 1) else 1) ∧ Tc G (f y) V V (j + w.s.zk.toNat) ρ a := by
  unfold NarrowIop.z3 at t; by_cases z : w.s.zk
  · rw [if_pos z] at t ⊢; obtain ⟨c, _, _, e, ⟨⟩, t⟩ := tc_chal (tc_s t); rw [show w.s.zk.toNat = 1 by rw [z]; rfl]; exact ⟨(el c _, _), _, by rw [cn, gd e], t⟩
  · rw [if_neg z] at t ⊢; rw [show w.s.zk.toNat = 0 by simp [z]]; exact ⟨(1, _), _, rfl, t⟩
theorem vU_read {kl F} {o : Ov} (k : w.okU) (p : 0 < w.s.k0) (f : h.Un e l3 w G) (t : Tc G (w.VU kl F) W b 0 ρ o) : (∀ j ≤ w.ls.length, ρ[j]? = some (h.rt j)) ∧ OutU h e l3 w o := by
  obtain ⟨f1, f2, f3, f4, f⟩ := f; have r := k.2.1.1; unfold Shw.VU at t; unfold aU at f3 f4 f; unfold OutU
  by_cases y : w.s.k0 = 7
  · have z := (if_pos y).mp k.2.2; rw [if_pos y] at t f3 f ⊢; rw [z.1] at f f2
    simp only [Pn.VU, IOP.bind, then_bind, bind3] at t
    obtain ⟨_, V, -, d, _, rfl, e0, t⟩ := t; obtain ⟨x, _, _, _, t⟩ := tc_cn (cn_frontW _ r6_ok.1 _) t; obtain ⟨_, x⟩ := x (by omega)
    rw [show _ + (_ + 32 + 1) = 2 * w.s.nb + 23 by have := z.2.1; simp; omega] at t; obtain ⟨q, _, u, t⟩ := tc_sr2 _ (.inr (r ▸ p)) t; rw [← r] at f f3 ⊢; obtain ⟨v, rfl⟩ := tc_opu _ f t
    exact ⟨fun j m => by cases j; exacts [by rw [f1, show G.getD 1 default = _ from gd x, e0 (List.getElem?_eq_some_iff.1 x).1]; rfl, (v _ m).trans (by rw [add_comm])], f2.symm, by rw [f3, ← u]; rfl, rfl⟩
  rw [if_neg y] at t f3 f4 f ⊢
  simp only [NarrowIop.VU, IOP.bind, then_bind, bind3, bat] at t
  obtain ⟨_, V, -, d, _, rfl, e0, t⟩ := t; rw [Tc] at t; obtain ⟨x, _, _, _, t⟩ := tc_cn (cn_front _ r6_ok.1 _) t; obtain ⟨_, x⟩ := x (by omega)
  obtain ⟨q, _, u, t⟩ := tc_sr2 _ (.inr p) t
  rw [show 0 + 1 + (19 + w.s.nb + 2 * w.s.zk.toNat + 1) = 21 + w.s.nb + 2 * w.s.zk.toNat by omega] at t u
  generalize 21 + w.s.nb + 2 * w.s.zk.toNat = c at *
  obtain ⟨z, _, s, t⟩ := tc_zU t; rw [← f4] at s; rw [IP.andThen] at t
  obtain ⟨v, rfl⟩ := tc_opu _ f t; rw [gd x] at f1 f2
  exact ⟨fun j m => by cases j; exacts [by rw [f1, e0 (List.getElem?_eq_some_iff.1 x).1]; rfl, (v _ m).trans (by rw [add_comm])], f2.symm, by rw [f3, ← u, ← s]; rfl, rfl⟩
#print axioms vU_read
end RecursiveGate
