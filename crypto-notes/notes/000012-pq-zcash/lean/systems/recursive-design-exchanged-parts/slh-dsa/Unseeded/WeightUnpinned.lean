import RecursiveVerifier.TextClosing
/-! wp_weight, for any point of the right length. -/
set_option linter.deprecated false
namespace RecursiveVerifier.NodeText
open CompiledCircuits TowerField Leaf Finset
open TowerProofs (mle trunc push)
variable {ρ : Env} {B : ℕ → Cu → Prop} {S : Shp} {mb : ℕ → ℕ → ℕ → Bool} {Mg : ℕ → ℕ → ℕ → FF} {f : Fo} {o : Op} {dm : ℕ} {rp rw : List E} {v2 : E}
/-- sizes that the narrow text relies on -/
def FitU (S : Shp) : Prop := S.k0 = 6 ∧ 42 < S.R ∧ S.R ≤ 64 ∧ 6 < S.nb ∧ S.nb ≤ 20 ∧ (S.zk = false → S.ns = 0)
instance (S) : Decidable (FitU S) := by unfold FitU; infer_instance
variable (ρ S o) in
def RowOk : Prop := o.rr.length = S.k0 ∧ fn ρ o.c0 = trunc S.R (TowerProofs.eqT (vs ρ o.rr)) ∧ (o.P.filter (!·.1)).length = 2 * S.k0
theorem wp_weightU (h : FitU S) (hf : FoOk ρ S mb f) (ho : RowOk ρ S o) (lp : rp.length = 2 + S.nb) (e' : rw = rp.take (8 - S.k0) ++ o.rr ++ rp.drop (8 - S.k0)) :
    Wp ρ B (weight (sp S dm) f o rp rw v2) fun a => V2 ρ S mb Mg f rw v2 → ∀ l, (S.zk → l = padv ρ (f.P ++ o.P) (padTable ρ S mb f)) → ev ρ a = mle (vs ρ rp) fun i =>
      ev ρ o.l3 * mle (vs ρ o.rr) (fun r => tabA ρ S mb Mg f ((S.builtIop mb).ix i r)) + if S.zk then push (range l.length) (l.getD · 0) (fun j => some (RecursiveVerifier.pos j)) i else 0 := by
  obtain ⟨k6, R1, -, n6, n20, -⟩ := h
  have lw : rw.length = S.nb + 8 := by simp [e', ho.1, lp, k6]; omega
  have lc : (f.rl ++ f.xz.drop 8).length = S.nb + 8 := by simp [hf.rl, hf.xz]; omega
  have ew : vs ρ rw = (S.builtIop mb).rw (vs ρ rp) (vs ρ o.rr) := by simp only [e', vs_app, vs_take, vs_drop]; rfl
  have p7 : 2 ^ 7 ≤ 2 ^ S.nb := Nat.pow_le_pow_right two_pos n6
  unfold weight
  wp wp_prod _ with y1, e1; wp wp_eqAt _ (by rw [List.length_drop, lw, show S.nb + 8 - 3 = S.nb + 5 from rfl, pow_add]; simp only [sp, k6]; split <;> omega) with y2, e2
  wp wp_mul _ _ with y3, e3; wp wp_mad _ _ _ with y4, e4; wp wp_mul _ _ with y5, e5
  wp wp_gho (wp_eqAt _ (Nat.two_pow_pos _)) with y, ey; wp wp_gho (wp_eqAt _ (Nat.two_pow_pos _)) with zh, ez; wp wp_gho <| wp_eqAt _ (by rw [show ((rw.drop ((sp S dm).k0 + 5)).take 3).length = 3 by simp [sp, lw, k6]; omega]; decide) with y6, e6; wp wp_gho (wp_mul _ _) with ih, ei
  wp wp_ring (s := sp S dm) _ lw 64 0 _ _ (fun i _ => (pow_one _).symm) with y7, e7
  wp wp_gho (wp_eqT _ (by decide)) with et, ⟨-, ee⟩; wp wp_mz0 _ _ with y8, e8; wp wp_mz0 _ _ with y9, e9; wp wp_mz _ _ _ with z1, u1; wp wp_gho (wp_horner _ _) with z2, u2
  replace ee : fn ρ et = TowerProofs.eqT ((vs ρ rp).take 8) := by rw [ee, vs_take]; funext i; unfold trunc; split; rfl; exact (eq_hi _ _ (by rw [show ((vs ρ rp).take 8).length = 8 by simp [lp]; omega]; omega)).symm
  wp wp_gho <| wp_pads et _ _ (padTable ρ S mb f) (by
    rw [padTable, pdot_skip, dv_cons, u2, hf.s6.1, len_R, fn_R, dv_nil, add_zero, sum_congr rfl fun j m => by rw [trunc, if_pos (mem_range.1 m), ← pos_skip (mem_range.1 m), ← fn.eq_1]]) with z3, u3
  wp wp_gho (wp_mul _ _) with z4, u4
  refine (wp_mz _ _ _).mono fun a u v l hl => ?_
  have ft : (S.builtIop mb).Fit (frM S mb Mg) (vs ρ f.xz) (vs ρ f.rl) (ev ρ f.l2) 1 l 42 := Shp.fit mb Mg k6 n6 (by simp [hf.xz]) (by simp [hf.rl]) (by
    split
    · next z => rw [hl z, padv, (pdot_ops (ev ρ) (fun _ => 0) _ _).2, List.filter_append, List.length_append, hf.P, ho.2.2]; simp [padTable]; omega
    · next z => exact ⟨hf.l2 (by simpa using z), rfl⟩)
  have w := NarrowIop.wt_uni (ev ρ f.mu) (ev ρ f.al) (ev ρ o.l3) (fun j => if j < 32 then ev ρ f.g0 else ev ρ f.g1) ft (rp := vs ρ rp) (rr := vs ρ o.rr) (by simp [lp, k6]) (by simp [ho.1])
  refine Eq.trans ?_ w.symm
  rw [← ew, show (frM S mb Mg).v2 _ _ _ _ = ev ρ v2 from (Fr.v2_eq ..).trans v.symm, sum_congr rfl fun j _ => congrArg (· * _) (Fr.rg_uni (frM S mb Mg) _ _ hf.l2 j)]
  have x1 : ev ρ y1 = Fr.eqp ((vs ρ f.xz).take 3) ((vs ρ rw).take 3) := by
    rw [e1, eqPad_eq, eqp_zip, ← vs_take, ← vs_take, vs_eq, vs_eq, show (rw.take 3).length = (f.xz.take 3).length by simp [lw, hf.xz], zw_R]; simp only [add_right_comm]
  have x7 : ∀ j, List.zipWith (fun x y => 1 + x + y) ((vs ρ f.rl ++ (vs ρ f.xz).drop 8).map (· ^ 2 ^ j)) (vs ρ rw) = R (S.nb + 8) fun b => 1 + fn ρ (f.rl ++ f.xz.drop 8 ++ [if S.zk then y else Z, f.l2, f.g1, f.g0]) b ^ 2 ^ j + fn ρ rw b := fun j => by
    rw [← vs_drop, ← vs_app, vs_eq, vs_eq rw, map_R, lc, lw, zw_R]; exact R_cg fun b m => by rw [fn_app _ [_, _, _, _], if_pos (by omega)]
  have x8 : ∀ i, fn ρ (f.rl ++ f.xz.drop 8 ++ [if S.zk then y else Z, f.l2, f.g1, f.g0]) (S.nb + (8 + i)) = fn ρ [if S.zk then y else Z, f.l2, f.g1, f.g0] i := fun i => by rw [fn_app, if_neg (by omega), lc]; congr 1; omega
  have x9 : fn ρ o.c0 42 = TowerProofs.eqT (vs ρ o.rr) 42 := by rw [ho.2.1]; exact if_pos R1
  simp only [sp, zero_add, vs_drop, vs_take, vs_app, k6, ee, ← fn.eq_1, apply_ite (fn ρ _), x8 0, x8 1, x8 2, x8 3, fn_zero, fn_succ, apply_ite (ev ρ), ev_Z, Nat.reduceSub, Nat.reducePow, Nat.reduceDiv, Nat.reduceAdd, x9] at e2 ey ez e6 e7 e8 e9 u3 u
  rw [u, u1, e9, e8, e7, e5, e4, e3, x1, e2, u4, u3, ei, e6, ez, ey, hf.a8, hf.s0]
  simp only [x7, k6, Nat.reduceAdd, Nat.reducePow]
  cases z : S.zk
  · simp only [Bool.false_eq_true, if_false]
  · simp only [if_true, hl z]
end RecursiveVerifier.NodeText
