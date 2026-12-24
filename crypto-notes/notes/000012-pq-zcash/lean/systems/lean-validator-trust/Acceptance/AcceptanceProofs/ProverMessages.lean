import Acceptance.AcceptanceProofs.ProverStrings
/-! All checks on the prover's six messages. -/
open Finset Polynomial ClaimLayer ClaimLayer.LayerProofs
open scoped Classical
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option maxRecDepth 8000
namespace ByteValidator.SealProver
open ApprovalWords Tables
attribute [local irreducible] tab Xt lag ByteValidator.sum dot dotAt ubs wbs kws symsGo fit Tables.colW Tables.cx nvP Phi vv m1 Tables.cn col mz lay first tau kw
variable {T : Tables} (k : T.Ok) (x : Stmt) {bit : ℕ → ℕ → ℕ → Bool} (po : ℕ) (off : ∀ j b i, j < 56 ∨ 56 + T.g.size ≤ j → bit j b i = false)
theorem c0_zero {W J I V : Type} [Fintype W] [Fintype J] [Fintype I] {d} (G : Grid F W J I V d) {w} (h : ∀ r, comb ((G.inner F2).γ0 r) w = 0) : (G.inner F2).c0 w = 0 := by
  simp only [Grid.inner] at h ⊢
  simp only [h, Grid.Ψ, map_zero, mul_zero, sum_const_zero, add_zero]
theorem msg_eq (n) : msg T x bit n 1 = m1 T bit n.M n.a ∧
    msg T x bit n 2 = wbs 316 ((fit 9 fun a => ByteValidator.sum 32 fun b => ByteValidator.sum T.m3 fun d => Phi T x bit n.c (wt a) (wt b) (wt d))[·]!) ∧
    msg T x bit n 3 = wbs 156 ((fit 8 fun b => ByteValidator.sum T.m3 fun d => Phi T x bit n.c n.r0 (wt b) (wt d))[·]!) ∧
    msg T x bit n 4 = wbs T.NP3 ((fit 10 fun d => Phi T x bit n.c n.r0 n.r1 (wt d))[·]!) ∧ msg T x bit n 5 = wbs (1624 + T.DL) ((vv T bit n.r0 n.r1 n.r2).getD · 0) ∧
    msg T x bit n 6 = ubs 7008 ((fit 13 (zv T bit n (kws (m1 T bit n.M n.a) 640)))[·]!) := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
include off
theorem pre {co : Str} (lc : co.length = T.n6) (t : T.cTh co ∉ Sub 64) (wit : (Tables.inner x po k).Wit (wR T bit)) : let n := T.cn co; ∃ P1 P2 P3 z,
    (∀ a, (ByteValidator.sum 32 fun b => ByteValidator.sum T.m3 fun d => Phi T x bit n.c a (wt b) (wt d)) = P1.eval a) ∧ (∀ b, (ByteValidator.sum T.m3 fun d => Phi T x bit n.c n.r0 b (wt d)) = P2.eval b) ∧
    (∀ d, Phi T x bit n.c n.r0 n.r1 d = P3.eval d) ∧
    Checks lay (Tables.inner x po k) (T.el n) P1 P2 P3 (n.r0, n.r1, n.r2) (nvP 1624 ((vv T bit n.r0 n.r1 n.r2)[·]!)) 0 n.th n.xi z ∧
    ∀ p < 2 ^ 16, ∀ (s : Str) t u y, s.length = 32 → T.keep co (s ++ m1 T bit n.M n.a ++ t) y p (col T bit p ++ u) → (mz y).eval (wtB p) = z.eval (wtB p) := by
  intro n
  obtain ⟨e1, h1⟩ := LayerProofs.spec_mod (fun j : Fin 640 => Xr B16 j) (fun _ => Xp_deg _ _) (Xr F 640) ((Xp_monic _).1.map _) (((Xp_monic _).1.natDegree_map _).trans (Xp_monic _).2)
  obtain ⟨o, ho⟩ : ∃ o, Is1 co o := ⟨(e1 (ckw co ·), _), h1 _, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, T.Is6 co c := ⟨((⟨_, deg_iff.2 t⟩, _, _), _), rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨η, d, e, hη⟩ := eta (bit := bit) k (o := o) (M := n.M) (a := n.a) (by rw [ho.1, grad_nv, nv_congr fun j l => T.cn_M co l])
    (ho.2.trans (funext₂ fun j _ => (T.cn_a co j.2).symm))
  have c0 : (Tables.inner x po k).c0 (wR T bit) = 0 := c0_zero (grid x po k) (g0_eq k x po off)
  obtain ⟨P1, P2, P3, z, a1, a2, a3, C, S⟩ := completeS (first k) lay (Tables.inner x po k) tau T.inI (iM k) (N := X ^ 1024) (Ys := fun j => Xr B16 (384 + j)) (monic_X_pow _)
    (by rw [natDegree_X_pow]; omega) (fun j => by rw [natDegree_X_pow]; exact Xp_deg _ _) (by omega) (f := fR T bit) (fun j => nv_deg _ _) pp_eq wit c0 o d e (T.el n) (n.r0, n.r1, n.r2) c
  have D := (grid x po k).sum_D
  rw [g_eq k x po off, g0_eq k x po off, hc.1, hc.2.1, ← cn_th, ← cn_xi] at C
  simp only [← phi_eq k x po off] at a1 a2 a3
  refine ⟨P1, P2, P3, z, fun a => ?_, fun b => ?_, fun d => (a3 d).symm, C, fun p l s t u y ls h => ?_⟩
  · rw [a1, sum_eq]; exact ((D 1 _).trans (sum_congr rfl fun _ _ => by rw [sum_eq]; exact D 2 _)).symm
  · rw [a2, sum_eq]; exact (D 2 _).symm
  · have := keepOk k x po co _ y p _ o c lc l ho hc h
    rw [hη s t ls, col_eq off, ← cn_R] at this
    exact this.2.trans (S _ this.1).2.symm
theorem grp {co : Str} (lc : co.length = T.n6) (t : T.cTh co ∉ Sub 64) (nr : ∀ p < 2 ^ 16, (T.cn co).Mx (Xt (wt p) 1 10) ≠ 0) (wit : (Tables.inner x po k).Wit (wR T bit))
    {s : Str} (ls : s.length = 32) {m tl : ℕ → Str} (hm : ∀ i < 6, m (i + 1) = s ++ msg T x bit (T.cn co) (i + 1) ++ tl i) : let n := T.cn co
    Checks lay (Tables.inner x po k) (T.el n) (nvP 316 (kw (m 2))) (nvP 156 (kw (m 3))) (nvP T.NP3 (kw (m 4))) (n.r0, n.r1, n.r2) (nvP 1624 (kw (m 5)))
      (nvP T.DL fun j => kw (m 5) (1624 + j)) n.th n.xi (mz (m 6)) ∧
    ∀ p < 2 ^ 16, ∀ u y, T.keep co (m 1) y p (col T bit p ++ u) → (mz y).eval (wtB p) = (mz (m 6)).eval (wtB p) := by
  obtain ⟨P1, P2, P3, z, a1, a2, a3, C, kp⟩ := pre k x po off lc t wit
  have kn := k.n
  have dz : z.degree < (7008 : ℕ) := by have := C.dz; rwa [rankF] at this
  have lt : ∀ {P : F[X]} {a b : ℕ}, P.natDegree ≤ a → a < b → P.degree < b := fun h l => degree_le_natDegree.trans_lt (Nat.cast_lt.2 (h.trans_lt l))
  have h1 := hm 0 (by omega); have h2 := hm 1 (by omega); have h3 := hm 2 (by omega); have h4 := hm 3 (by omega); have h5 := hm 4 (by omega); have h6 := hm 5 (by omega)
  simp only [msg_eq, Nat.reduceAdd] at h1 h2 h3 h4 h5 h6
  have e6 : mz (m 6) = z := by
    rw [h6]
    refine (mz_ubs ls (cf B16 · z) _ fun i l => ((fit_eq (P := z.map (algebraMap B16 F)) (by omega) ((degree_map_le.trans_lt dz).trans_le (Nat.cast_le.2 (by omega)))
      (fun p l => ?_) (by omega)).trans (cf_map _ _))).trans (nv_cf dz)
    rw [zv, sy_tau]
    generalize hc : tau _ = c0
    obtain ⟨y, hy⟩ := const6 c0
    refine (congrArg Subtype.val ((hy _).symm.trans (kp p (by omega) (zero 32) [] [] y (zero_len _) ?_))).trans (eval_map_apply (algebraMap B16 F) (wtB p)).symm
    simp only [Tables.keep, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, List.append_nil, List.drop_left' (zero_len 32), mz_dot, hy]
    exact ⟨⟨inv_of (by rw [cn_th]; exact deg_iff.2 t), nr p (by omega)⟩, low_of hc.symm⟩
  have sz : ∀ a b d, (vv T bit a b d).size = 1624 := fun _ _ _ => by unfold vv; exact tab_size _ _
  have e2 := nv_fit (n := 9) (k := 316) (a := kw (m 2)) (by omega) (by omega) (lt (a := 315) C.d1 (by omega)) (fun p _ => a1 _) fun i l => h2 ▸ kw_wbs ls _ _ l
  have e3 := nv_fit (n := 8) (k := 156) (a := kw (m 3)) (by omega) (by omega) (lt (a := 155) C.d2 (by omega)) (fun p _ => a2 _) fun i l => h3 ▸ kw_wbs ls _ _ l
  have e4 := nv_fit (n := 10) (k := T.NP3) (a := kw (m 4)) (by omega) (by unfold NP3 m3; omega) (lt (a := 5 * (4 * T.be)) C.d3 (by unfold NP3 m3; omega)) (fun p _ => a3 _)
    fun i l => h4 ▸ kw_wbs ls _ _ l
  have e5 : ∀ i < 1624 + T.DL, kw (m 5) i = _ := fun i l => h5 ▸ (kw_wbs ls _ _ l).trans (getD0 _ _)
  intro n
  rw [e2, e3, e4, e6, nv_congr (n := 1624) fun i l => e5 i (by omega), nv_congr (n := T.DL) fun i l => (e5 _ (by omega)).trans (get_ge (by rw [sz]; omega)), nv_zero, h1]
  exact ⟨C, fun p l u y => kp p l s _ u y ls⟩
end ByteValidator.SealProver
