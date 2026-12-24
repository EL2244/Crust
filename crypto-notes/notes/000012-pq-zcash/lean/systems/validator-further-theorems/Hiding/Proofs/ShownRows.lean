import Hiding.Proofs.ExactHop
/-! What prover and simulator show meets V's rows. -/
open Finset Polynomial ClaimLayer ClaimLayer.LayerProofs
open scoped Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxRecDepth 8000
namespace ByteValidator.Mk
open ApprovalWords SealProver Tables
attribute [local irreducible] tab Xt lag ByteValidator.sum ByteValidator.dot dotAt symsGo fit Tables.colW Tables.cx nvP Ph vm v0 QW mz lay first tau zv le zero H Tables.aw Tables.cn kws
variable {T : Tables} (k : T.Ok) {x : Stmt} {b : Bits} {po : ℕ}
/-- Rows that may be shown under the coins co. -/
def Fit (x : Stmt) (po : ℕ) (co : Str) (b : Bits) : Prop := Sh T b ∧ Sum0 k x po (T.el (T.cn co)) b
theorem fit_real (B : Blind (T := T)) {w : Bits} (off : ∀ j c i, cell T j = false → w j c i = false) (wit : (Tables.inner x po k).Wit (SealProver.wR T w)) (co τ) :
    Fit k x po co (real T w τ) := let h := st_real k x po B off wit τ.2 _ 0; ⟨h.1.xr (sh_mask k _), h.2.2.mask k x po B _⟩
theorem fit_sim (B : Blind (T := T)) (N : T.NPW = 113) (lt : po < 2 ^ 14464) (co τ) : Fit k x po co (sim T x po co τ) :=
  let h := st_sim k x po B N lt co; ⟨h.1.xr (sh_mask k _), h.2.2.mask k x po B _⟩
theorem shown_len (co) {i} (l : i < 6) : ((shown T x b).2 co (i + 1)).length = 16 * [640, 316, 156, T.NP3, 1624 + T.DL, 876][i]! := by
  interval_cases i <;> simp only [shown, msg_eq, m1, Nat.reduceAdd, wbs_len, ubs_len] <;> rfl
theorem shown_col (h : Sh T b) (p) : ((shown T x b).1 p).length = 2 * T.ns ∧ ∀ j < T.ns, j = 55 ∨ 56 + T.g.size ≤ j → sl ((shown T x b).1 p) (2 * j) 2 = zero 2 := by
  simp only [shown, col, List.drop_left' (zero_len 32)]
  refine ⟨ubs_len .., fun j l o => ?_⟩
  rw [← List.append_nil (ubs _ _), ubs, sl_flat (fun _ => le_len _ _) _ _ l, sum_eq, sum_eq_zero fun I _ => by simp [cf16, sum_eq, h.off j _ _ o], ← phiE_symm, map_zero]
  exact le_zero 2
theorem Plain.okW {i : Item} (P : Plain T (i.co.take T.n6)) {a} (pl : ∀ q : ℕ, (i.pl T)[q]! = (places a)[q]!) : T.okW i ∧ ∀ q < 40, (i.pl T)[q]! < 2 ^ 16 := by
  have lt : ∀ q < 40, (i.pl T)[q]! < 2 ^ 16 := fun q l => by have := places_rng a l; rw [pl]; omega
  simp only [Tables.okW, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, bne_iff_ne]
  exact ⟨⟨inv_of (by rw [cn_th]; exact deg_iff.2 P.th), fun q l => ⟨pl q ▸ places_rng a l, P.root _ (lt q l)⟩⟩, lt⟩
theorem madeM (N : T.NPW = 113) {i : Item} (P : let co := i.co.take T.n6; co.length = T.n6 ∧ T.cTh co ∉ Sub 64 ∧ ∀ p < 2 ^ 16, (T.cn co).Mx (Xt (wt p) 1 10) ≠ 0) (ok : T.okW i ∧ ∀ q < 40, (i.pl T)[q]! < 2 ^ 16) (h : Fit k i.st po (i.co.take T.n6) b)
    {c1 rt s : Str} (len : 1760 ≤ c1.length) (e : poOf c1 rt = po) (ls : s.length = 32) {m : ℕ → Str} (hm : ∀ j < 6, ∃ t, m (j + 1) = s ++ (shown T i.st b).2 i.co (j + 1) ++ t) :
    let G := T.gw T.pre i; Alg T (G.w[·]!) c1 rt m ∧ ∀ q < 40, ∀ s' u : Str, s'.length = 32 →
      ColOk T (fun j => G.w[T.PC + 64 * T.NB * q + j]!) (G.p q) (m 1) (m 6) (s' ++ (shown T i.st b).1 (i.pl T)[q]! ++ u) := by
  intro G
  obtain ⟨C⟩ := cs_ex P.2.1
  obtain ⟨η, P1, P2, P3, z, -, ⟨-, g2, g3, g4, g5, g6⟩, d0, K, kp⟩ := grp k i.st po h.1 P.1 P.2.1 P.2.2 h.2 C ∅
  choose! tl hm using fun j l => (hm j l).imp fun t e => e.trans (congrArg (s ++ · ++ t) (msg_take i.st i.co l))
  have kn := k.n
  have lt : ∀ {P : F[X]} {a b : ℕ}, P.natDegree ≤ a → a < b → P.degree < b := fun h l => degree_le_natDegree.trans_lt (Nat.cast_lt.2 (h.trans_lt l))
  have w : ∀ {j n f}, j < 6 → msg T i.st b (T.cn (i.co.take T.n6)) (j + 1) = wbs n f → ∀ a < n, kw (m (j + 1)) a = f a := fun l g a o => by rw [hm _ l, g, kw_wbs ls _ _ o]
  have e6 : mz (m 6) = z := by rw [hm 5 (by omega), g6, mz_ubs ls _ _ fun _ _ => rfl, nv_cf (by have := K.dz; rwa [rankF] at this)]
  refine ⟨alg k _ i.st (fun j l => (gw_low _ (by have := T.PC_ge; omega)).trans (if_neg (by omega))) N len ?_, fun q l s' u ls' => ?_⟩
  · rw [e, e6, nv_congr (w (j := 1) (by omega) g2), nv_congr (w (j := 2) (by omega) g3), nv_congr (w (j := 3) (by omega) g4),
      nv_congr (n := 1624) fun a o => (w (j := 4) (by omega) g5 a (by omega)).trans (if_pos o),
      nv_congr (n := T.DL) fun a o => (w (j := 4) (by omega) g5 _ (by omega)).trans ((if_neg (by omega)).trans (by rw [Nat.add_sub_cancel_left])),
      nv_cf (lt (a := 315) K.d1 (by omega)), nv_cf (lt (a := 155) K.d2 (by omega)), nv_cf (lt (a := 5 * (4 * T.be)) K.d3 (by unfold NP3 m3; omega)), nv_cf K.dv, nv_cf d0]
    exact K
  · have y : ∀ m, ∑ j ∈ range 7008, sym m (32 + 2 * j) * G.p q j = _ := fun m => (sum_congr rfl fun j u => by
      rw [GW.p, if_pos (mem_range.1 u), show G.y[q]! = wt (i.pl T)[q]! from tab_get _ l]).trans (mz_sum m _)
    rw [ColOk, y, e6]
    refine low_of ?_
    generalize hc : tau _ = c0
    obtain ⟨n, hy⟩ := const6 c0
    exact (kp _ (ok.2 q l) s s' _ u n ls ls' (keep_of k ok.1 l (by rw [← show m 1 = _ from hm 0 (by omega), ColOk, y, hy]; exact low_of hc.symm))).symm.trans (hy _)
end ByteValidator.Mk
#print axioms ByteValidator.Mk.madeM
