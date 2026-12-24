import Hiding.Proofs.HopInterface
import Acceptance.AcceptanceProofs.MadeStrings
import LayoutProtocol.HonestProverDefs
/-! The masked prover's strings are functions of the view of the layout protocol. -/
open Finset Polynomial ClaimLayer ClaimLayer.LayerProofs
open scoped Classical
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option maxRecDepth 8000
namespace ByteValidator.Mk
open ApprovalWords SealProver Tables
attribute [local irreducible] tab Xt lag ByteValidator.sum ByteValidator.dot dotAt ubs wbs kws symsGo fit Tables.colW Tables.cx Tables.awAt gatesV geo
structure Sh (T : Tables) (b : Bits) : Prop where
  off : ∀ j c i, j = 55 ∨ 56 + T.g.size ≤ j → b j c i = false
  hi : ∀ j c i n, wideIx (j + 8) c = some n → 128 ≤ n → T.DL ≤ i → b j c i = false
noncomputable def cL {W J : Type} [Fintype W] [Fintype J] (w : W → J → F2[X]) : (W → J → F) →ₗ[F] F[X] where
  toFun γ := comb γ w
  map_add' a b := by simp only [comb, Pi.add_apply, map_add, add_mul, sum_add_distrib]
  map_smul' a b := by simp only [comb, Pi.smul_apply, smul_eq_mul, map_mul, smul_eq_C_mul, mul_sum, mul_assoc, RingHom.id_apply]
noncomputable def nL (n : ℕ) : (ℕ → F) →ₗ[F] F[X] where
  toFun := nvP n
  map_add' a b := by simp only [nvP, Pi.add_apply, map_add, add_mul, sum_add_distrib]
  map_smul' a b := by simp only [nvP, Pi.smul_apply, smul_eq_mul, map_mul, smul_eq_C_mul, mul_sum, mul_assoc, RingHom.id_apply]
theorem cL_eq {W J : Type} [Fintype W] [Fintype J] (w : W → J → F2[X]) (γ) : cL w γ = comb γ w := rfl
theorem nL_eq (n a) : nL n a = nvP n a := rfl
theorem nv_cut {n m} (l : n ≤ m) {a : ℕ → F} (h : ∀ i, n ≤ i → a i = 0) : nvP m a = nvP n a :=
  (sum_subset (range_mono l) fun i _ l => by rw [h i (by simpa using l), map_zero, zero_mul]).symm
attribute [local irreducible] cL nL
variable {T : Tables} (k : T.Ok) (x : Stmt) (b : Bits) (po : ℕ)
theorem comb_gen (g : ℕ → ℕ → F) : cL (SealProver.wR T b) (fun j c => g j c) = nL 1624 fun i => ∑ j ∈ range T.nw, ∑ c ∈ range 64, if b j c i then g j c else 0 := by
  rw [cL_eq, nL_eq]
  simp only [comb, SealProver.wR, nvP, Polynomial.map_sum, map_sum, mul_sum, sum_mul]
  refine Eq.trans (sum_congr rfl fun j _ => sum_comm) (sum_comm.trans (sum_congr rfl fun i _ => ?_))
  rw [Finset.sum_range]
  refine sum_congr rfl fun j _ => ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun c _ => ?_
  cases e : b j c i <;> simp [b2, Xr]
include k
theorem wd_eq (u) : cL (SealProver.wR T b) (T.wd u) = nL 1624 (wide b u) := by
  refine (comb_gen b fun j c => (wideIx (j + 8) c).elim 0 fun i => if i / 128 = u then ze (i % 128) else 0).trans (congrArg _ (funext fun i => ?_))
  rw [wide, sum_eq, ← sum_subset (range_mono (show 56 ≤ T.nw by have := nw_ok k; omega)) fun j _ l => sum_eq_zero fun c _ => by
    rw [show wideIx _ _ = none from Option.eq_none_iff_forall_ne_some.2 fun i h => by have := wide_lt h; simp at l; omega]; simp]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_eq]
  refine sum_congr rfl fun c _ => ?_
  cases wideIx (j + 8) c <;> cases b j c i <;> simp [ze]
theorem gm_eq (r s t) : comb ((Tables.inner x po k).γ (r, s, t)) (SealProver.wR T b) = nvP 1624 ((vm T b r s t)[·]!) := by
  have : (Tables.inner x po k).γ (r, s, t) = (fun (j : Fin T.nw) (c : Fin 64) => if cell T j then (lag r 64)[c.1]! * ((lag s 32)[T.g[j.1 - 56]! % 32]! * (lag t T.m3)[T.g[j.1 - 56]! / 32]!) else 0) +
      (lag t T.m3)[4 * T.be]! • T.wd 0 := funext₂ fun j c => by
    have := k.g (j - 56)
    refine congrArg₂ (· + ·) ?_ (congrArg (· * _) (lag_get' _ (Nat.lt_succ_self _)).symm)
    show (T.cel j c).elim 0 _ = _
    simp only [cel, cell, Bool.and_eq_true, decide_eq_true_eq]
    split; swap; · rfl
    rw [lag_get' _ c.2, lag_get' _ (by omega), lag_get' _ (by unfold m3; omega)]; rfl
  rw [← cL_eq, this, map_add, map_smul, wd_eq k, comb_gen b fun j c => if cell T j then (lag r 64)[c]! * ((lag s 32)[T.g[j - 56]! % 32]! * (lag t T.m3)[T.g[j - 56]! / 32]!) else 0,
    ← map_smul, ← map_add, nL_eq]
  refine nv_congr fun i l => ?_
  rw [vm, tab_get _ l, vv, tab_get _ l]
  simp only [sum_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact congrArg (· + _) (sum_congr rfl fun j _ => sum_congr rfl fun c _ => by cases cell T j <;> cases b j c i <;> rfl)
theorem DL_le : 98 ≤ T.DL ∧ T.DL ≤ 222 ∧ T.DL = 94 + 4 * T.be := by have := k.n; unfold DL m3; omega
theorem g0_all (r) : comb ((Tables.inner x po k).γ0 r) (SealProver.wR T b) = nL 1624 (wide b 1 + ∑ a : Fin 3, ∑ e : Fin 5, co r a ^ (e.1 + 1) • wide b (2 + 5 * a + e)) := by
  have : (Tables.inner x po k).γ0 r = T.wd 1 + ∑ a : Fin 3, ∑ e : Fin 5, co r a ^ (e.1 + 1) • T.wd (2 + 5 * a + e) := funext₂ fun j c => by
    simp only [Pi.add_apply, Finset.sum_apply]; rfl
  simp only [← cL_eq, this, map_add, map_sum, map_smul, wd_eq k]
variable {b} (h : Sh T b)
theorem psi_eq (v : V) (r s t) : psi T v r s t = (Tables.grid x po k).Ψ (r, s, t) (nvP T.DL (v[·]!)) := by
  have a := fin_eq k ⟨#[], #[], #[], #[], #[], r, s, t, 0, 0⟩ x (fun _ _ => rfl) po 0 (v[·]!)
  have c := fin_eq k ⟨#[], #[], #[], #[], #[], r, s, t, 0, 0⟩ x (fun _ _ => rfl) po 0 fun _ => 0
  simp only [zero_mul, sum_const_zero, add_zero, SealProver.nv_zero] at c
  rw [← c] at a
  simp only [Tables.inner, Grid.inner, Grid.fin, Grid.Ψ, map_zero, mul_zero, sum_const_zero, add_zero, add_right_inj] at a
  rw [Grid.Ψ, a, psi, dot_eq]
  exact sum_congr rfl fun j l => by rw [(T.at_get _).2.2.2.2.2.2.2.2.2.1 j (mem_range.1 l), aw]; simp only [(T.wts_is _).La, (T.wts_is _).Lb, (T.wts_is _).Lc]; rfl
include h
theorem g0m (r s t) : comb ((Tables.inner x po k).γ0 (r, s, t)) (SealProver.wR T b) = nvP T.DL ((v0 T (QW T b) r s t)[·]!) := by
  have d := DL_le k
  have z : ∀ u i, 0 < u → T.DL ≤ i → wide b u i = 0 := fun u i l m => by
    simp only [wide, sum_eq]
    refine sum_eq_zero fun j _ => sum_eq_zero fun c _ => ?_
    cases e : wideIx (j + 8) c with
    | none => rfl
    | some n => exact if_neg fun y => by simp only [Bool.and_eq_true, decide_eq_true_eq] at y; rw [h.hi j c i n e (by omega) m] at y; cases y.2
  rw [g0_all k, nL_eq]
  refine (nv_cut (by omega) fun i l => ?_).trans (nv_congr fun i l => ?_)
  · simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, z _ i (by omega : 0 < 1) l, smul_zero, sum_const_zero, add_zero, map_zero, zero_mul,
      fun a e : ℕ => z (2 + 5 * a + e) i (by omega) l]
  · have q : ∀ u < 16, ((QW T b)[u]!)[i]! = wide b (u + 1) i := fun u m => by rw [QW, tab_get _ m, tab_get _ l]
    rw [v0, tab_get _ l, q 0 (by omega), sum_eq, sum_congr (s₁ := range 15) rfl fun e m => by rw [q _ (by have := mem_range.1 m; omega), tab_get _ (mem_range.1 m), pow_eq]]
    simp [Fin.sum_univ_succ, sum_range_succ, co, add_assoc]
theorem ph_eq (n : Cn) (r s t) : Ph T x b (QW T b) n.c r s t = (Tables.inner x po k).Φ (SealProver.wR T b) (T.el n) r s t := by
  have e : ∀ f : ℕ → F, (fun i : ℕ => (tab 1664 fun n => (entIx n).elim 0 f)[i]!) = fun i => (entIx i).elim 0 f := fun f => funext fun i => by
    rw [tab_get']; split; · rfl
    rw [entIx, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; rfl
  refine Eq.trans ?_ ((Tables.inner x po k).last _ _ (r, s, t)).symm
  have c := fin_eq k ⟨#[], #[], n.c, #[], #[], r, s, t, 0, 0⟩ x (fun _ _ => rfl) po ((vm T b r s t)[·]!) fun _ => 0
  simp only [zero_mul, sum_const_zero, add_zero, SealProver.nv_zero] at c
  simp only [Tables.inner, Grid.inner, Grid.fin, Grid.Ψ, map_zero, mul_zero, sum_const_zero, add_zero] at c
  rw [gm_eq k x b po, g0m k x po h, Ph, psi_eq k x po]
  refine congrArg (· + _) (Eq.trans ?_ c.symm)
  simp only [sum_eq, gatesV_eq, e, congrFun (e _)]
  exact congrArg _ (sum_congr rfl fun i m => by rw [tab_get _ (mem_range.1 m), Sym_congr _ _ fun n l => tab_get _ l])
omit k h in
theorem col_ev (p) (j : Fin T.nw) : (ByteValidator.sum 6496 fun I => cf16 b j I * (Xt (wt p) 1 13)[I]!) = ((fR T b j).eval (wtB p) : B16) := by
  rw [fR, nv_eval, sum_eq]; exact sum_congr rfl fun i m => by rw [cB_val, Xt_get _ _ (by have := mem_range.1 m; omega), one_mul]
omit k in
theorem col_eq {s : Str} (ls : s.length = 32) (p t) : T.colB (s ++ (col T b p).drop 32 ++ t) = fun j => (fR T b j).eval (wtB p) := funext fun j => Subtype.ext (by
  have e := col_ev (b := b) p j
  unfold colB
  split_ifs with l
  · rw [col, List.drop_left' (zero_len _), List.append_assoc]; exact (sym_skip _ ls _).trans ((sym_ubs t l (e ▸ Subtype.property _)).trans e)
  · simp [fR, nvP, SealProver.cB, h.off j _ _ (.inr (by unfold ns at l; omega)), b2])
end ByteValidator.Mk
