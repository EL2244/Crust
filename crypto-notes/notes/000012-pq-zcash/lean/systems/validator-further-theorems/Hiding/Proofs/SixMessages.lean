import Hiding.Proofs.MaskedView
/-! The six messages, from the view; they pass all checks. -/
open Finset Polynomial ClaimLayer ClaimLayer.LayerProofs
open scoped Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxRecDepth 8000
namespace ClaimLayer.LayerProofs
variable {F B K W L G V J I V' : Type} [Field F] [Field B] [Field K] [Algebra F B] [Algebra F K] [Algebra B K] [IsScalarTower F B K] [Fintype F] [Fintype B]
  [Fintype K] [Fintype W] [Fintype L] [Fintype V] [Fintype J] [Fintype I] [Fintype V'] {s dl dd μ k₀ : ℕ}
theorem completeZ (x : First B K W L G V s dd) (y : Layout F B J μ k₀) (n : Inner F K W J I V' dl) (τ : K →ₗ[B] B) (𝓘 : Finset W) (iM : W) {N : K[X]} {Ys : Fin s → B[X]}
    (hN : N.Monic) (hk : s ≤ μ * k₀) {f : W → B[X]} (hf : ∀ i, (f i).degree < (μ * k₀ : ℕ)) {w} (hp : y.pp f = w) {l}
    (h0 : n.c0 w + ∑ ι, monv (n.lam ι) l * n.lhs ι w = ∑ ι, monv (n.lam ι) l * n.y ι) (o : Coin1 K V s) {η : K[X]} (d : η.degree < s)
    (e : AdjoinRoot.mk _ η = dot (AdjoinRoot.root _) (x.ψ o) f) (r) (c : Coin6 F B K 𝓘 s) {π} (h6 : pol π = Mod o.1 * grad Ys c.1.2.2 /ₘ N) (T) :
    let v := fullView x y n τ 𝓘 iM o l r ((c.1.1, c.1.2.1, π), c.2) T f; let z := v.2.2.2.1 - shift τ o.1 π η (y.m c.1.1.1)
    (∃ P₁ P₂ P₃, (∀ a, P₁.eval a = v.1.1 a) ∧ (∀ b, P₂.eval b = v.1.2.1 b) ∧ (∀ c, P₃.eval c = v.1.2.2 c) ∧ Checks y n l P₁ P₂ P₃ r v.2.1.1 v.2.1.2 c.1.1.1 c.1.2.1 z) ∧
      ∀ a, (Mod o.1).eval (algebraMap B K a) ≠ 0 → ST x y n τ 𝓘 iM N Ys o η r c z a fun i => (f i).eval a := by
  subst hp
  have hp : y.pp f = fun i => y.cmp (f i) := funext fun i => funext fun j => y.pr_fix _ (y.cmp_deg j _ _ (hf i))
  obtain ⟨P₁, d1, e1⟩ := sum_poly (n.D 1) fun b => sum_poly (n.D 2) fun c => n.deg0 (y.pp f) l b c
  obtain ⟨P₂, d2, e2⟩ := sum_poly (n.D 2) fun c => n.deg1 (y.pp f) l r.1 c
  obtain ⟨P₃, d3, e3⟩ := n.deg2 (y.pp f) l r.1 r.2.1
  obtain ⟨a1, a2⟩ := honest_agrees (t := AdjoinRoot.root (Mod o.1)) (ψ := x.ψ o) (m := y.m c.1.1.1) (δ := Module.finrank F K * μ) f hf
    (by rw [Layout.m, lift_deg, c.1.1.2]) (R'_deg y 𝓘 iM (n.γ r + c.1.2.1 • n.γ0 r) c.1.1 c.2) (piOf τ o.1 π)
  refine ⟨⟨P₁, P₂, P₃, e1, e2, e3, (spec_checks y n hk τ o.1 π d _ _ _ _ _ _ _ _ _ _).1 ?_⟩,
    fun a ha => (spec_test x o τ hN _ η _ h6 _ _ _ a _).2 (by rw [sub_add_cancel, e]; exact a2 a ((free_iff _ _).2 ha))⟩
  rw [sub_add_cancel]
  refine ⟨d1, d2, d3, comb_deg _ fun i j => y.pr_deg _, comb_deg _ fun i j => y.pr_deg _, a1, ?_, ?_, ?_, (e3 _).trans (n.last _ l r), ?_⟩
  · simp only [e1, n.grid, h0]
  · simp only [e1, e2]
  · simp only [e2, e3]
  · simp only [fullView, view]; rw [zOf, rd_R, comb_lin, hp]
end ClaimLayer.LayerProofs
namespace ByteValidator.Mk
open ApprovalWords SealProver Tables
attribute [local irreducible] tab Xt lag ByteValidator.sum ByteValidator.dot dotAt ubs wbs kws symsGo fit Tables.colW Tables.cx nvP Ph vm v0 QW m1 Tables.cn mz lay first tau kw
variable {T : Tables} (k : T.Ok) (x : Stmt) {b : Bits} (po : ℕ) {co : Str}
theorem msg_eq (n) : msg T x b n 1 = m1 T b n.M n.a ∧
    msg T x b n 2 = wbs 316 ((fit 9 fun a => ByteValidator.sum 32 fun c => ByteValidator.sum T.m3 fun d => Ph T x b (QW T b) n.c (wt a) (wt c) (wt d))[·]!) ∧
    msg T x b n 3 = wbs 156 ((fit 8 fun c => ByteValidator.sum T.m3 fun d => Ph T x b (QW T b) n.c n.r0 (wt c) (wt d))[·]!) ∧
    msg T x b n 4 = wbs T.NP3 ((fit 10 fun d => Ph T x b (QW T b) n.c n.r0 n.r1 (wt d))[·]!) ∧
    msg T x b n 5 = wbs (1624 + T.DL) ((vm T b n.r0 n.r1 n.r2 ++ v0 T (QW T b) n.r0 n.r1 n.r2)[·]!) ∧
    msg T x b n 6 = ubs 7008 ((fit 13 (zv T b n (kws (m1 T b n.M n.a) 640)))[·]!) := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
/-- The coins of co: o, c and π, with the facts that tie them to co. Their view of rows f is Cs.view. -/
structure Cs (T : Tables) (co : Str) where
  o : Coin1 F Unit 640
  c : Coin6 F2 B16 F T.inI 640
  π : Fin 640 → F
  ho : Is1 co o
  hc : T.Is6 co c
  hπ : pol π = Mod o.1 * grad (fun j : Fin 640 => Xr B16 (384 + j)) c.1.2.2 /ₘ X ^ 1024
theorem cs_ex (t : T.cTh co ∉ Sub 64) : Nonempty (Cs T co) := by
  obtain ⟨e1, h1⟩ := LayerProofs.spec_mod (fun j : Fin 640 => Xr B16 j) (fun _ => Xp_deg _ _) (Xr F 640) ((Xp_monic _).1.map _) (((Xp_monic _).1.natDegree_map _).trans (Xp_monic _).2)
  obtain ⟨e6, h6⟩ := LayerProofs.spec_gam (e1 (ckw co ·)) (X ^ 1024) (monic_X_pow _) (by rw [natDegree_X_pow]; omega) (fun j => Xr B16 (384 + j)) fun j => by rw [natDegree_X_pow]; exact Xp_deg _ _
  exact ⟨⟨(e1 (ckw co ·), _), ((⟨_, deg_iff.2 t⟩, _, _), _), _, ⟨h1 _, rfl⟩, ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩, h6 _⟩⟩
noncomputable def Cs.view (C : Cs T co) (S : Finset B16) (f : Fin T.nw → B16[X]) := let n := T.cn co
  fullView (first k) lay (Tables.inner x po k) tau T.inI (iM k) C.o (T.el n) (n.r0, n.r1, n.r2) ((C.c.1.1, C.c.1.2.1, C.π), C.c.2) S f
def Sum0 (l : Fin T.nv → F) (b : Bits) : Prop := let n := Tables.inner x po k
  n.c0 (SealProver.wR T b) + ∑ ι, monv (n.lam ι) l * n.lhs ι (SealProver.wR T b) = ∑ ι, monv (n.lam ι) l * n.y ι
theorem grp (h : Sh T b) (lc : co.length = T.n6) (t : T.cTh co ∉ Sub 64) (nr : ∀ p < 2 ^ 16, (T.cn co).Mx (Xt (wt p) 1 10) ≠ 0) (gs : Sum0 k x po (T.el (T.cn co)) b)
    (C : Cs T co) (S) : let n := T.cn co; let v := C.view k x po S (fR T b); ∃ η P1 P2 P3 : F[X], ∃ z, (η.degree < (640 : ℕ) ∧ AdjoinRoot.mk _ η = v.2.2.1 ∧
      z = v.2.2.2.1 - shift tau C.o.1 C.π η (lay.m C.c.1.1.1) ∧ (∀ a, P1.eval a = v.1.1 a) ∧ (∀ a, P2.eval a = v.1.2.1 a) ∧ ∀ a, P3.eval a = v.1.2.2 a) ∧
    (msg T x b n 1 = wbs 640 (cf F · η) ∧ msg T x b n 2 = wbs 316 (cf F · P1) ∧ msg T x b n 3 = wbs 156 (cf F · P2) ∧ msg T x b n 4 = wbs T.NP3 (cf F · P3) ∧
      msg T x b n 5 = wbs (1624 + T.DL) (fun i => if i < 1624 then cf F i v.2.1.1 else cf F (i - 1624) v.2.1.2) ∧ msg T x b n 6 = ubs 7008 fun i => (cf B16 i z : B16)) ∧
    v.2.1.2.degree < T.DL ∧ Checks lay (Tables.inner x po k) (T.el n) P1 P2 P3 (n.r0, n.r1, n.r2) v.2.1.1 v.2.1.2 n.th n.xi z ∧
    ∀ p < 2 ^ 16, ∀ (s s' : Str) t u y, s.length = 32 → s'.length = 32 → T.keep co (s ++ msg T x b n 1 ++ t) y p (s' ++ (col T b p).drop 32 ++ u) →
      (mz y).eval (wtB p) = z.eval (wtB p) := by
  intro n v
  obtain ⟨η, d, e, hη⟩ := eta (bit := b) k (o := C.o) (M := n.M) (a := n.a) (by rw [C.ho.1, grad_nv, nv_congr fun j l => T.cn_M co l])
    (C.ho.2.trans (funext₂ fun j _ => (T.cn_a co j.2).symm))
  obtain ⟨⟨P1, P2, P3, a1, a2, a3, K⟩, S'⟩ := completeZ (first k) lay (Tables.inner x po k) tau T.inI (iM k) (monic_X_pow _) (by omega) (f := fR T b)
    (fun j => nv_deg _ _) pp_eq gs C.o d e (n.r0, n.r1, n.r2) C.c C.hπ S
  obtain ⟨z, hz⟩ : ∃ z, z = v.2.2.2.1 - shift tau C.o.1 C.π η (lay.m C.c.1.1.1) := ⟨_, rfl⟩
  replace K : Checks lay _ _ P1 P2 P3 _ v.2.1.1 v.2.1.2 _ _ z := hz ▸ K
  have kp : ∀ p < 2 ^ 16, ∀ (s s' : Str) t u y, s.length = 32 → s'.length = 32 → T.keep co (s ++ msg T x b n 1 ++ t) y p (s' ++ (col T b p).drop 32 ++ u) →
      (mz y).eval (wtB p) = z.eval (wtB p) := fun p l s s' t u y ls ls' g => by
    have := keepOk k x po co _ y p _ _ _ lc l C.ho C.hc g
    rw [(msg_eq x n).1, hη s t ls, col_eq h ls', ← cn_R] at this
    exact this.2.trans (hz ▸ (S' _ this.1).2.symm)
  have D := (Tables.grid x po k).sum_D
  have kn := k.n
  have dz : z.degree < (7008 : ℕ) := by have := K.dz; rwa [rankF] at this
  have lt : ∀ {P : F[X]} {a b : ℕ}, P.natDegree ≤ a → a < b → P.degree < b := fun h l => degree_le_natDegree.trans_lt (Nat.cast_lt.2 (h.trans_lt l))
  have v1 : v.2.1.1 = nvP 1624 ((vm T b n.r0 n.r1 n.r2)[·]!) := (congrArg _ pp_eq).trans (gm_eq k x b po _ _ _)
  have v2 : v.2.1.2 = nvP T.DL ((v0 T (QW T b) n.r0 n.r1 n.r2)[·]!) := (congrArg _ pp_eq).trans (g0m k x po h _ _ _)
  rw [C.hc.1, C.hc.2.1, ← cn_th, ← cn_xi] at K
  refine ⟨η, P1, P2, P3, z, ⟨d, e, hz, a1, a2, a3⟩, ?_, v2 ▸ nv_deg _ _, K, kp⟩
  simp only [fullView, pp_eq, ← ph_eq k x po h] at a1 a2 a3
  simp only [msg_eq] at kp ⊢
  refine ⟨?_, wbs_congr fun i l => fit_eq (by omega) (lt (a := 315) K.d1 (by omega)) (fun p _ => ?_) (by omega),
    wbs_congr fun i l => fit_eq (by omega) (lt (a := 155) K.d2 (by omega)) (fun p _ => ?_) (by omega),
    wbs_congr fun i l => fit_eq (by omega) (lt (a := 5 * (4 * T.be)) K.d3 (by omega)) (fun p _ => (a3 _).symm) (by unfold NP3 m3 at l; omega), wbs_congr fun i l => ?_,
    ubs_congr fun i l => (fit_eq (P := z.map (algebraMap B16 F)) (by omega) ((degree_map_le.trans_lt dz).trans_le (Nat.cast_le.2 (by omega)))
      (fun p l => ?_) (by omega)).trans (cf_map _ _)⟩
  · rw [← hη (zero 32) [] (zero_len _)]; unfold m1
    exact wbs_congr fun i l => ((cf_nvP l _).trans (kw_wbs (zero_len _) _ _ l)).symm
  · rw [a1, sum_eq]; exact ((D 1 _).trans (sum_congr rfl fun _ _ => by rw [sum_eq]; exact D 2 _)).symm
  · rw [a2, sum_eq]; exact (D 2 _).symm
  · rw [get_append, show (vm T b n.r0 n.r1 n.r2).size = 1624 by unfold vm; exact tab_size _ _, v1, v2]
    split
    · rw [cf_nvP ‹_›]
    · rw [cf_nvP (by omega)]
  · rw [zv, sy_tau]
    generalize hc : tau _ = c0
    obtain ⟨y, hy⟩ := const6 c0
    refine (congrArg Subtype.val ((hy _).symm.trans (kp p (by omega) (zero 32) (zero 32) [] [] y (zero_len _) (zero_len _) ?_))).trans (eval_map_apply (algebraMap B16 F) (wtB p)).symm
    simp only [Tables.keep, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, List.append_nil, List.drop_left' (zero_len 32), mz_dot, hy]
    exact ⟨⟨inv_of (by rw [cn_th]; exact deg_iff.2 t), nr p (by omega)⟩, low_of hc.symm⟩
/-- Equal views show equal bytes. -/
theorem same {b' : Bits} (h : Sh T b) (h' : Sh T b') (lc : co.length = T.n6) (t : T.cTh co ∉ Sub 64) (nr : ∀ p < 2 ^ 16, (T.cn co).Mx (Xt (wt p) 1 10) ≠ 0)
    (gs : Sum0 k x po (T.el (T.cn co)) b) (gs' : Sum0 k x po (T.el (T.cn co)) b') (C : Cs T co) {S} (e : C.view k x po S (fR T b) = C.view k x po S (fR T b')) :
    (∀ i < 6, msg T x b (T.cn co) (i + 1) = msg T x b' (T.cn co) (i + 1)) ∧ ∀ p, wtB p ∈ S → col T b p = col T b' p := by
  obtain ⟨η, P1, P2, P3, z, ⟨d, a0, az, a1, a2, a3⟩, m, -, K, -⟩ := grp k x po h lc t nr gs C S
  obtain ⟨η', P1', P2', P3', z', ⟨d', b0, bz, b1, b2, b3⟩, m', -, K', -⟩ := grp k x po h' lc t nr gs' C S
  rw [← e] at b0 bz b1 b2 b3 m'
  have kn := k.n
  have q : ∀ {P Q : F[X]} {a}, P.natDegree ≤ a → Q.natDegree ≤ a → a < 1000 → (∀ y, P.eval y = Q.eval y) → P = Q := fun u v l w =>
    eq_of_natDegree_lt_card_of_eval_eq _ _ Function.injective_id w (by rw [F.card]; omega)
  obtain rfl : η = η' := sub_eq_zero.1 (eq_zero_of_dvd_of_degree_lt (AdjoinRoot.mk_eq_mk.1 (a0.trans b0.symm)) (by rw [Mod_degree]; exact deg_sub_lt d d'))
  obtain rfl : z = z' := az.trans bz.symm
  obtain rfl := q (a := 315) K.d1 K'.d1 (by omega) fun y => (a1 y).trans (b1 y).symm
  obtain rfl := q (a := 155) K.d2 K'.d2 (by omega) fun y => (a2 y).trans (b2 y).symm
  obtain rfl := q (a := 5 * (4 * T.be)) K.d3 K'.d3 (by omega) fun y => (a3 y).trans (b3 y).symm
  refine ⟨fun i l => by interval_cases i <;> simp only [Nat.reduceAdd, m, m'], fun p u => congrArg (zero 32 ++ ·) (ubs_congr fun j l => ?_)⟩
  have := congrFun (congrFun (congrArg (·.2.2.2.2) e) ⟨_, u⟩) ⟨j, by unfold ns at l; unfold Tables.nw; omega⟩
  exact (col_ev p ⟨j, _⟩).trans ((congrArg Subtype.val this).trans (col_ev p ⟨j, _⟩).symm)
end ByteValidator.Mk
