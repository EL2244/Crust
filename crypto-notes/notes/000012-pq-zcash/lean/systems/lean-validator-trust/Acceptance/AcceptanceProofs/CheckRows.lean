import Validator.ValidatorProofs.WordChecks
/-! The five checks give the rows on V's words. -/
open Finset Polynomial ClaimLayer
open scoped Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace ClaimLayer.LayerProofs
variable {F B K W L G V J I V' : Type} [Field F] [Field B] [Field K] [Algebra F B] [Algebra F K] [Algebra B K] [IsScalarTower F B K] [Fintype F] [Fintype B]
  [Fintype K] [Fintype W] [Fintype L] [Fintype V] [Fintype J] [Fintype I] [Fintype V'] {s dl dd μ k₀ : ℕ}
theorem completeS (x : First B K W L G V s dd) (y : Layout F B J μ k₀) (n : Inner F K W J I V' dl) (τ : K →ₗ[B] B) (𝓘 : Finset W) (iM : W) {N : K[X]} {Ys : Fin s → B[X]}
    (hN : N.Monic) (hs : s ≤ N.natDegree) (hY : ∀ j, (Ys j).degree = (N.natDegree - s + j : ℕ)) (hk : s ≤ μ * k₀) {f : W → B[X]} (hf : ∀ i, (f i).degree < (μ * k₀ : ℕ))
    {w} (hp : y.pp f = w) (hw : n.Wit w) (h0 : n.c0 w = 0) (o : Coin1 K V s) {η : K[X]} (d : η.degree < s) (e : AdjoinRoot.mk _ η = dot (AdjoinRoot.root _) (x.ψ o) f)
    (l r) (c : Coin6 F B K 𝓘 s) : ∃ P₁ P₂ P₃ z, (∀ a, P₁.eval a = ∑ b ∈ n.D 1, ∑ c ∈ n.D 2, n.Φ w l a b c) ∧ (∀ b, P₂.eval b = ∑ c ∈ n.D 2, n.Φ w l r.1 b c) ∧
      (∀ c, P₃.eval c = n.Φ w l r.1 r.2.1 c) ∧ Checks y n l P₁ P₂ P₃ r (comb (n.γ r) w) (comb (n.γ0 r) w) c.1.1.1 c.1.2.1 z ∧
      ∀ a, (Mod o.1).eval (algebraMap B K a) ≠ 0 → ST x y n τ 𝓘 iM N Ys o η r c z a fun i => (f i).eval a := by
  subst hp
  have hp : y.pp f = fun i => y.cmp (f i) := funext fun i => funext fun j => y.pr_fix _ (y.cmp_deg j _ _ (hf i))
  obtain ⟨P₁, d1, e1⟩ := sum_poly (n.D 1) fun b => sum_poly (n.D 2) fun c => n.deg0 (y.pp f) l b c
  obtain ⟨P₂, d2, e2⟩ := sum_poly (n.D 2) fun c => n.deg1 (y.pp f) l r.1 c
  obtain ⟨P₃, d3, e3⟩ := n.deg2 (y.pp f) l r.1 r.2.1
  obtain ⟨e6, h6⟩ := spec_gam o.1 N hN hs Ys hY
  obtain ⟨a1, a2⟩ := honest_agrees (t := AdjoinRoot.root (Mod o.1)) (ψ := x.ψ o) (m := y.m c.1.1.1) (δ := Module.finrank F K * μ) f hf
    (by rw [Layout.m, lift_deg, c.1.1.2]) (R'_deg y 𝓘 iM (n.γ r + c.1.2.1 • n.γ0 r) c.1.1 c.2) (piOf τ o.1 (e6 c.1.2.2))
  refine ⟨P₁, P₂, P₃, _ - shift τ o.1 (e6 c.1.2.2) η (y.m c.1.1.1), e1, e2, e3, (spec_checks y n hk τ o.1 (e6 c.1.2.2) d _ _ _ _ _ _ _ _ _ _).1 ?_,
    fun a ha => (spec_test x o τ hN _ η _ (h6 _) _ _ _ a _).2 (by rw [sub_add_cancel, e]; exact a2 a ((free_iff _ _).2 ha))⟩
  rw [sub_add_cancel]
  refine ⟨d1, d2, d3, comb_deg _ fun i j => y.pr_deg _, comb_deg _ fun i j => y.pr_deg _, a1, ?_, ?_, ?_, (e3 _).trans (n.last _ l r), by rw [zOf, rd_R, comb_lin, hp]⟩
  · simp only [e1, n.grid, h0, zero_add, hw _]
  · simp only [e1, e2]
  · simp only [e2, e3]
end ClaimLayer.LayerProofs
namespace ByteValidator.Tables
attribute [local irreducible] tab Xt lag
variable {T : Tables} (k : T.Ok) (n : Cn) (x : Stmt) {w : ℕ → F} (h : ∀ j, j = 33 ∨ 1447 ≤ j ∧ j < T.PC → w j = T.awAt (T.aw T.pre n x) j)
include h
theorem fin_eq (po) (f f0 : ℕ → F) : (inner x po k).fin (T.el n) (n.r0, n.r1, n.r2) (nvP 1624 f) (nvP T.DL f0) =
    ∑ i ∈ range 1664, (entIx i).elim 0 f * w (T.PAL + (i + 64) % 1664) +
    ∑ i ∈ range 112, w (T.PW + i) * Sym kp (ZE[·]!) (fun i => (entIx i).elim 0 f) (fun n => w (T.PRC + n)) (i / 4) (i % 4) + ∑ j ∈ range T.DL, f0 j * w (T.PS + j) := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9⟩ : T.PW = 2032 + T.NP3 ∧ T.PAL = T.PW + 112 ∧ T.PRC = T.PAL + 1664 ∧ T.PT = T.PRC + 192 ∧ T.PS = T.PT + 1792 ∧
    T.PU = T.PS + T.DL ∧ T.PC = (T.PU + T.DL + 3) / 4 * 4 ∧ T.NP3 = 5 * (4 * T.be + 1) - 4 ∧ T.DL = 93 + (4 * T.be + 1) :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have b := k.n.2.1
  have Z := T.wts_is n
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := T.at_get (T.aw T.pre n x)
  have e : (fun i => (grid x po k).ent i (nvP 1624 f)) = fun i => (entIx i).elim 0 f := funext fun i => by
    show (entIx i).elim 0 (cf F) _ = (entIx i).elim 0 _
    unfold entIx; split_ifs <;> first | rfl | exact cf_nvP (by omega) _
  refine Eq.trans (congrArg (· + _) ((sum_tm k Z x po (fun i => (entIx i).elim 0 f) ((grid x po k).cZ (n.r0, n.r1, n.r2))).symm.trans (by rw [← e]; rfl))).symm ?_
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (sum_congr rfl fun j l => ?_) ?_) ?_
  · rw [mem_range] at l
    rw [h _ (.inr (by omega)), g6 _ (Nat.mod_lt _ (by decide)), show ((j + 64) % 1664 + 1600) % 1664 = j by omega, mul_comm]; rfl
  · refine Eq.trans (sum_congr rfl fun y l => ?_) (sum_blk 4 _ 28).symm
    rw [mul_sum]
    refine sum_congr rfl fun v o => ?_
    rw [mem_range] at l o
    rw [h _ (.inr (by omega)), g5 _ (by omega), show (4 * y + v) / 4 = y by omega, show (4 * y + v) % 4 = v by omega, mul_assoc,
      show (T.aw T.pre n x).gz[v]! = n.c[64 + v]! from tab_get _ o]
    refine congrArg₂ (· * ·) (by rw [aw]) (congrArg _ (Sym_congr _ _ (fun i l => ?_) _ _))
    rw [h _ (.inr (by omega)), g7 i l, sum_eq]
    refine (sum_blk 4 _ T.be).trans (sum_comm.trans (sum_congr rfl fun s o => ?_))
    rw [mem_range] at o
    rw [show (T.aw T.pre n x).rw[s]! = _ from tab_get _ o, sum_eq, Z.Lc, sum_congr rfl fun h l => lag_get' _ (by have := mem_range.mp l; omega)]
    show ∑ h ∈ _, _ * rcw (4 * h + s) i = _
    simp only [rcw, show ∀ h, (4 * h + s) % 4 = s from fun h => by omega]
    split
    · simp only [mul_one]; rfl
    · simp
  · have q : ∀ j < T.DL, f0 j * w (T.PS + j) = (T.aw T.pre n x).Psi[j]! * cf F j (nvP T.DL f0) :=
      fun j l => by rw [h _ (.inr (by omega)), g9 j l, cf_nvP l, mul_comm]
    rw [sum_congr rfl fun j l => q j (mem_range.mp l), Grid.Ψ, mul_sum, mul_sum, mul_sum]
    generalize (nvP T.DL f0) = v
    rw [show T.DL = 63 + (31 + 4 * T.be) by omega, sum_range_add, sum_range_add, aw]
    simp only [geo_eq, pow_eq, Z.La, Z.Lb, Z.Lc, lag_get' _ (Nat.succ_pos _), get_append, tab_size, ← pow_mul]
    refine congrArg₂ (· + ·) (sum_congr rfl fun d l => ?_) (congrArg₂ (· + ·) (sum_congr rfl fun d l => ?_) (sum_congr rfl fun d l => ?_)) <;>
      rw [mem_range] at l
    · rw [if_pos l, tab_get _ l, ← mul_assoc]; rfl
    · rw [if_neg (by omega), Nat.add_sub_cancel_left, if_pos l, tab_get _ l, ← mul_assoc]; rfl
    · rw [if_neg (by omega), Nat.add_sub_cancel_left, if_neg (by omega), Nat.add_sub_cancel_left, tab_get _ (by unfold m3; omega), ← mul_assoc,
        ← add_assoc]; rfl
theorem alg (N : T.NPW = 113) {c1 rt m} (len : 1760 ≤ c1.length) (a : Checks lay (inner x (poOf c1 rt) k) (T.el n) (nvP 316 (kw (m 2))) (nvP 156 (kw (m 3)))
    (nvP T.NP3 (kw (m 4))) (n.r0, n.r1, n.r2) (nvP 1624 (kw (m 5))) (nvP T.DL fun j => kw (m 5) (1624 + j)) n.th n.xi (mz (m 6))) : Alg T w c1 rt m := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9⟩ : T.PW = 2032 + T.NP3 ∧ T.PAL = T.PW + 112 ∧ T.PRC = T.PAL + 1664 ∧ T.PT = T.PRC + 192 ∧ T.PS = T.PT + 1792 ∧
    T.PU = T.PS + T.DL ∧ T.PC = (T.PU + T.DL + 3) / 4 * 4 ∧ T.NP3 = 5 * (4 * T.be + 1) - 4 ∧ T.DL = 93 + (4 * T.be + 1) :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have b := k.n.2.1
  have Z := T.wts_is n
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := T.at_get (T.aw T.pre n x)
  have X : ∀ {o N e} {y : F}, 1447 ≤ o → o + N ≤ T.PC → N ≤ 2 ^ e → (∀ j < N, T.awAt (T.aw T.pre n x) (o + j) = (Xt y 1 e)[j]!) → ∀ j < N,
      w (o + j) = aeval y (Xp j) := fun a b c d j l => by rw [h _ (.inr (by omega)), d j l, Xt_get _ _ (by omega), one_mul]
  have E : ∀ {o N} {y : F} (f : ℕ → F), (∀ j < N, w (o + j) = aeval y (Xp j)) → ∑ j ∈ range N, f j * w (o + j) = (nvP N f).eval y :=
    fun f e => by rw [eval_nvP]; exact sum_congr rfl fun j l => by rw [e j (mem_range.mp l)]
  have x1 := E (kw (m 2)) (X (y := n.r0) (e := 9) (by omega) (by omega) (by decide) g2)
  have x2 := E (kw (m 3)) (X (y := n.r1) (e := 8) (by omega) (by omega) (by decide) g3)
  have x3 := E (kw (m 4)) (X (y := n.r2) (e := 10) (by omega) (by omega) (by omega) g4)
  have x4 := X (y := n.th) (e := 11) (by omega) (by omega) (by decide) g8
  have D := (grid x (poOf c1 rt) k).sum_D
  have a1 := (sum_nvP (n := 6) (by decide) (by omega) _).symm.trans ((D 0 _).symm.trans (a.c1.trans (sum_y k Z x _ N)))
  have a2 := (sum_nvP (n := 5) (by decide) (by omega) _).symm.trans ((D 1 _).symm.trans (a.c2.trans x1.symm))
  refine ⟨(add_assoc _ _ _).trans (add0.2 (a1.trans (Eq.symm ?_))), add0.2 a2, add0.2 (Eq.trans (Eq.symm ?_) ((D 2 _).symm.trans (a.c2'.trans x2.symm))),
    (add_right_comm _ _ _).trans (add0.2 ((fin_eq k n x h _ _ _).symm.trans (a.c3.symm.trans x3.symm))), ?_⟩
  · refine congrArg₂ (· + ·) ((h _ (.inl rfl)).trans g0) (sum_congr rfl fun j l => ?_)
    rw [mem_range] at l
    rw [h _ (.inr (by omega)), g1 j l, pw_eq rt len l, mul_comm]; rfl
  · simp only [eval_nvP, sum_mul]
    exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _)
  · have c := a.c4
    rw [sum_congr rfl fun i l => by rw [x4 i ((mem_range.mp l).trans (by decide)), add_mul], sum_add_distrib, add_assoc, add0]
    rw [mz, rd_nov, eval_add, eval_mul, eval_C, eval_nvP, eval_nvP, mul_sum] at c
    refine Eq.trans (sum_congr rfl fun i _ => Eq.symm ?_) (c.trans (Eq.symm (congrArg₂ (· + ·) ?_ (sum_congr rfl fun j l => ?_))))
    · rw [sl, val_take, val_drop, show 256 = 2 ^ 8 from rfl, ← pow_mul, ← pow_mul, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
        show 0 + 8 * (32 + 2 * (4 * i + 3)) = 2 ^ 8 + 64 * i + 48 by omega]; rfl
    · rw [← sum_subset (range_mono (by decide : 1624 ≤ 1752)) fun i _ l => by rw [if_neg (mt mem_range.mpr l), zero_mul]]
      exact sum_congr rfl fun i l => by rw [if_pos (mem_range.mp l)]
    · rw [mem_range] at l
      rw [h _ (.inr (by omega)), g10 j l, show (T.aw T.pre n x).Xth[j]! = _ from Xt_get _ _ (by omega : j < 2 ^ 11), one_mul, mul_left_comm]; rfl
end ByteValidator.Tables
