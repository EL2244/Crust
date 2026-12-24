import Hiding.Proofs.TapeOnto
/-! The hop from prover to simulator is exact; both meet the sum. -/
open Finset Polynomial ClaimLayer ClaimLayer.LayerProofs
open scoped Classical
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false
set_option maxRecDepth 8000
set_option exponentiation.threshold 20000
namespace ByteValidator.Mk
open ApprovalWords SealProver Tables
attribute [local irreducible] tab Xt lag ByteValidator.sum ByteValidator.dot nvP Ph vm v0 QW psi Tables.cn kws
section
variable {W J I V : Type} [Fintype W] [Fintype J] [Fintype I] {d} (G : Grid F W J I V d)
theorem sumD (f : F → F → F → F) : ∑ a ∈ (G.inner F2).D 0, ∑ b ∈ (G.inner F2).D 1, ∑ c ∈ (G.inner F2).D 2, f a b c =
    ∑ a ∈ range 64, ∑ b ∈ range 32, ∑ c ∈ range (G.m + 1), f (G.pt a) (G.pt b) (G.pt c) := by simp only [Grid.inner, G.sum_D]; rfl
theorem c0D (w) : (G.inner F2).c0 w = ∑ a ∈ (G.inner F2).D 0, ∑ b ∈ (G.inner F2).D 1, ∑ c ∈ (G.inner F2).D 2, G.Ψ (a, b, c) (comb ((G.inner F2).γ0 (a, b, c)) w) := by
  simp only [Grid.inner]
theorem memD {i z} (h : z ∈ (G.inner F2).D i) : ∃ a < G.n i, z = G.pt a := by
  simp only [Grid.inner, Grid.D, mem_image, mem_range] at h; exact h.imp fun _ y => ⟨y.1, y.2.symm⟩
theorem oneD {n} (h : n + 1 ≤ 64 + G.m) : ∑ a ∈ range (n + 1), Lg G.pt (n + 1) 0 (G.pt a) = 1 := by
  rw [sum_congr rfl fun a m => G.Lg_eq h n.succ_pos (mem_range.1 m)]; simp
end
variable {T : Tables} {a b : Bits} (k : T.Ok) (x : Stmt) (po : ℕ) (B : Blind (T := T))
theorem Sh.xr (h : Sh T a) (g : Sh T b) : Sh T (xr a b) :=
  ⟨fun j c i l => by rw [Mk.xr, h.off j c i l, g.off j c i l]; rfl, fun j c i n e l m => by rw [Mk.xr, h.hi j c i n e l m, g.hi j c i n e l m]; rfl⟩
theorem put_at {u y j c i} (h : put u y j c i) : i = 12 ∧ ∃ n, wideIx (j + 8) c = some n ∧ n / 128 = u := by
  simp only [put, Bool.and_eq_true, decide_eq_true_eq, Option.any_eq_true] at h
  exact ⟨h.1, h.2.imp fun _ z => ⟨z.1, z.2.1⟩⟩
theorem sh_cell (h : ∀ j c i, cell T j = false → a j c i = false) : Sh T a :=
  ⟨fun j c i l => h j c i (by simp [cell]; omega), fun j c i n e _ _ => h j c i (by have := wide_in e; simp [cell]; omega)⟩
include k
theorem sh_put (u y) : Sh T (put u y) := ⟨fun j c i l => Bool.eq_false_iff.2 fun h => let ⟨_, _, e, _⟩ := put_at h; by have := wide_in e; omega,
  fun j c i n e l m => Bool.eq_false_iff.2 fun h => by have := (put_at h).1; have := DL_le k; omega⟩
theorem sh_on (τ) : Sh T (on (free T) τ) := by
  have d := DL_le k
  refine ⟨fun j c i l => ?_, fun j c i n e l m => ?_⟩ <;> refine Bool.and_eq_false_imp.2 fun h => absurd h ?_
  · rw [free, if_neg (by omega), if_neg (by omega)]; simp [cell]; omega
  · have := wide_in e
    rw [free, if_neg (by omega), if_pos (by omega), e]; simp only [rng, Option.any_some]; split_ifs <;> simp <;> omega
theorem sh_mask (τ) : Sh T (mask T τ) := (sh_on k τ).xr (sh_put k _ _)
theorem grid_eq (f) : grid T f = ∑ a ∈ (Tables.inner x po k).D 0, ∑ b ∈ (Tables.inner x po k).D 1, ∑ c ∈ (Tables.inner x po k).D 2, f a b c := by
  rw [Tables.inner, sumD]; simp only [grid, sum_eq, Tables.grid, m3]
theorem gv : Gv (plan x po k B.inj) (Tables.inner x po k) := Gv.of _ (gives x po k B.inj (B.low x))
include B
theorem sum_c0 (b) : SUM lay (arith x po k) (fR T b) = (Tables.inner x po k).c0 (SealProver.wR T b) := ((congrArg _ SealProver.pp_eq).symm.trans (c0_eq (gv k x po B) (fR_deg b))).symm
theorem put_0 (y z r) : comb ((Tables.inner x po k).γ0 r) (SealProver.wR T (xr (put 4 y) (put 1 z))) = (r.1 ^ 3 * y + z) • Xr F 12 := by
  rw [(gv k x po B).γ0, ← cmp_fR]; exact put_g k x po y z r
theorem put_c0 (y z) : (Tables.inner x po k).c0 (SealProver.wR T (xr (put 4 y) (put 1 z))) = y := by
  have e : ∀ a b c s : F, (Tables.grid x po k).Ψ (a, b, c) (s • Xr F 12) = a ^ 60 * s * (Lg wt 32 0 b * Lg wt (4 * T.be + 1) 0 c) := fun a b c s => by
    simp only [Grid.Ψ, Tables.grid, map_smul, Xr, cf_Xp, show ∀ d, ¬ 12 = 63 + d by omega, show ∀ d, ¬ 12 = 94 + d by omega, if_false, smul_eq_mul, mul_ite, mul_zero,
      sum_const_zero, add_zero, sum_ite_eq, mem_range]
    simp [mul_comm]
  have p := put_0 k x po B y z
  have l1 := oneD (Tables.grid x po k) (n := 31) (by omega)
  have l2 := oneD (Tables.grid x po k) (n := 4 * T.be) (by simp only [Tables.grid]; omega)
  rw [Tables.inner] at p ⊢
  rw [c0D]; simp only [p, e]; rw [sumD]
  simp only [Tables.grid, Nat.reduceAdd] at l1 l2 ⊢
  simp only [← mul_sum, ← sum_mul, l1, l2, mul_one]; exact sum63 y z
omit k B in
theorem put_add (u y z) : put u (y + z) = xr (put u y) (put u z) := funext₃ fun j c i => by
  simp only [put, xr, ← phiE_symm, map_add, F.bit_add]
  cases wideIx (j + 8) c <;> simp [Bool.and_xor_distrib_left]
omit k B in
theorem put_nil (u) : fR T (put u 0) = 0 := left_eq_add.1 ((congrArg (fR T <| put u ·) (add_zero 0).symm).trans ((congrArg _ (put_add ..)).trans (fR_xr ..)))
theorem mask_eq (τ) : fR T (mask T τ) = fR T (on (free T) τ) + fR T (put 4 (SUM lay (arith x po k) (fR T (on (free T) τ)))) := by
  rw [mask, fR_xr, grid_eq k x po, sum_c0 k x po B]
  simp only [psi_eq k x po, ← g0m k x po (sh_on k τ), Tables.inner, c0D]
theorem mask_mem (τ) : fR T (mask T τ) ∈ CG (plan x po k B.inj) := by
  refine (coin_iff k x po B.inj).2 ⟨fun j _ c _ i _ v => by_contra fun n => ?_, ?_⟩
  · rw [mask, xr, on, Bool.eq_false_iff.2 n, Bool.false_and, Bool.false_xor] at v
    obtain ⟨rfl, m, e, u⟩ := put_at v
    have := wide_in e
    exact n (by rw [free, if_neg (by omega), if_pos (by omega), e, Option.any_some, u]; simp [rng])
  · rw [mask_eq k x po B, map_add, ← add_zero (fR T (put 4 _)), ← put_nil 1, ← fR_xr, sum_c0 k x po B (xr _ _), put_c0 k x po B, CharTwo.add_self_eq_zero]
noncomputable def tape : Tp →+ (Fin T.nw → B16[X]) := .mk' (fun τ => fR T (mask T τ)) fun s t => by
  have e : on (free T) (s + t) = xr (on (free T) s) (on (free T) t) := funext₃ fun j c i => by
    simp only [on, xr, Tp.at, Pi.add_apply]
    generalize s _ = u; generalize t _ = v; generalize free T j c i = w; revert u v w; decide
  simp only [mask_eq k x po B, e, fR_xr, map_add, put_add]; abel
theorem tape_onto : ∀ g ∈ CG (plan x po k B.inj), ∃ τ, tape k x po B τ = g := fun g h => by
  obtain ⟨b, rfl⟩ := fR_onto h.1
  obtain ⟨f, s⟩ := (coin_iff k x po B.inj).1 h
  have n := nw_ok k
  let τ : Tp := fun n => if b (n / 2 ^ 17) (n / 2 ^ 11 % 64) (n % 2 ^ 11) then 1 else 0
  have e : fR T (on (free T) τ) = fR T b := funext fun j => fR_congr fun c l i m => by
    have := j.2
    simp only [on, Tp.at, τ, Fin.val_ofNat, show (2 ^ 17 * j.1 + 2 ^ 11 * c + i) % 2 ^ 28 / 2 ^ 17 = j by omega, show (2 ^ 17 * j.1 + 2 ^ 11 * c + i) % 2 ^ 28 / 2 ^ 11 % 64 = c by omega,
      show (2 ^ 17 * j.1 + 2 ^ 11 * c + i) % 2 ^ 28 % 2 ^ 11 = i by omega]
    cases v : b j c i
    · simp
    · simp [f _ this c l i m v]
  exact ⟨τ, (mask_eq k x po B τ).trans (by rw [e, s, put_nil, add_zero])⟩
theorem st_of {l r} (h : Sh T b) (v : comb ((Tables.inner x po k).γ0 r) (SealProver.wR T b) = 0) (s : Sum0 k x po l b) : LayerProofs.St (plan x po k B.inj) (Tables.inner x po k) l r (fR T b) :=
  ⟨fR_deg b, fun j w => fR_nil fun c _ i _ => h.off _ _ _ (by rw [show (plan x po k B.inj).kind = T.kind from rfl, kind] at w; split_ifs at w; omega), SealProver.pp_eq ▸ v, SealProver.pp_eq ▸ s⟩
theorem Sum0.mask {l} (s : Sum0 k x po l b) (τ) : Sum0 k x po l (xr b (mask T τ)) := by
  obtain ⟨-, u, v⟩ := keep' (gv k x po B) (fR_deg b) (mask_mem k x po B τ)
  simp only [← fR_xr, SealProver.pp_eq] at u v
  simp only [Sum0, u, v]; exact s
theorem spare_lhs (τ ι) : (Tables.inner x po k).lhs ι (SealProver.wR T (xr b (on (spare T) τ))) = (Tables.inner x po k).lhs ι (SealProver.wR T b) := by
  refine congrArg List.sum (List.map_congr_left fun t m => ?_)
  have e : ∀ n, (n ≠ 1620 ∨ t.1.1 < 16 ∧ ∃ j < T.nO, T.g[j]! = 32 * t.1.2.2 + t.1.2.1) → (Tables.grid x po k).ent n ((Tables.grid x po k).row (SealProver.wR T (xr b (on (spare T) τ))) t.1) =
      (Tables.grid x po k).ent n ((Tables.grid x po k).row (SealProver.wR T b) t.1) := fun n o => by
    simp only [wR_xr, Grid.row, comb, Pi.add_apply, Polynomial.map_add, mul_add, sum_add_distrib, map_add, add_eq_left, map_sum]
    refine sum_eq_zero fun j _ => sum_eq_zero fun c _ => ?_
    split_ifs with q; swap; · simp
    show (entIx n).elim 0 (cf F) _ = 0
    cases y : entIx n with
    | none => rfl
    | some i =>
      have l : i < 1624 ∧ (i = 20 → n = 1620) := by unfold entIx at y; split_ifs at y <;> cases y <;> omega
      rw [Option.elim_some, C_1, one_mul, cf_map, SealProver.wR, cf_nv l.1, show on (spare T) τ j c i = false from Bool.and_eq_false_imp.2 fun s => ?_]; · simp [b2]
      simp only [spare, cell, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_imp, decide_eq_false_iff_not] at s
      obtain ⟨o1, j', o2, o3⟩ := o.resolve_left (not_not.2 (l.2 s.1.2))
      change T.cel j c = _ at q
      rw [cel, if_pos s.1.1, Option.some.injEq] at q
      rw [← q] at o1 o3
      have := B.inj j' (o2.trans_le k.n.2.2.2.2.2.2) _ s.1.1.2 (o3.trans (Nat.div_add_mod ..))
      exact absurd o1 (s.2 (by omega))
  exact (B.top x ι t m).elim (fun o => congrArg (t.2 · _) (funext fun n => e n (.inr o))) fun o => o _ _ _ fun n u => e n (.inl u)
variable {w : Bits} (off : ∀ j c i, cell T j = false → w j c i = false) (wit : (Tables.inner x po k).Wit (SealProver.wR T w)) (N : T.NPW = 113) (lt : po < 2 ^ 14464)
include off wit in
theorem st_real (τ l r) : let b := xr w (on (spare T) τ); Sh T b ∧ comb ((Tables.inner x po k).γ0 r) (SealProver.wR T b) = 0 ∧ Sum0 k x po l b := by
  have o : ∀ j c i, cell T j = false → xr w (on (spare T) τ) j c i = false := fun j c i e => by simp [xr, on, spare, off j c i e, e]
  have g := g0_eq k x po fun j c i l => o j c i (by simp [cell]; omega)
  exact ⟨sh_cell o, g r, by simp only [Sum0, spare_lhs k x po B, wit _, show (Tables.inner x po k).c0 _ = 0 from SealProver.c0_zero (Tables.grid x po k) g, zero_add]⟩
include N lt in
theorem st_sim (co) : let b := start T x po co; let n := T.cn co
    Sh T b ∧ comb ((Tables.inner x po k).γ0 (n.r0, n.r1, n.r2)) (SealProver.wR T b) = 0 ∧ Sum0 k x po (T.el n) b := by
  have z : Sh T fun _ _ _ => false := ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩
  refine ⟨(sh_put k _ _).xr (sh_put k _ _), (put_0 k x po B ..).trans (by rw [pow_eq, CharTwo.add_self_eq_zero, zero_smul]), ?_⟩
  have e : ∀ ι, (Tables.inner x po k).lhs ι (SealProver.wR T (start T x po co)) = (Tables.inner x po k).lhs ι (SealProver.wR T fun _ _ _ => false) := fun ι => by
    rw [← (gv k x po B).lhs ι (SealProver.wR T fun _ _ _ => false) (SealProver.wR T (start T x po co)) fun j c w => ?_, ← wR_xr]; · exact congrArg _ (congrArg _ (funext₃ fun _ _ _ => (Bool.false_xor _).symm))
    have : ∀ u y i, put u y j c i = false := fun u y i => Bool.eq_false_iff.2 fun h => let ⟨_, _, e, _⟩ := put_at h; by
      have := wide_in e; rw [show (plan x po k B.inj).kind = T.kind from rfl, kind] at w; split_ifs at w; omega
    rw [SealProver.wR, nv_nil fun i _ => by simp only [start, xr, this]; rfl]; exact WithBot.bot_lt_coe _
  simp only [Sum0, e]
  rw [start, put_c0 k x po B, grid_eq k x po]
  simp only [ph_eq k x po z, Inner.grid]
  rw [show (Tables.inner x po k).c0 _ = 0 from SealProver.c0_zero (Tables.grid x po k) (g0_eq k x po fun _ _ _ _ => rfl), zero_add, add_assoc, CharTwo.add_self_eq_zero, add_zero, dot_eq]
  refine Eq.trans (congrArg₂ _ rfl (sum_congr rfl fun j l => ?_)) (sum_y k (T.wts_is _) x po N).symm
  rw [kws_get _ (mem_range.1 l), ← img_word, val_le, show 256 ^ 1808 = 2 ^ 14464 from (pow_mul 2 8 1808).symm, Nat.mod_eq_of_lt lt]; rfl
omit k B in
theorem msg_take (s : Str) {i} (l : i < 6) : msg T x b (T.cn (s.take (upto T (i + 1)))) (i + 1) = msg T x b (T.cn (s.take T.n6)) (i + 1) := by
  have a := cn_take (T := T) s (upto T (i + 1))
  have b := cn_take (T := T) s T.n6
  have e : T.n6 = upto T 6 := by simp [upto, n6]; omega
  have u : 20528 + 16 * T.nv ≤ T.n6 := by unfold n6; omega
  interval_cases i <;> simp only [msg_eq, Nat.reduceAdd, e] <;> simp only [← e, b.1 (by omega), b.2.1 (by omega), b.2.2.1 (by omega), b.2.2.2.1 (by omega), b.2.2.2.2 u] <;>
    generalize T.cn (s.take _) = n at a <;> simp only [upto, List.take, List.sum_cons, List.sum_nil] at a
  · rw [(a.1 (by omega)).1, (a.1 (by omega)).2]
  · rw [a.2.1 (by omega)]
  · rw [a.2.1 (by omega), a.2.2.1 (by omega)]
  · rw [a.2.1 (by omega), a.2.2.1 (by omega), a.2.2.2.1 (by omega)]
  · rw [a.2.2.1 (by omega), a.2.2.2.1 (by omega), a.2.2.2.2 (by omega)]
omit k B in
theorem z1 : Z1 := fun {T} k x po w co pl B N lt P off wit l1 nd pb => by
  obtain ⟨C⟩ := cs_ex P.th
  generalize hc : co.take T.n6 = c6 at *
  have M : Mod C.o.1 = Xr F 640 + nvP 640 ((T.cn c6).M[·]!) := by rw [C.ho.1, grad_nv, nv_congr fun j l => T.cn_M c6 l]
  have R := fun τ => st_real k x po B off wit τ (T.el (T.cn c6)) ((T.cn c6).r0, (T.cn c6).r1, (T.cn c6).r2)
  have S := st_sim k x po B N lt c6
  have cd : #(pl.toFinset.image wtB) ≤ 80 := card_image_le.trans ((List.toFinset_card_le _).trans l1)
  choose e he using fun τ => Z1_gen (gv k x po B) (by omega) (by rw [rank16]; omega) tau 0 1 (fun l => by
      rw [mul_one, tau, Module.Basis.coord_apply, show (first k).κ = kaB from rfl, Module.Basis.repr_self, Finsupp.single_apply]; congr) T.inI
    (fun i m => by
      have := (mem_filter.1 m).2; have := k.n
      rw [show (plan x po k B.inj).kind = T.kind from rfl, kind, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]) (iM k) rfl C.o _ ((T.cn c6).r0, (T.cn c6).r1, (T.cn c6).r2)
    (fun i m => by
      obtain ⟨a, u, v⟩ := memD _ m
      fin_cases i
      exacts [P.off.1 a u v, P.off.2.1 a u v, P.off.2.2 a u v])
    ((C.c.1.1, C.c.1.2.1, C.π), C.c.2) (pl.toFinset.image wtB) (fun a m => by
      obtain ⟨p, u, rfl⟩ := mem_image.1 m
      refine fun z => P.root p (pb p (List.mem_toFinset.1 u)) (Eq.trans ?_ z)
      rw [M, eval_add, eval_nvP, Cn.Mx, dot_eq, Xt_get _ _ (by decide), one_mul, Xr, eval_map_algebraMap]
      exact congrArg₂ _ rfl (sum_congr rfl fun j l => by rw [Xt_get _ _ (by have := mem_range.1 l; omega), one_mul]; rfl))
    (fun q h => P.cop q fun l => by
      have := h l
      rwa [C_1, one_mul, C.hπ, M, show C.c.1.2.2 = _ from funext fun j => (C.hc.2.2.1 j).trans (T.cn_S c6 j.2).symm] at this)
    (fun a m b n z => by
      obtain ⟨p, u, rfl⟩ := mem_image.1 m; obtain ⟨q, v, rfl⟩ := mem_image.1 n
      rw [List.mem_toFinset] at u v
      have y : ∀ p ∈ pl, ((aeval (wtB p) lay.σ : B16) : F) = wt (p / 4) := fun p u => (aeval_algebraMap_apply F (wtB p) _).symm.trans
        ((sb_eq (wt p) 2).symm.trans ((wt_sb (pb p u) 2).trans (by rw [Nat.shiftRight_eq_div_pow])))
      have := pb p u; have := pb q v
      rw [List.inj_on_of_nodup_map nd u v (wt_inj (by omega) (by omega) ((y p u).symm.trans ((congrArg _ z).trans (y q v))))])
    cd (by rw [rankF]; omega) (by omega) _ _ (st_of k x po B (R τ).1 (R τ).2.1 (R τ).2.2) (st_of k x po B S.1 S.2.1 S.2.2) (tape k x po B) (mask_mem k x po B) (tape_onto k x po B)
  refine ⟨Equiv.prodCongrLeft e, fun τ => ?_⟩
  have := same k x po ((R τ.2).1.xr (sh_mask k τ.1)) (S.1.xr (sh_mask k (e τ.2 τ.1))) P.len P.th P.root ((R τ.2).2.2.mask k x po B _) (S.2.2.mask k x po B _) C
    (by rw [fR_xr _ (mask T _), fR_xr _ (mask T _)]; exact he τ.2 τ.1)
  subst hc
  exact ⟨fun i l => (msg_take x co l).trans ((this.1 i l).trans (msg_take x co l).symm),
    fun p m => congrArg (List.drop 32) (this.2 p (mem_image_of_mem _ (List.mem_toFinset.2 m)))⟩
end ByteValidator.Mk
#print axioms ByteValidator.Mk.z1
