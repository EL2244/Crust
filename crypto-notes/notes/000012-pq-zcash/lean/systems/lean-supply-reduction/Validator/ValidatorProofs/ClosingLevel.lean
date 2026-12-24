import Validator.ValidatorProofs.Inner
import Validator.ValidatorProofs.Name
/-! The last level runs Last.stage. -/
open Finset Module Polynomial BlockRowFolds
open scoped Classical NNReal
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace ByteValidator.SealLevels
open XP _root_.Seal
theorem _root_.ByteValidator.XP.SimAt.sized {α O : Type} {Us} {R : α → List Orc → O → Prop} {b n f0 f1 k π}
    (h : SimAt Us (.round b n f0 f1 fun a => if a.size = n then k a else .fail) π R) : SimAt Us (.round b n f0 f1 k) π R := fun g r => by
  simpa only [XP.Safe, Array.size_ofFn, if_true] using h g r
theorem _root_.ByteValidator.XP.SimAt.ite {α O : Type} {Us} {R : α → List Orc → O → Prop} {c : Prop} [Decidable c] {e π} (h : c → SimAt Us e π R) :
    SimAt Us (if c then e else .fail) π R := by split; exacts [h ‹_›, .fail]
theorem mle_single {W : Type} [AddCommGroup W] [Module F W] {n} (Ω : Dual F (Cube n → W)) (y : Fin n → F) (p : W) :
    mle (fun u => Ω ∘ₗ LinearMap.single F _ u) y p = Ω fun u => PolyMultLevels.eqw y u • p := by
  simp only [mle, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, ← map_smul, ← map_sum]
  exact congrArg Ω (univ_sum_single _)
theorem app_l {a : V} (b : V) {i} (h : i < a.size) : (a ++ b)[i]! = a[i]! := (get_append ..).trans (if_pos h)
theorem app_r {a : V} (b : V) {i} (j) (h : i = a.size + j) : (a ++ b)[i]! = b[j]! := by rw [get_append, if_neg (by omega), h, Nat.add_sub_cancel_left]
variable {v : Lv} {h : Fine v}
theorem pass_iff {a : V} (sz : a.size = 4 * v.np + (2 * 2 ^ v.lm + v.w + v.k)) {s : (lastL v h).short.Coins} {vl : Fin v.np → F} {ρ : Fin v.w → F} {ζ v'}
    {γ : (Fin v.np → F) × (Fin (2 ^ v.lm) → F)} {g : B32[X]} (h1 : ∀ i : Fin v.np, a[i.1]! = (s i).1 ∧ a[v.np + i]! = (s i).2 ∧ a[2 * v.np + i]! = vl i ∧ a[3 * v.np + i]! = γ.1 i)
    (h5 : nv (2 ^ v.lm) (fun i => a[4 * v.np + i]!) = PolyMultLevels.poly γ.2)
    (h6 : nv (2 ^ v.lm) (fun i => a[4 * v.np + 2 ^ v.lm + i]!) = PolyMultLevels.poly γ.2 * (lastL v h).vpoly v' %ₘ (lastL v h).M ζ)
    (h7 : ∀ r : Fin v.w, a[4 * v.np + 2 * 2 ^ v.lm + r]! = ρ r) (h8 : a[4 * v.np + 2 * 2 ^ v.lm + v.w]! = ζ)
    (h9 : nv (v.k - 1) (fun i => a[4 * v.np + 2 * 2 ^ v.lm + v.w + 1 + i]!) = g.map (algebraMap B32 F)) {U : B32 → Fin v.w → F} {q u}
    (hU : ∀ r, U (omB q) r = word v.w u r) : passA v.w v.lm v.H a q u ↔ (lastL v h).Pass U s vl ρ ζ v' γ g (omB q) := by
  have k := le_lg v.k
  have m : 2 ^ v.lm ≤ v.k := Nat.le_mul_of_pos_right _ (by have := h.H; omega)
  have t : ∀ r : Fin v.w, (tab v.w (word v.w u))[r.1]! = U (omB q) r := fun r => (tab_get _ r.2).trans (hU r).symm
  have e : ((lastL v h).M ζ).eval (om q) = sb (om q) v.lm + ζ := by
    rw [Last.M, eval_sub, eval_C, CharTwo.sub_eq_add, sb_eq, ← Xp_two_pow, ← eval_XF, ← spl_sg]; rfl
  simp only [passA, show (a.size != 0) = true from bne_iff_ne.2 (by have := h.k; omega), Bool.true_and, show 2 ^ v.lm * v.H = v.k from rfl, show (a.size - (2 * 2 ^ v.lm + v.w + v.k)) / 4 = v.np by omega, beq_iff_eq, binv_get]
  rw [dot_Xt _ _ _ _ _ (m.trans k), dot_Xt _ _ _ _ _ (m.trans k), dot_Xt _ _ _ _ _ (by omega), h5, h6, h9, tab_get _ (Nat.lt_succ_self _), if_neg (lt_irrefl _), h8,
    ← e, ← trB_eq, show om q = algebraMap B32 F (omB q) from rfl, eval_map_apply, (algebraMap B32 F).injective.eq_iff, eq_comm, sum_eq, sum_range, dotAt_eq, sum_range]
  refine iff_of_eq (congrArg (_ = Algebra.trace B32 F ·) (congrArg₂ _ (sum_congr rfl fun i _ => ?_) ?_))
  · obtain ⟨a1, a2, a3, a4⟩ := h1 i
    rw [tab_get _ (by omega), if_pos i.2, a1, a2, a3, a4, horner_eq, sum_range, CharTwo.sub_eq_add, CharTwo.sub_eq_add, div_eq_mul_inv]
    simp only [t]
    rfl
  · simp only [zero_add, t, h7]
    rw [CharTwo.sub_eq_add, div_eq_mul_inv]
    rfl
theorem rem_eq (ga vp : V) (o) (ζ : F) : nv (2 ^ v.lm) (fun i => (mulN v.lm (cut ga o (2 ^ v.lm)) vp)[i]! + ζ * (mulN v.lm (cut ga o (2 ^ v.lm)) vp)[2 ^ v.lm + i]!) =
    nv (2 ^ v.lm) (fun i => ga[o + i]!) * (lastL v h).vpoly (fun u => vp[Nat.ofBits u]!) %ₘ (lastL v h).M ζ := by
  have a : (lastL v h).vpoly (fun u => vp[Nat.ofBits u]!) = nv (2 ^ v.lm) (vp[·]!) :=
    (sum_congr rfl fun u _ => congrArg _ ((congrArg _ (spl_b _ u)).trans (map_B _))).trans (sum_ofBits v.lm fun u => C vp[u]! * XF u)
  have b : (lastL v h).M ζ = XF (2 ^ v.lm) - C ζ := congrArg (· - _) (spl_sg _)
  have d : (C ζ).degree < (XF (2 ^ v.lm)).degree := degree_C_le.trans_lt (by rw [Xp_deg]; exact_mod_cast Nat.two_pow_pos _)
  rw [a, b, ← nv_congr (a := ((cut ga o (2 ^ v.lm))[·]!)) fun i l => tab_get _ l, ← mulN_eq, nv_two, ← Xp_two_pow]
  generalize mulN _ _ _ = p
  refine (div_modByMonic_unique (nv (2 ^ v.lm) fun i => p[2 ^ v.lm + i]!) _ (((Xp_monic _).1.map _).sub_of_left d)
    ⟨?_, (nv_deg _ _).trans_eq ((degree_sub_eq_left_of_degree_lt d).trans (Xp_deg _ _)).symm⟩).2.symm
  rw [nv_add, show nv (2 ^ v.lm) (fun i => ζ * p[2 ^ v.lm + i]!) = C ζ * nv (2 ^ v.lm) fun i => p[2 ^ v.lm + i]! by simp only [nv, mul_sum, C_mul, mul_assoc]]
  ring
theorem words_tab (L : Last B32 F) (φ r u j) : L.words (L.tab φ) ((L.idx r, u), j) = L.ent j (L.pp φ r u) := by
  refine congrArg (fun p => L.ent j (p u)) (?_ : L.tab φ (L.idx r) = L.pp φ r)
  rw [Last.tab, Finset.sum_apply, sum_eq_single r (fun r' _ n => Pi.single_eq_of_ne (L.idx.injective.ne n.symm) _) (by simp), Pi.single_eq_same]
theorem tab_nv (φ) (r : Fin v.w) (d : ∀ u, ((lastL v h).pp φ r u).degree < v.H) : nv v.k (tabN (lastκ v) ((lastL v h).words ((lastL v h).tab φ)) r) =
    ∑ u, ((spl v.lm).b u : B32[X]).map (algebraMap B32 F) * ((lastL v h).pp φ r u).comp ((spl v.lm).sg.map (algebraMap B32 F)) := by
  rw [nv, show range v.k = range (2 ^ v.lm * v.H) from rfl, sum_mul_range, sum_comm, ← sum_ofBits]
  refine sum_congr rfl fun u _ => ?_
  rw [spl_b, spl_sg, map_B, nov_expand (d u), Polynomial.sum_comp, mul_sum]
  refine sum_congr rfl fun j m => ?_
  have := tabN_κ (lastκ v) ((lastL v h).words ((lastL v h).tab φ)) (((lastL v h).idx r, u), ⟨j, mem_range.1 m⟩)
  rw [(lastκ_val v (((lastL v h).idx r, u), _)).1.trans (congrArg Fin.val ((cubeE _).apply_symm_apply ⟨r, lt_lg r.2⟩)), (lastκ_val _ _).2] at this
  rw [mul_comp, C_comp, mul_left_comm, XF_split _ (Nat.ofBits_lt_two_pow u), this]
  exact congrArg (C · * _) (words_tab (lastL v h) φ r u _)
attribute [local irreducible] passA colsOf in
theorem runs_last (v : Lv) (h : Fine v) (hA : v.k - 1 + 1 + 2 * 13 ≤ v.A) {ε₁ εζ εγ εq : ℝ≥0} (h1 : ε₁ ≤ 2 ^ v.gf / 2 ^ 133)
    (h2 : εζ ≤ 2 ^ v.gz / 2 ^ 133) (h3 : εγ ≤ 2 ^ v.gg / 2 ^ 133) (h4 : εq ≤ 2 ^ v.gq / 2 ^ 133) :
    Runs (lastκ v) v (toX v).last ((lastL v h).stage (Dom v.n) v.A 13 ε₁ εζ εγ εq fun (q : Fin v.t → Hf) i => draw v.n (q i)) := by
  intro Us cl π hcl
  have n32 : v.n ≤ 2 ^ 32 := h.n.2.trans (by norm_num)
  have n0 : 0 < v.n := Nat.zero_lt_of_lt h.n.1
  have k2 := h.k
  have mu := Nat.two_pow_pos v.lm
  refine .root fun U => .msg (⟨Dom v.n, Subset.rfl⟩, fun x r => word v.w (colsOf v U (pos x)) r) (.sized (.sel (A := Fin v.np) (B := Fin v.np)
    (Sum.elim (·.1) (v.np + ·)) (Equiv.arrowProdEquivProdArrow _ _ _).symm (by rintro (a | a) (b | b) e <;> simp at e ⊢ <;> omega)
    (by rintro (a | a) <;> simp [toX] <;> omega) (by simp [toX]) h1 fun co off => .ite fun (s1 : _ = 2 * v.np) => .send fun vl (s2 : _ = v.np) =>
    .msg (fun p => vl[p.1]!) ((hcl U).bind ?_)))
  rintro a _ c ⟨rfl, c1, c2, c3⟩
  refine (sim_sums _ _ c2).bindAt ?_
  rintro _ o ⟨rfl, e1⟩
  refine (sim_sums _ _ rfl).bindAt ?_
  rintro _ y ⟨rfl, e2⟩
  refine .send fun g _ => .msg ⟨_, mem_degreeLT.2 (nv_deg v.H (g[·]!))⟩ (.test fun t1 => .sized (.sel (A := Unit) (B := Empty) 0
    ((Equiv.prodUnique _ _).trans (.funUnique _ _)) (by rintro (a | ⟨⟨⟩⟩) (b | ⟨⟨⟩⟩) e; rfl) (by simp) (by simp) h2 fun z oz => .ite fun s3 => .send fun vp _ =>
    .msg (fun u => vp[Nat.ofBits u]!) (.test fun t2 => .sized (.sel (A := Empty) (B := Fin v.np ⊕ Fin (2 ^ v.lm)) (Sum.elim 0 (Sum.elim (·.1) (v.np + ·)))
    ((Equiv.uniqueProd _ _).trans ((Equiv.sumArrowEquivProdArrow _ _ _).trans (.prodCongr (.refl _) (novE _))))
    (by rintro (⟨⟨⟩⟩ | a | a) (⟨⟨⟩⟩ | b | b) e <;> simp at e ⊢ <;> omega) (by rintro (⟨⟨⟩⟩ | a | a) <;> simp [toX]; omega) nofun h3 fun ga _ =>
    .ite fun (s4 : _ = v.np + 2 ^ v.lm) => .send fun gw _ => .msg ⟨_, mem_degreeLT.2 (nov_deg (v.k - 1) fun i => s32 (gw[i / 4]!.toNat >>> (32 * (i % 4))))⟩
    (.round (fun c i => hf (.ofFn c) 0 i) h4 (fun E => (PolyMultLevels.Pr_mono fun _ u => u.2).trans ((Pr_halves (A := Empty) (τ := nofun) (zero_add _).le nofun nofun
      fun x => E x.1).trans (Pr_fst E)).le) fun qw _ => .cols fun cs hc => .test fun t3 => .pure ?_)))))
  obtain rfl := cols_get (v := v) hc
  have zz := toZ_off oz le_rfl one_pos
  have g2 : ∀ x : Fin (2 ^ v.lm) → F, (∀ i, x i = ga[v.np + i]!) → PolyMultLevels.poly (novE _ x) = nv (2 ^ v.lm) fun i => ga[v.np + i]! := fun x e =>
    (poly_novE _).trans (nv_congr fun i l => (ofFn_get _ l).trans (e _))
  dsimp only [toX, XL.N, XL.k] at t1 t2 t3 ⊢
  generalize ea : co ++ vl ++ ga ++ _ ++ _ ++ z ++ _ = A at t3 ⊢
  have P : ∀ q < v.n, passA v.w v.lm v.H A q (colsOf v U q) ↔ _ := fun q l => pass_iff (h := h) (a := A) (q := q) (vl := fun p => vl[p.1]!)
    (s := fun i => (toZ co[i.1]!, co[v.np + i]!)) (ρ := fun r => PolyMultLevels.eqw o.1 ((lastL v h).idx r)) (ζ := toZ z[0]!) (v' := fun u => vp[Nat.ofBits u]!)
    (γ := (fun i => ga[i.1]!, novE _ fun i => ga[v.np + i]!)) (U := fun x r => word v.w (colsOf v U (pos x)) r)
    (g := ∑ i ∈ range (v.k - 1), C (s32 (gw[i / 4]!.toNat >>> (32 * (i % 4)))) * XB i) (by rw [← ea]; simp [Lv.k] at k2 ⊢; omega)
    (fun i => by
      rw [← ea, toZ_off off i.1.zero_le i.2]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> iterate 4 rw [app_l _ (by simp only [Array.size_append, tab_size]; omega)]
      exacts [by rw [app_l _ (by simp only [Array.size_append, tab_size]; omega), app_l _ (by omega)], by rw [app_l _ (by simp only [Array.size_append, tab_size]; omega), app_l _ (by omega)],
        by rw [app_l _ (by simp only [Array.size_append, tab_size]; omega), app_r _ i (by omega)], app_r _ i (by simp only [Array.size_append, tab_size]; omega)])
    ((nv_congr fun i l => by
      rw [← ea]; iterate 4 rw [app_l _ (by simp only [Array.size_append, tab_size]; omega)]
      exact app_r _ _ (by simp only [Array.size_append, tab_size]; omega)).trans (g2 _ fun _ => rfl).symm)
    (by
      rw [g2 _ fun _ => rfl, zz, ← rem_eq]
      refine nv_congr fun i l => ?_
      rw [← ea]; iterate 3 rw [app_l _ (by simp only [Array.size_append, tab_size]; omega)]
      rw [app_r _ i (by simp only [Array.size_append, tab_size]; omega), tab_get _ l])
    (fun r => by
      rw [← ea, app_l _ (by simp only [Array.size_append, tab_size]; omega), app_l _ (by simp only [Array.size_append, tab_size]; omega), app_r _ r (by simp only [Array.size_append, tab_size]; omega), tab_get _ r.2, eqt_N _ (lt_lg r.2)]
      exact ((eqw_A o.1 _).trans (congrArg _ (congrArg Fin.val ((cubeE _).apply_symm_apply ⟨r, lt_lg r.2⟩)))).symm)
    (by rw [← ea, zz, app_l _ (by simp only [Array.size_append, tab_size]; omega), app_r _ 0 (by simp only [Array.size_append, tab_size]; omega)])
    (by
      rw [Polynomial.map_sum]
      refine sum_congr rfl fun i l => ?_
      beta_reduce
      rw [← ea, app_r _ i (by simp only [Array.size_append, tab_size]; omega), tab_get (n := 2 ^ v.lm * v.H - 1) _ (mem_range.1 l), Polynomial.map_mul, map_C, map_B]; rfl)
    fun r => by rw [pos_om (l.trans_le n32)]
  refine ⟨U, List.prefix_rfl, ⟨c1, ?_, ?_, fun i => ?_⟩, ?_⟩
  · rw [e2, ← beq_iff_eq.1 t1, ← c3]
    refine (mle_single _ _ _).trans ((LinearMap.congr_fun e1 _).trans ((mle_single (c.2.1 ∘ₗ (lastL v h).words) _ _).trans (congrArg c.2.1 (funext fun x => ?_))))
    have l := Nat.ofBits_lt_two_pow x.1.2
    rw [cellT, (lastκ_val _ _).1, (lastκ_val _ _).2, mod_of l, div_of l, eqt_N _ (Nat.ofBits_lt_two_pow _)]
    show cf F x.2 (PolyMultLevels.eqw o.1 x.1.1 • PolyMultLevels.eqw y.1 x.1.2 • nv v.H _) = _
    rw [map_smul, map_smul, nv, cf_sum, if_pos x.2.2]
    exact congrArg₂ _ (eqw_A o.1 _) (congrArg (· * _) (eqw_A y.1 _))
  · refine ((sum_congr rfl fun u _ => congrArg (· * _) ((eqw_A y.1 u).trans (eqt_N _ (Nat.ofBits_lt_two_pow u)).symm)).trans
      (sum_ofBits v.lm fun u => _ * vp[u]!)).trans ((dot_eq _ _ _).symm.trans ((beq_iff_eq.1 t2).trans ((dot_Xt' _ _ _).trans (congrArg (eval · _) zz.symm))))
  · refine mem_filter.2 ⟨draw_mem n0 _, (P _ (Nat.mod_lt _ n0)).1 ?_⟩
    rw [← List.map_prod_left_eq_zip] at t3
    have m : UInt64.toNat (hf (.ofFn qw) 0 i) % v.n ∈ pts (.ofFn qw) 0 v.t (v.nco * 2 ^ v.lk) := List.mem_map.2 ⟨i, List.mem_range.2 i.2, rfl⟩
    exact List.all_eq_true.1 t3 (_, colsOf v U _) (List.mem_map_of_mem m)
  · rintro _ ⟨big, φ, χ, f, rfl, s, e⟩
    refine .inr fun r l => ?_
    obtain ⟨d, D, Q, a1, a2, a3, a4, a5⟩ := last_frac (lastL v h) f s e ⟨r, l⟩
    refine ⟨13, D, Q, a1, a2, a3, lt_of_lt_of_le (by omega) (big.trans_eq ((card_on n32 _).trans (congrArg _ (filter_congr fun q m => (P q (mem_range.1 m)).symm)))),
      fun q m => ?_, (tab_nv φ ⟨r, l⟩ d).trans (a5.trans (congrArg (_ % · ^ _) (spl_sg _)))⟩
    obtain ⟨m, u⟩ := mem_filter.1 m
    have := a4 (omB q) (mem_filter.2 ⟨mem_image_of_mem _ m, (P q (mem_range.1 m)).1 u⟩)
    rwa [pos_om ((mem_range.1 m).trans_le n32)] at this
end ByteValidator.SealLevels
