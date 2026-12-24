import Validator.ValidatorProofs.Hand
import Validator.ValidatorProofs.ClosingLevel
/-! The whole inner level. -/
open Finset Module Polynomial BlockRowFolds
open scoped Classical NNReal
set_option linter.deprecated false
namespace ByteValidator.SealLevels
open XP _root_.Seal
variable {v M : Lv} {h : Fine v} {X : Type} [Fintype X] {R : ℕ}
variable (κ : X ≃ Fin (2 ^ R) × Fin M.k)
def innκ (v : Lv) : Cube 4 × Fin v.k ≃ Fin (2 ^ 4) × Fin v.k := .prodCongr (cubeE 4) (.refl _)
noncomputable def tfi (x : F) : ℕ := ((Equiv.ofBijective tf tf_bij).symm x).toNat
theorem sp_tfi (x : F) : sp TF.toList (tfi x) = x := by
  rw [sp_tf, tfi, ← linMap_span]; exact (Equiv.ofBijective tf tf_bij).apply_symm_apply x
theorem tfi_bit (x : F) (j : Fin 128) : b2 ((tfi x).testBit j) = tfB.repr x j := by
  rw [tfi, F.bit_toNat, ← tfB_repr]; exact congrArg (tfB.repr · j) ((Equiv.ofBijective tf tf_bij).apply_symm_apply x)
theorem word_sp {Y} (M : Mods Y) (z : Tree) (u r) : z.word (mkV M) u r = word z.w u r := by
  refine (sp_tf _).trans (Eq.trans ?_ (linMap_span _ _).symm)
  rw [F.toNat_ofNat, Nat.mod_eq_of_lt ((val_lt _).trans_eq (by simp))]
/-- The words of a table, as numbers. -/
noncomputable def flat (v : Lv) (T : ℕ → ℕ → F) (J : ℕ) : ℕ := if J < v.k * v.w then tfi (T (J / v.k) (J % v.k)) else 0
theorem flat_eq (T) {r I} (a : r < v.w) (b : I < v.k) : flat v T (v.k * r + I) = tfi (T r I) := by
  rw [flat, if_pos (show v.k * r + I < _ from (Nat.add_lt_add_left b _).trans_le (Nat.mul_le_mul_left v.k a)), div_of b, mod_of b]
noncomputable def GOf (v : Lv) (ψ : ℕ → ℕ) : F[X] := poly (TF.toList.take 32) (v.k + 4 * 2 ^ v.lm + 8) fun c => ψ (c / 4) >>> (32 * (c % 4))
theorem table_cons {Y} {N : Mods Y} (hp : N.pass = pass) (f : Fine v) {cx l U ψ T} (up : Table (mkV N) l (U <| · + 1) ψ) (x : ∀ r < v.w, Frac (v.k - 1)
    {q ∈ range v.n | pass ⟨v.n, v.w, v.lm, v.H, cx⟩ ((GOf v ψ).eval (om q)) q (U 0 q)} om (fun q => word v.w (U 0 q) r) (XF (2 ^ v.lm) ^ v.H) (nv v.k (T r))) :
    Table (mkV N) (⟨v.n, v.w, v.lm, v.H, cx⟩ :: l) U (flat v T) := by
  have so : ∀ q ∈ range v.n, sp (mkV N).om q = om q := fun q m => sp_om ((mem_range.1 m).trans_le f.n.2)
  have k32 : v.k < 2 ^ 32 := f.n.1.trans_le (f.n.2.trans (by norm_num))
  refine ⟨f.n.2, f.w.2, fun J => ?_, ψ, up, fun r lt => ?_⟩
  · show flat v T J < if J < v.k * v.w then _ else _
    rw [flat]; split; exacts [F.toNat_lt _, one_pos]
  obtain ⟨b, D, P, x1, x2, x3, x4, x5, x6⟩ := x r lt
  rw [filter_congr fun q m => by rw [so q m, show (mkV N).pass = pass from hp]]
  refine ⟨b, D, P, x1, x2, x3, x4, fun q m => ?_, ((poly_eq _ k32.le _).trans (sum_congr rfl fun I m => ?_)).trans (x6.trans
    (congrArg (P / D % · ^ v.H) (nov_eq ((Nat.le_mul_of_pos_right _ (by have := f.H; omega : 0 < v.H)).trans_lt k32)).symm))⟩
  · dsimp only
    rw [word_sp, so q (mem_filter.1 m).1]; exact x5 q m
  · exact congrArg (C · * XF I) ((congrArg (sp TF.toList) (flat_eq T lt (mem_range.1 m))).trans (sp_tfi _))
theorem frac_of {k : ℕ} {S E : Finset ℕ} {x u : ℕ → F} {N w : F[X]} (k0 : 0 < k) (a : w.degree < k) (b : N.degree = k) (c : k + 2 * #E ≤ #S)
    (e : ∀ q ∈ S, q ∉ E → w.eval (x q) = u q) : Frac (k - 1) S x u N w := by
  have m := (monic_prod_of_monic E (fun q => Polynomial.X - C (x q)) fun q _ => monic_X_sub_C _).ne_zero
  have d : (∏ q ∈ E, (Polynomial.X - C (x q))).natDegree = #E := natDegree_finset_prod_X_sub_C_eq_card _ _
  have n : w.natDegree < k := (eq_or_ne w 0).elim (fun z => by simpa [z]) fun z => (natDegree_lt_iff_degree_lt z).2 a
  refine ⟨#E, _, (∏ q ∈ E, (Polynomial.X - C (x q))) * w, m, d.le, natDegree_mul_le.trans (by omega), by omega, fun q y => ?_, by
    rw [mul_div_cancel_left₀ _ m, (mod_eq_self_iff fun z => by simp [z] at b).2 (b ▸ a)]⟩
  rw [eval_mul]
  by_cases t : q ∈ E
  · rw [eval_prod, prod_eq_zero t (by simp), zero_mul, zero_mul]
  · rw [e q y t]
theorem G_eq (f : Fine v) (w : M.w ≤ 2 ^ R) (fit : nw v ≤ M.k * M.w) (T : X → F) (x : B32) :
    algebraMap B32 F ((readG x4 (bas v κ) T).eval x) = (GOf v (flat M (tabN κ T))).eval (algebraMap B32 F x) := by
  have e : v.k + 4 * 2 ^ v.lm + 8 = 4 * nw v := by
    have : 2 ^ 2 ∣ v.k := (pow_dvd_pow 2 f.lm).mul_right _
    unfold nw; omega
  have := f.n
  have : 2 ^ v.lm ≤ v.k := Nat.le_mul_of_pos_right _ (by have := f.H; omega)
  rw [GOf, poly_eq _ (by omega), e, ← nv, eval_nv, sum_mul_range, ← eval_map_apply, readG, sum_comm]
  simp only [Polynomial.map_sum, eval_finset_sum, Polynomial.map_smul, eval_smul, smul_eq_mul, bas]
  refine (sum_congr rfl fun y _ => by rw [← tabN_κ κ T y]).trans ((sum_κ κ fun r I => ∑ j : Fin 4, algebraMap B32 F (x4.repr (tabN κ T r I) j) *
    ((if M.k * r + I < nw v then XB (4 * (M.k * r + I) + j) else 0).map (algebraMap B32 F)).eval _).trans
    ((sum_subset (range_subset_range.2 (fit.trans (Nat.mul_le_mul_left _ w))) fun J _ n => ?_).symm.trans (sum_congr rfl fun J m => ?_)))
  · simp [Nat.div_add_mod, show ¬ J < nw v by simpa using n]
  · rw [sum_range]
    refine sum_congr rfl fun j _ => ?_
    rw [Nat.div_add_mod, if_pos (mem_range.1 m), map_B, eval_XF, div_of j.2, mod_of j.2, flat, if_pos ((mem_range.1 m).trans_le fit), sp_eq _ (by decide +kernel), tfi]
    exact congrArg (· * _) ((congrArg (fun y => algebraMap B32 F (x4.repr y j)) ((Equiv.ofBijective tf tf_bij).apply_symm_apply _).symm).trans
      (congrArg _ (x4_repr _ j)))
variable (h) in
/-- Lvl.stage, tied by the descent: the table fits nearly all columns that pass, given the table above. -/
noncomputable def stageTied (εs εf εχ ε₈ εq : ℝ≥0) (up : Stage F X) : Stage F (Cube 4 × Fin v.k) := fun cl =>
  .send (B32 → FoldTowerTests.Tab 4 F) fun U => .coin εs ((lvl v h).c.Pts 7 (3 + 1)) fun ξ => .send ((Fin 7 → F) × (Fin 7 → F)) fun s => cl.bind fun c =>
  ((lvl v h).run εf εχ ε₈ ξ s.1 s.2 (c.2.1.comp (BlockRowFolds.words (c := code v h))) c.2.2).bind fun o =>
  (up ((handOn o.2 (fun x => FoldTowerTests.foldAll true o.1 (U x)) εq (fun (q : Fin v.t → Hf) i => draw v.n (q i)) 2 (fun j : Fin 4 => THS[j.1]!) (bas v κ)).bind
    fun c' => .done (∀ i, draw v.n (c'.1 i) ∈ Dom v.n, c'.2))).bind fun e => .done (c.1 ∧ o.2.Test ∧ e.1, fun T => ∃ φ T', T = BlockRowFolds.words (c := code v h) φ ∧ e.2 T' ∧
      let S := o.2.pass (fun x => FoldTowerTests.foldAll true o.1 (U x.1)) (readG x4 (bas v κ) T'); v.k + 2 * #(S \ (code v h).fit φ fun x => U x.1) ≤ #S)
theorem inner_sound {d : AdI} (H : (v.inner d).Holds) (h : Fine v) {up : Stage F X} (ih : up.Sound) : ∃ εs εf εχ ε₈ εq, (stageTied h κ εs εf εχ ε₈ εq up).Sound ∧
    εs ≤ 2 ^ v.gf / 2 ^ 133 ∧ εf + εχ + 2 / Fintype.card F ≤ 2 ^ v.gf / 2 ^ 133 ∧ ε₈ ≤ 2 ^ v.gz / 2 ^ 133 ∧ εq + 1 / Fintype.card F ≤ 2 ^ v.gq / 2 ^ 133 := by
  have n32 : v.n ≤ 2 ^ 32 := h.n.2.trans (by norm_num)
  have p1 : (0 : ℝ≥0) < d.e1 / 2 ^ 150 := by have : 0 < d.e1 := H.fits.2.2.1; positivity
  have p2 : (0 : ℝ≥0) < d.e2 / 2 ^ 150 := by have : 0 < d.e2 := H.fits.2.2.2.1; positivity
  have a6 : (lvl v h).c.ν = (v.inner d).lc := congrArg (v.lm + ·) (if_neg (by have := h.H; omega))
  have lc := BlockRowProofs.level_claim (lvl v h) (κ := (v.inner d).κ) (As := v.A) (a := v.a) (j := v.j) (j₁ := d.j₁) (D := v.gg) (r := 3) (τ := 7) id
    (by rw [LRow.κ, ← a6, ← F.card]; exact (lvl v h).c.kills_uniform) (card_Dom n32).le (by norm_num) ZZ_card p1 p2 (by rw [card32, F.card, rank32]; exact H.cond)
  have hq := near_q (draw v.n) (draw_near (Nat.zero_lt_of_lt h.n.1) n32) v.t v.A
  refine ⟨_, _, _, _, _, fun cl Good hcl U => (lc fun x => U x.1).imp fun b1 => .imp_right fun g1 ξ hξ s => (BlockRowProofs.the_one (g1 ξ hξ s.1 s.2).1).elim fun φ hφ =>
    (PolyMultLevels.Proto.rbr_bind _ _).2 ((BlockRowProofs.claim_or hcl (BlockRowFolds.words (c := code v h) φ)).mono fun c hc => (PolyMultLevels.Proto.rbr_bind _ _).2 (((g1 ξ hξ s.1 s.2).2 _ c.2.2).mono fun o ho =>
      (PolyMultLevels.Proto.rbr_bind _ _).2 ((ih _ _ fun T hT => (PolyMultLevels.Proto.rbr_bind _ _).2 (BlockRowProofs.hand_on (l := lvl v h) o.2 (fun x => FoldTowerTests.foldAll true o.1 (U x)) _ hq (m := 2) rank32 x4 _
        (fun j j' => by convert x4_dual j j') _ (bas_deg κ) T hT)).mono fun w hw acc => ?_))), ?_, ?_, ?_, ?_⟩
  rotate_right
  · obtain ⟨T, t0, t1, t2⟩ := hw acc.2.2
    obtain ⟨φ', a1, a3, a2⟩ := ho acc.2.1 _ t1 t2
    obtain rfl := hφ φ' a1
    exact ⟨_, ⟨φ', T, rfl, t0, ((Nat.add_le_add_left (Nat.mul_le_mul_left 2 (by convert a3 <;> rfl)) _).trans H.cond.hk).trans t2⟩, hc acc.1 a2⟩
  · rw [F.card]; exact H.samples
  · rw [F.card, rank32, Nat.cast_pow, Nat.cast_ofNat]; exact H.folds
  · rw [F.card, rank32]; exact H.late
  · rw [F.card, Nat.cast_pow, Nat.cast_ofNat]; exact H.points
/-- x j runs the stage S on the trees from number j on; their columns give the table. -/
def Reads {Y} (N : Mods Y) (κ : X ≃ Fin (2 ^ R) × Fin v.k) (d : ℕ) (x : ℕ → XP Claim → XP (List Tree)) (S : Stage F X) : Prop := ∀ (Us : List Orc) cl π,
  (∀ U, SimAt (Us ++ [U]) cl π fun a Us' c => Us' = Us ++ [U] ∧ CR κ v.lm a c) → SimAt Us (x Us.length cl) (S π) fun a Us' o => ∃ Os cx l, Us' = Us ++ Os ∧
    a = ⟨v.n, v.w, v.lm, v.H, cx⟩ :: l ∧ l.length = d ∧ o.1 ∧ ∀ T, o.2 T → Table (mkV N) a (colsL a Os) (flat v (tabN κ T))
theorem runs_inner {Y} {N : Mods Y} (hp : N.pass = pass) {εs εf εχ ε₈ εq : ℝ≥0} (hs : εs ≤ 2 ^ v.gf / 2 ^ 133)
    (hf : εf + εχ + 2 / Fintype.card F ≤ 2 ^ v.gf / 2 ^ 133) (h8 : ε₈ ≤ 2 ^ v.gz / 2 ^ 133) (hq : εq + 1 / Fintype.card F ≤ 2 ^ v.gq / 2 ^ 133) (w : v.w ≤ 16)
    (w' : M.w ≤ 2 ^ R) (fit : nw v ≤ M.k * M.w) {d x up} (hup : Reads N κ d x up) :
    Reads N (innκ v) (d + 1) (fun j cl => (toX v).inner (toX M) j cl (x (j + 1))) (stageTied h κ εs εf εχ ε₈ εq up) := by
  intro Us cl π hcl
  have n32 : v.n ≤ 2 ^ 32 := h.n.2.trans (by norm_num)
  refine .root fun U => .msg (orc v U) (.sel (A := Empty) (B := Fin 7 × (Fin 4 ⊕ Fin (v.lm + lg v.H)))
    (Sum.elim 0 fun z => z.1 * (toX v).sc + z.2.elim (0 + ·.1) (4 + ·.1)) ((Equiv.uniqueProd _ _).trans ((Equiv.curry _ _ _).trans
      (.piCongrRight fun _ => .sumArrowEquivProdArrow _ _ _))) ?_ ?_ nofun hs fun co _ => .send fun vl _ => .send fun sl _ =>
    .msg (fun p => vl[p.1]!, fun p => sl[p.1]!) ((hcl U).bind ?_))
  · have : ∀ z : Fin 4 ⊕ Fin (v.lm + lg v.H), z.elim (0 + ·.1) (4 + ·.1) < (toX v).sc := by rintro (a | a) <;> simp [XL.sc, toX]; omega
    rintro (⟨⟨⟩⟩ | ⟨a, y⟩) (⟨⟨⟩⟩ | ⟨b, z⟩) e
    simp only [Sum.elim_inr, mul_comm _ (toX v).sc] at e
    have e1 := (div_of (this y)).symm.trans ((congrArg (· / (toX v).sc) e).trans (div_of (this z)))
    have e2 := (mod_of (this y)).symm.trans ((congrArg (· % (toX v).sc) e).trans (mod_of (this z)))
    rcases y with y | y <;> rcases z with z | z <;> simp [Fin.ext_iff] at e2 ⊢ <;> omega
  · rintro (⟨⟨⟩⟩ | ⟨a, y⟩)
    have : y.elim (0 + ·.1) (4 + ·.1) < (toX v).sc := by rcases y with a | a <;> simp [XL.sc, toX]; omega
    have := Nat.mul_le_mul_right (toX v).sc (show a.1 ≤ 6 by omega)
    simp only [Sum.elim_inr]; omega
  rintro a _ c ⟨rfl, c1, c2, c3⟩
  refine .send fun m _ => ?_
  rw [c2]
  refine sim_folds (h := h) hf 3 0 m vl sl _ _ _ _ _ _ _ (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) fun Y z vl' c' χ a' ω h1 h2 h3 => ?_
  dsimp only
  rw [List.toArray_ofFn]
  have hω : ∀ y g, ω (rowT v y g) = a.ev (eqt ((Array.ofFn Y)[·]!) 1 4) y g := fun y g => by
    rw [h3, ← c3]
    refine congrArg c.2.1 (funext fun z => ?_)
    show PolyMultLevels.eqw Y z.1 * rowT v y g z.2 = cellT v.lm _ y g (Nat.ofBits z.1) z.2
    rw [cellT, eqt_N _ (Nat.ofBits_lt_two_pow z.1), eqw_A, rowT]
  refine (sim_tail h8 h1 (fun p b => congrArg (co[·]!) (Nat.add_assoc _ _ _).symm) h2 hω).bindAt fun t o tr => ?_
  have := hup (Us ++ [U]) _ _ fun U' => sim_hand κ hq w (fit.trans (Nat.mul_le_mul_left _ w')) (U' := U') tr Y
  rw [List.length_append] at this
  refine this.bind ?_
  rintro ts _ e ⟨Os, _, l, rfl, et, ln, e1, nm⟩
  refine .pure ⟨U :: Os, _, ts, List.append_assoc .., rfl, by rw [et, List.length_cons, ln], ⟨c1, tr.test, e1⟩, ?_⟩
  rintro _ ⟨φ, T, rfl, t0, big⟩
  refine table_cons hp h (nm T t0) fun r lt => ?_
  generalize hA : tab 10 (t.2.2.2[·]!) ++ eqt ((Array.ofFn Y)[·]!) 1 4 = A
  have a1 : ∀ i < 10, A[i]! = t.2.2.2[i]! := fun i l => by rw [← hA, app_l _ (by simpa), tab_get _ l]
  have P : ∀ q (l : q ∈ range v.n), pass ⟨v.n, v.w, v.lm, v.H, 1 :: A.toList⟩ ((GOf v (flat M (tabN κ T))).eval (om q)) q (colsOf v U q) ↔
      (⟨omB q, mem_image_of_mem _ l⟩ : Dom v.n) ∈ o.pass (fun x => FoldTowerTests.foldAll true Y (orc v U x.1)) (readG x4 (bas v κ) T) := fun q l => by
    simp only [Lvl.End.pass, mem_filter, mem_univ, true_and]
    rw [← (algebraMap B32 F).injective.eq_iff, G_eq κ h w' fit, trB_eq,
      fold_orc w U Y ((mem_range.1 l).trans_le n32), pass, if_pos List.head?_cons, beq_iff_eq, tr.ζ, ← a1 0 (by decide)]
    refine iff_of_eq (congrArg (_ = trB ·) (congrArg₂ _ (lam_eq (h := h) (tr.Z.trans (nv_congr fun i l => (a1 _ (by omega)).symm)) _).symm
      (congrArg _ (funext fun r => congrArg (· * _) ?_))))
    rw [← hA]; exact app_r _ r (by simp)
  generalize o.pass _ _ = S at big P
  have inj : Function.Injective fun x : Dom v.n => pos x.1 := by
    rintro ⟨_, y⟩ ⟨_, y'⟩ (e : pos _ = pos _)
    obtain ⟨q, l, rfl⟩ := mem_image.1 y
    obtain ⟨q', l', rfl⟩ := mem_image.1 y'
    rw [pos_om ((mem_range.1 l).trans_le n32), pos_om ((mem_range.1 l').trans_le n32)] at e
    cases e; rfl
  refine frac_of (E := (S \ (code v h).fit φ fun x => orc v U x.1).image fun x => pos x.1) (by have := h.k; omega) (nv_deg _ _) (by
    rw [degree_pow, Xp_deg, Lv.k, nsmul_eq_mul, mul_comm]; norm_cast) ((card_image_of_injective _ inj).symm ▸ big.trans (card_le_card_of_injOn _ ?_ inj.injOn)) fun q m n => ?_
  swap
  · rintro ⟨_, y⟩ u
    obtain ⟨q, l, rfl⟩ := mem_image.1 y
    rw [mem_coe, mem_filter]
    dsimp only
    rw [pos_om ((mem_range.1 l).trans_le n32)]
    exact ⟨l, (P q l).2 u⟩
  · obtain ⟨l, u⟩ := mem_filter.1 m
    have e := pos_om ((mem_range.1 l).trans_le n32)
    have := congrFun ((FoldTowerTests.Code.mem_fit _).1 (by_contra fun y => n (mem_image.2 ⟨_, mem_sdiff.2 ⟨(P q l).1 u, y⟩, by dsimp only; exact e⟩))) ((cubeE 4).symm ⟨r, lt.trans_le w⟩)
    rw [orc, show Nat.ofBits ((cubeE 4).symm ⟨r, lt.trans_le w⟩) = r from
      congrArg Fin.val ((cubeE 4).apply_symm_apply ⟨r, lt.trans_le w⟩), if_pos lt, e] at this
    refine Eq.trans ?_ this
    rw [← code_poly v h fun I => dif_pos ⟨lt.trans_le w, I.2⟩]
    rfl
end ByteValidator.SealLevels
