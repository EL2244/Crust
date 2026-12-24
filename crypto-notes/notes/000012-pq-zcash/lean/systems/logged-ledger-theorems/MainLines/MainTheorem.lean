import MainLines.Cost
/-! The main theorem. -/
open Finset BigOperators Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace TapeTheorems.CompiledLine.Main
open Car Sys Space
variable {S : Sys} (M : Main S) (ok : S.OK) (n : ℕ)
noncomputable def dirty (ω : M.X) (tp : M.Tapes) (a : S.Item) : ℝ := ind (S.leaf a.rc.id) / (S.e a.rc.id + 1) *
  (M.site ω.1 a (S.last a.rc.id)).elim 0 fun x => M.fillPay x (fun b => M.colInd x b tp) ω (tp x)
include ok
theorem fail_le (n0 : (0 : ℝ) < n) : M.space.Mean n (fun ω tp => ind (¬ M.Good ω tp)) ≤ M.law.P (¬ M.Open ·) +
    M.space.μ.P M.PortWin + M.SI n fun ω tp a => ind (M.Caught ω tp a) + ind (¬ S.leaf a.rc.id) * M.mis ω tp a +
      M.fillTime ω tp a / n + M.dirty ω tp a := by
  rw [show M.law.P (¬ M.Open ·) = M.space.μ.E fun ω => ind (¬ M.Open ω.1) by simp only [space, Law.E_ext, Law.E_const]; rfl,
    Law.P, ← Mean_run _ n, ← Mean_run _ n, SI, ← Mean_add, ← Mean_add]
  refine M.space.Mean_mono n fun ω tp len => ?_
  have t1 := fun a => ind_nonneg (M.Caught ω tp a)
  have t2 := fun a : S.Item => mul_nonneg (ind_nonneg (¬ S.leaf a.rc.id)) (mis_nonneg (ω := ω) (tp := tp) (a := a))
  have t3 := fun a => div_nonneg (fillTime_nonneg ω tp a) n0.le
  have t4 : ∀ a, 0 ≤ M.dirty ω tp a := fun a => mul_nonneg (div_nonneg (ind_nonneg _) (by positivity))
    (elim_nonneg _ fun _ => fillPay_nonneg (fun _ => elim_nonneg _ fun _ => ind_nonneg _) _)
  have nn := fun a (_ : a ∈ M.Need ω.1) => add_nonneg (add_nonneg (add_nonneg (t1 a) (t2 a)) (t3 a)) (t4 a)
  refine (ind_mono (q := (_ ∨ _) ∨ 1 ≤ _) fun no => ?_).trans ((ind_or _ _).trans (add_le_add (ind_or _ _)
    (ind_le (sum_nonneg nn) id)))
  by_contra hc
  push Not at hc
  have lt := fun a ha => (single_le_sum nn (a := a) ha).trans_lt hc.2
  have nc : ∀ a ∈ M.Need ω.1, ¬ M.Caught ω tp a := fun a ha c => by linarith [lt a ha, ind_pos c, t2 a, t3 a, t4 a]
  refine no (good_of ok hc.1.1 hc.1.2 nc (fun a ha l => ?_) fun a ha l b hb =>
    (fill_or ok len ha l hb (nc a ha)).resolve_right ?_)
  · have := lt a ha
    rw [ind_pos l] at this; linarith [t1 a, t3 a, t4 a]
  · rintro (c | c)
    · linarith [lt a ha, (one_le_div n0).mpr c, t1 a, t2 a, t4 a]
    · have : 1 ≤ M.dirty ω tp a := by rwa [dirty, ind_pos l, one_div_mul_eq_div, one_le_div (by positivity)]
      linarith [lt a ha, t1 a, t2 a, t3 a]
/-- The reader bound at each site, times P. -/
theorem miss_le (P : S.Ty → S.Hd → S.Sl → ℝ) (P0 : ∀ id hd c, 0 ≤ P id hd c) :
    M.SI n (fun ω tp a => ind (¬ S.leaf a.rc.id) * P a.rc.id a.rc.hd a.c * M.mis ω tp a) ≤
    M.NN (fun id hd c i => ind (¬ S.leaf id ∧ i = S.io id) * (P id hd c * (S.rp id hd c).ζ)) +
    M.SI n fun ω tp a => ind (¬ S.leaf a.rc.id) * P a.rc.id a.rc.hd a.c * S.α a.rc.id a.rc.hd a.c * M.fls ω tp a := by
  have h1 := M.SS_le n (fun id hd c i => ind (i = S.io id) * (ind (¬ S.leaf id) * P id hd c))
    (fun id hd c _ => (S.rp id hd c).ζ) (fun id hd c _ => S.α id hd c) M.gMiss M.gFalse
    (fun id hd c _ => mul_nonneg (ind_nonneg _) (mul_nonneg (ind_nonneg _) (P0 id hd c)))
    fun x H a h z => loc_miss ok h n (fun l => z (by simp [ind, l])) (not_not.mp fun e => z (by simp [ind, e]))
  simp only [mul_assoc (ind (_ = _)), ← SI_site] at h1
  simp only [ind_and, mul_comm (ind (¬ S.leaf _)) (ind (_ = _)), mul_assoc] at *
  exact h1
/-- The subtraction: missed items against caught items. -/
theorem missed_le {Ψ} (wt : S.Weights Ψ) : M.SI n (fun ω tp a => ind (¬ S.leaf a.rc.id) * M.mis ω tp a) ≤
    M.SI n (fun ω tp a => (a.w - 1) * ind (M.Caught ω tp a)) +
    M.NN fun id hd c i => ind (¬ S.leaf id ∧ i = S.io id) * ((1 + Ψ id hd c) * (S.rp id hd c).ζ) := by
  have h1 := M.miss_le ok n (fun id hd c => 1 + Ψ id hd c) fun id hd c => by linarith [wt.Ψ0 id hd c]
  have h2 := (M.space.Mean_mono n fun ω tp _ => subtract (ω := ω) (tp := tp) ok wt).trans_eq (M.SI_add n _ _)
  have h3 := M.SI_add n (fun ω tp a => ind (¬ S.leaf a.rc.id) * M.mis ω tp a)
    fun ω tp a => ind (¬ S.leaf a.rc.id) * Ψ a.rc.id a.rc.hd a.c * M.mis ω tp a
  simp only [← add_mul, ← mul_one_add] at h3
  unfold SI at *
  linarith
/-- Fill, error. -/
theorem dirty_le : M.SI n M.dirty ≤ M.SI n fun ω tp a => (a.wh - a.w) * ind (M.Col ω tp a) := by
  have f0 : ∀ id, 0 ≤ ind (S.leaf id) / (S.e id + 1 : ℝ) := fun _ => div_nonneg (ind_nonneg _) (by positivity)
  refine (M.SI_site n (fun id _ _ => ind (S.leaf id) / (S.e id + 1)) S.last _).trans_le ((M.SS_le n _ 0
    (fun id _ _ _ => S.v id) _ M.colInd (fun _ _ _ _ => mul_nonneg (ind_nonneg _) (f0 _)) fun x H a h z =>
      loc_dirty ok h n fun e => z (by rw [e, ind_neg (ok.two _).ne, zero_mul])).trans ?_)
  simp only [mul_assoc, ← SI_site, Pi.zero_apply, mul_zero]
  rw [show M.NN (fun _ _ _ _ => 0) = 0 by simp [NN, kw], zero_add]
  refine M.SI_mono n fun ω tp _ a ha => le_of_eq ?_
  obtain ⟨x, h1, h2, -⟩ := ex_site ha le_rfl
  simp only [site_eq.mpr ⟨h1, h2⟩, Option.elim_some, colInd, occ_eq.mpr h1, Sys.wh, Sys.w, ind]
  split_ifs <;> ring
theorem caught_le (n0 : (0 : ℝ) < n) :
    M.SI n (fun ω tp a => a.w * ind (M.Caught ω tp a) + (a.wh - a.w) * ind (M.Col ω tp a)) ≤
    M.SI n (fun ω tp a => a.w * ind (M.DevWin ω tp a)) + M.SI n (fun ω tp a => a.w * M.devTime ω tp a) / n +
    (M.SI n (fun ω tp a => a.wh * ind (M.ColWin ω tp a)) + M.SI n (fun ω tp a => a.wh * M.colTime ω tp a) / n) +
    M.NN fun id hd c i => S.w id hd c * S.ε id i := by
  refine le_trans ?_ (add_le_add le_rfl (M.SS_le' n (fun id hd c _ => S.w id hd c) (fun id _ _ i => S.ε id i) _
    (fun _ _ _ _ => w0 ok _ _ _) fun _ _ _ h => loc_bad ok h n))
  simp only [SS, ← SI_div, ← SI_add]
  refine M.SI_mono n fun ω tp len a ha => ?_
  have k : ∀ {p q : Prop} {t : ℝ}, 0 ≤ t → (p → q ∨ n ≤ t) → ind p ≤ ind q + t / n := fun t0 h => (ind_mono h).trans
    ((ind_or _ _).trans (add_le_add le_rfl (ind_le (div_nonneg t0 n0.le) (one_le_div n0).mpr)))
  have h1 := mul_le_mul_of_nonneg_left (k (devTime_nonneg ω tp a) (dev_or len)) (w0 ok a.rc.id a.rc.hd a.c)
  have h2 := mul_le_mul_of_nonneg_left (k (colTime_nonneg ω tp a) (col_or ok len)) (wh0 ok a.rc.id a.rc.hd a.c)
  have h3 : ind (M.Caught ω tp a) ≤ ind (M.Dev ω tp a) + ind (M.Col ω tp a) +
      ∑ x, ind (M.At x ω.1 a ∧ M.bad x tp (M.chal x.1 ω.1)) := (ind_or _ _).trans (add_le_add (ind_or _ _)
    ((ind_mono fun ⟨x, h⟩ => ⟨x, mem_univ _, h⟩).trans (ind_exists univ _)))
  have h4 := mul_le_mul_of_nonneg_left h3 (w0 ok a.rc.id a.rc.hd a.c)
  simp only [mul_left_comm (ind _) (S.w _ _ _), ← mul_sum, ← ind_and, mul_div_assoc]
  linarith
omit ok in
theorem work {f : S.Item → ℝ} {A : M.X → M.Tapes → S.Item → Prop} {g : M.X → M.Tapes → S.Item → ℝ} {T W Z c : ℝ}
    (f0 : ∀ a, 0 ≤ f a) (g0 : ∀ ω tp a, 0 ≤ g ω tp a) (Z0 : 0 < Z) (TW : 0 ≤ T / W)
    (mono : ∀ ω tp tp' a, (∀ x, tp x <+: tp' x) → A ω tp a → A ω tp' a)
    (h : M.space.MeanU (fun ω tp => ∑ a ∈ M.Need ω.1, f a / Z * ind (A ω tp a)) ≤
      .ofReal (T / W) * M.space.MeanU fun ω tp => 1 + ∑ a ∈ M.Need ω.1, f a / Z * g ω tp a)
    (hc : ∀ n, M.SI n (fun ω tp a => f a * g ω tp a) ≤ c) : M.SI n (fun ω tp a => f a * ind (A ω tp a)) ≤ T / W * (Z + c) := by
  have fz := fun a => div_nonneg (f0 a) Z0.le
  have := M.space.of_work (c := 1 + c / Z) (f := fun ω tp => ∑ a ∈ M.Need ω.1, f a / Z * ind (A ω tp a))
    (g := fun ω tp => 1 + ∑ a ∈ M.Need ω.1, f a / Z * g ω tp a) (fun _ _ => sum_nonneg fun a _ => mul_nonneg (fz a) (ind_nonneg _))
    (fun _ _ => add_nonneg zero_le_one (sum_nonneg fun a _ => mul_nonneg (fz a) (g0 _ _ _)))
    (fun ω tp tp' p => sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (ind_mono (mono ω tp tp' a p)) (fz a)) TW h
    (fun n => by
      simp only [Mean_add, Mean_run, Law.E_const, div_mul_eq_mul_div, ← sum_div, Mean_div]
      exact add_le_add le_rfl (div_le_div_of_nonneg_right (hc n) Z0.le)) n
  simp only [div_mul_eq_mul_div (f _), ← sum_div, Mean_div] at this
  exact ((div_le_iff₀ Z0).mp this).trans_eq (by field_simp)
/-- The terms in C. -/
theorem C_terms (T : ℝ) (T0 : 0 ≤ T) (G : S.Ty → S.Hd → S.Sl → ℝ) (G0 : ∀ id hd c, 0 ≤ G id hd c)
    (hG : ∀ H, ∀ a ∈ M.Need H, ¬ S.leaf a.rc.id →
      (a.R.map fun r => ∑ c ∈ S.live r, S.w r.id r.hd c).sum ≤ G a.rc.id a.rc.hd a.c) :
    T / S.W' * M.CC (fun id hd c => (S.last id + 2) * S.w id hd c) +
    T / S.W * M.CC (fun id hd c => (S.t id + 2) * S.wh id hd c) ≤ M.NN fun id hd c i => ind (¬ S.leaf id ∧ i = S.io id) *
      ((S.rp id hd c).n * (T * S.Ξ id hd c * G id hd c)) := by
  have W0 := ok.W0
  have W0' := ok.W0'
  rw [← CC_lin]
  refine M.C_le _ _ (fun id hd c => by have := w0 ok id hd c; have := wh0 ok id hd c; positivity)
    (fun id hd c => mul_nonneg (mul_nonneg T0 (Ξ0 _ _ _)) (G0 _ _ _)) fun H a ha nl => ?_
  obtain ⟨ad, -⟩ := ((loc' ha).2.2.2 _ _ (content ha)).2 nl
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hG H a ha nl) (mul_nonneg T0 (Ξ0 _ _ _)))
  rw [← List.sum_map_mul_left]
  refine List.sum_le_sum fun r hr => le_trans (sum_le_sum (g := fun c => T * S.Ξ a.rc.id a.rc.hd a.c * S.w r.id r.hd c)
    fun c _ => le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((le_fold _).2 _ (List.mem_map_of_mem (ad ▸ List.mem_map_of_mem hr : r.id ∈ _))) T0) (w0 ok _ _ _))) (le_of_eq (by simp [← mul_sum]))
  unfold Sys.wh Sys.w; split_ifs <;> ring
theorem Λ0 {T : ℝ} (T0 : 0 ≤ T) {P G} (P0 : ∀ id hd c, 0 ≤ P id hd c) (G0 : ∀ id hd c, 0 ≤ G id hd c) (id hd c i) :
    0 ≤ S.Λ T P G id hd c i := by
  have := w0 ok id hd c; have := wh0 ok id hd c; have := ok.ε0 id i; have := ok.W0; have := ok.W0'
  have := P0 id hd c; have := G0 id hd c; have := Ξ0 id hd c; have := (S.rp id hd c).ζ0; have := (S.rp id hd c).n0
  have := ind_nonneg (i = 0); have := ind_nonneg (¬ S.leaf id ∧ i = S.io id)
  unfold Sys.Λ; positivity

omit n in
/-- The main theorem, failure probability before the order and budget lemmas. -/
theorem fail_NN {T N : ℝ} (T0 : 0 ≤ T) (Z0 : 0 < N * S.wb) (hw : M.Work T N) (P G : S.Ty → S.Hd → S.Sl → ℝ)
    (G0 : ∀ id hd c, 0 ≤ G id hd c) (hG : ∀ H, ∀ a ∈ M.Need H, ¬ S.leaf a.rc.id →
      (a.R.map fun r => ∑ c ∈ S.live r, S.w r.id r.hd c).sum ≤ G a.rc.id a.rc.hd a.c)
    (hP : ∀ n, M.SI n (fun ω tp a => ind (¬ S.leaf a.rc.id) * M.mis ω tp a) ≤
      M.SI n (fun ω tp a => (a.w - 1) * ind (M.Caught ω tp a)) +
      M.NN fun id hd c i => ind (¬ S.leaf id ∧ i = S.io id) * (P id hd c * (S.rp id hd c).ζ)) :
    M.space.PP.real (Ev M.Wins)ᶜ ≤
    M.law.P (¬ M.Open ·) + T / S.W' + N * S.wb * T * (1 / S.W' + 1 / S.W) + M.NN (S.Λ T P G) := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨c1, h1, e1⟩ : ∃ c, (∀ n, M.SI n _ ≤ c) ∧ c = _ := ⟨_, M.dev_cost ok, rfl⟩
  obtain ⟨c2, h2, e2⟩ : ∃ c, (∀ n, M.SI n _ ≤ c) ∧ c = _ := ⟨_, M.col_cost ok, rfl⟩
  obtain ⟨c3, h3⟩ : ∃ c, ∀ n, M.SI n _ ≤ c := ⟨_, M.fill_cost ok⟩
  obtain ⟨k, hk⟩ := exists_nat_gt ((c1 + c2 + c3) / η)
  have n0 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  have small : (c1 + c2 + c3) / (k + 1 : ℕ) ≤ η := by
    rw [div_le_iff₀ n0]; rw [div_lt_iff₀ hη] at hk; push_cast; nlinarith
  have TW := div_nonneg T0 ok.W0.le
  have TW' := div_nonneg T0 ok.W0'.le
  have a1 := (M.space.compl_le (A := M.Good) (B := M.Wins) (fun _ _ _ p h => h.wins p) (k + 1)).trans (M.fail_le ok _ n0)
  have a2 := hP (k + 1)
  have a3 := M.dirty_le ok (k + 1)
  have a4 := M.caught_le ok _ n0
  have a5 := M.work (k + 1) (f := Item.w) (A := M.DevWin) (fun a => w0 ok _ _ _) devTime_nonneg Z0 TW' (fun _ _ _ _ => DevWin.mono) hw.dev h1
  have a6 := M.work (k + 1) (f := Item.wh) (A := M.ColWin) (fun a => wh0 ok _ _ _) colTime_nonneg Z0 TW (fun _ _ _ _ => ColWin.mono) hw.col h2
  have a7 := hw.port.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl M.TN_le) TW')
  have a8 := M.C_terms ok T T0 G G0 hG
  have a9 := M.SI_add (k + 1) (fun ω tp a => (a.w - 1) * ind (M.Caught ω tp a)) fun ω tp a => ind (M.Caught ω tp a)
  have b1 := div_le_div_of_nonneg_right (h1 (k + 1)) n0.le
  have b2 := div_le_div_of_nonneg_right (h2 (k + 1)) n0.le
  have b3 := div_le_div_of_nonneg_right (h3 (k + 1)) n0.le
  have e : M.NN (S.Λ T P G) = M.NN (fun id hd c i => S.w id hd c * S.ε id i) + T / S.W' * M.NN (fun id hd c _ => S.w id hd c) +
      T / S.W * M.NN (fun id hd c i => ind (i = 0) * S.wh id hd c * S.ℓ id) +
      M.NN (fun id hd c i => ind (¬ S.leaf id ∧ i = S.io id) * (P id hd c * (S.rp id hd c).ζ)) +
      T / S.W' * M.NN (fun id hd c i => ind (¬ S.leaf id ∧ i = S.io id) * (S.rp id hd c).n) +
      M.NN fun id hd c i => ind (¬ S.leaf id ∧ i = S.io id) *
        ((S.rp id hd c).n * (T * S.Ξ id hd c * G id hd c)) := by
    simp only [← NN_mul, ← NN_add]
    exact congrArg _ (by funext id hd c i; unfold Sys.Λ; ring)
  simp only [sub_mul (Item.w _) 1, one_mul, sub_add_cancel] at a2 a9
  simp only [SI_add, SI_div, add_div] at a1 a4 small
  rw [e1] at a5
  rw [e2] at a6
  rw [e, show N * S.wb * T * (1 / S.W' + 1 / S.W) = T / S.W' * (N * S.wb) + T / S.W * (N * S.wb) by ring]
  linarith
omit n in
theorem fail_weights {Ψ} (wt : S.Weights Ψ) {T N : ℝ} (T0 : 0 ≤ T) (Z0 : 0 < N * S.wb) (hw : M.Work T N) :
    M.space.PP.real (Ev M.Wins)ᶜ ≤ M.law.P (¬ M.Open ·) + T / S.W' + N * S.wb * T * (1 / S.W' + 1 / S.W) +
      M.NN (S.Λ T (1 + Ψ) (S.F + Ψ)) :=
  M.fail_NN ok T0 Z0 hw _ _ (fun _ _ _ => add_nonneg (F0 _ _ _) (wt.Ψ0 _ _ _)) (fun H a ha nl => by
    obtain ⟨ad, -, -, ru⟩ := ((loc' ha).2.2.2 _ _ (content ha)).2 nl
    refine le_trans (le_of_eq ?_) (add_le_add le_rfl (wt.W _ _ _ _ ru))
    rw [Sys.F, ← ad, List.map_map, ← List.sum_map_add]
    exact congrArg _ (List.map_congr_left fun r _ => by rw [← live_w]; simp [live_card])) fun n => M.missed_le ok n wt
omit ok n in
theorem ΛNL0 (id hd c i) : 0 ≤ S.ΛN id hd c i ∧ 0 ≤ S.ΛL id hd c i := ⟨mul_nonneg (ind_nonneg _) (RP.n0 _),
  add_nonneg (mul_nonneg (ind_nonneg _) (Nat.cast_nonneg _)) (mul_nonneg (ind_nonneg _) (mul_nonneg (RP.n0 _)
    (List.sum_nonneg (List.forall_mem_map.mpr fun _ _ => mul_nonneg (ind_nonneg _) (Nat.cast_nonneg _)))))⟩
end TapeTheorems.CompiledLine.Main
