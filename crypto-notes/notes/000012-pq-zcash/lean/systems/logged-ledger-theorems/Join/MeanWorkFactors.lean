import Join.SealGame
/-! Use.bound is linear in each finder's excess over its work factor, so work factors may hold in the mean over constants
drawn before the run. -/
open Finset BigOperators Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace LoggedLedger
open TapeTheorems TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car TapeTheorems.CompiledLine.Sys TapeTheorems.CompiledLine.Main TapeTheorems.Space
variable {S : Sys} {B : Heads S} (M : Main S)
theorem work' (n : ℕ) {f : S.Item → ℝ} {A A' : M.X → M.Tapes → S.Item → Prop} {g : M.X → M.Tapes → S.Item → ℝ} {u Z c : ℝ}
    (f0 : ∀ a, 0 ≤ f a) (g0 : ∀ ω tp a, 0 ≤ g ω tp a) (Z0 : 0 < Z) (u0 : 0 ≤ u)
    (mono : ∀ ω tp tp' a, (∀ x, tp x <+: tp' x) → A ω tp a → A ω tp' a) (imp : ∀ ω tp a, A ω tp a → A' ω tp a)
    (hc : ∀ n, M.SI n (fun ω tp a => f a * g ω tp a) ≤ c) : M.SI n (fun ω tp a => f a * ind (A ω tp a)) ≤ u * (Z + c) +
    Z * ((M.space.MeanU fun ω tp => ∑ a ∈ M.Need ω.1, f a / Z * ind (A' ω tp a)).toReal -
      u * (M.space.MeanU fun ω tp => 1 + ∑ a ∈ M.Need ω.1, f a / Z * g ω tp a).toReal) := by
  have fz := fun a => div_nonneg (f0 a) Z0.le
  have p := fun (E : M.X → M.Tapes → S.Item → Prop) ω tp => sum_nonneg fun a (_ : a ∈ M.Need ω.1) => mul_nonneg (fz a) (ind_nonneg (E ω tp a))
  have q := fun (ω : M.X) tp => add_nonneg zero_le_one (sum_nonneg fun a (_ : a ∈ M.Need ω.1) => mul_nonneg (fz a) (g0 ω tp a))
  have r : ∀ n, M.space.Mean n (fun ω tp => 1 + ∑ a ∈ M.Need ω.1, f a / Z * g ω tp a) ≤ 1 + c / Z := fun n => by
    simp only [Mean_add, Mean_run, Law.E_const, div_mul_eq_mul_div, ← sum_div, Mean_div]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right (hc n) Z0.le)
  have a := (ENNReal.ofReal_le_iff_le_toReal ((M.space.MeanU_le (p A') fun n => (M.space.Mean_mono n fun ω _ _ => sum_le_sum fun a _ =>
    mul_le_of_le_one_right (fz a) (ind_le_one _)).trans_eq (M.space.Mean_run n _)).trans_lt ENNReal.ofReal_lt_top).ne).1
    ((M.space.le_MeanU (p A) (fun ω tp tp' x => sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (ind_mono (mono ω tp tp' a x)) (fz a)) n).trans
      (Bind.MeanU_mono _ fun _ _ => sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (ind_mono (imp _ _ _)) (fz a)))
  have b := mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal ((M.space.Mean_nonneg 0 q).trans (r 0)) (M.space.MeanU_le q r))
    (mul_nonneg Z0.le u0)
  rw [show Z * u * (1 + c / Z) = u * (Z + c) by field_simp] at b
  generalize ENNReal.toReal _ = x at a ⊢
  simp only [div_mul_eq_mul_div (f _), ← sum_div, Mean_div] at a
  have : M.SI n _ ≤ _ := (div_le_iff₀ Z0).mp a
  linarith
/-- The finders: Dev by class, Col; heads by class, witnesses. -/
abbrev Finder (K : Type) := (K ⊕ Unit) ⊕ K ⊕ Unit
namespace Use
variable {M} (U : Use B M)
/-- The budgets of Hyp. -/
structure Fix (_ : Use B M) (Q T : ℕ) (N Ws : ℝ) (Wd : B.Kd → ℝ) : Prop where
  hQ : ∀ H, M.t.nq H ≤ Q
  QT : Q ≤ T
  hT : ∀ s, #(M.flds s) ≤ T
  hN : ∀ H, #(M.Need H) ≤ N
  Z0 : 0 < N * S.wb
  Ws0 : 0 < Ws
  Wd0 : ∀ k, 0 < Wd k
/-- A finder's chance, as in Hyp. -/
noncomputable def wins (N : ℝ) : Finder B.Kd → ℝ
  | .inl (.inl k) => (M.space.MeanU fun ω tp => ∑ a ∈ M.Need ω.1, ind (B.cls a.rc.id = k) * a.w / (N * S.wb) * ind (B.DevWin M ω tp a)).toReal
  | .inl (.inr _) => (M.space.MeanU fun ω tp => ∑ a ∈ M.Need ω.1, a.wh / (N * S.wb) * ind (M.ColWin ω tp a)).toReal
  | .inr (.inl k) => M.space.μ.P (U.HeadWin k)
  | .inr (.inr _) => M.space.PP.real (Ev U.Solved)
/-- Its mean number of runs, as in Hyp (finite: Hyp.excess). -/
noncomputable def time (_ : Use B M) (N : ℝ) : Finder B.Kd → ℝ
  | .inl (.inl k) => (M.space.MeanU fun ω tp => 1 + ∑ a ∈ M.Need ω.1, ind (B.cls a.rc.id = k) * a.w / (N * S.wb) * M.devTime ω tp a).toReal
  | .inl (.inr _) => (M.space.MeanU fun ω tp => 1 + ∑ a ∈ M.Need ω.1, a.wh / (N * S.wb) * M.colTime ω tp a).toReal
  | .inr (.inl k) => 1 + M.space.μ.E fun ω => ∑ a ∈ M.Need ω.1, ind (¬ S.leaf a.rc.id) * ind (Holds B k a.rc.id a.rc.hd a.c) * M.rc ω.1 a
  | .inr (.inr _) => (M.space.MeanU fun ω tp => 2 + ∑ a ∈ M.Need ω.1, ind (¬ S.leaf a.rc.id) * ind (∃ k, Holds B k a.rc.id a.rc.hd a.c) *
      M.rc ω.1 a + ∑ a ∈ M.Need ω.1, (M.fillTime ω tp a + ind (S.leaf a.rc.id))).toReal
/-- Chance less what the work factor allows. -/
noncomputable def excess (T N Ws : ℝ) (Wd : B.Kd → ℝ) (f : Finder B.Kd) : ℝ :=
  U.wins N f - T / f.elim (Sum.elim Wd fun _ => S.W) (Sum.elim Wd fun _ => Ws) * U.time N f
variable (ok : S.OK)
include ok
/-- Hyp is Fix with no excess. -/
theorem Hyp.excess {Q T : ℕ} {N Ws : ℝ} {Wd} (h : U.Hyp Q T N Ws Wd) : U.Fix Q T N Ws Wd ∧ ∀ f, U.excess T N Ws Wd f ≤ 0 := by
  have k : ∀ {a b : ENNReal} {u c : ℝ}, 0 < u → a ≤ .ofReal (T / u) * b → b ≤ .ofReal c → a.toReal - T / u * b.toReal ≤ 0 := fun u0 x y =>
    sub_nonpos.2 ((ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (y.trans_lt ENNReal.ofReal_lt_top).ne) x).trans_eq
      (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]))
  have t : ∀ {f : S.Item → ℝ} {g : M.X → M.Tapes → S.Item → ℝ} {c}, (∀ a, 0 ≤ f a) → (∀ ω tp a, 0 ≤ g ω tp a) →
      (∀ n, M.SI n (fun ω tp a => f a * g ω tp a) ≤ c) → M.space.MeanU (fun ω tp => 1 + ∑ a ∈ M.Need ω.1, f a / (N * S.wb) * g ω tp a) ≤
      .ofReal (1 + c / (N * S.wb)) := fun f0 g0 hc => M.space.MeanU_le (fun _ _ => add_nonneg zero_le_one (sum_nonneg fun a _ =>
        mul_nonneg (div_nonneg (f0 a) h.Z0.le) (g0 _ _ _))) fun n => by
    simp only [Mean_add, Mean_run, Law.E_const, div_mul_eq_mul_div, ← sum_div, Mean_div]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right (hc n) h.Z0.le)
  have wk := fun k id hd c => mul_nonneg (ind_nonneg (B.cls id = k)) (w0 ok id hd c)
  refine ⟨⟨h.hQ, h.QT, h.hT, h.hN, h.Z0, h.Ws0, h.Wd0⟩, ?_⟩
  rintro ((j | _) | j | _)
  · exact k (h.Wd0 j) (h.dev j) (t (fun a => wk _ _ _ _) devTime_nonneg fun n => dev_cost M n (fun id hd c => ind (B.cls id = j) * S.w id hd c) (wk j))
  · exact k ok.W0 h.col (t (fun a => wh0 ok _ _ _) colTime_nonneg (M.col_cost ok))
  · exact sub_nonpos.2 (h.head j)
  · exact k h.Ws0 h.wide (M.space.MeanU_le (fun ω tp => add_nonneg (add_nonneg zero_le_two (sum_nonneg fun a _ => mul_nonneg
      (mul_nonneg (ind_nonneg _) (ind_nonneg _)) (rc_nonneg ω.1 a))) (sum_nonneg fun a _ => add_nonneg (fillTime_nonneg ω tp a) (ind_nonneg _)))
      (wide_time B M ok))
/-- Use.bound with no work factor assumed. -/
theorem bound' {Ψ} (wt : S.Weights Ψ) {Q T : ℕ} {N Ws m : ℝ} {Wd} (h : U.Fix Q T N Ws Wd) (hm : S.Max (charge B Ψ T Ws Wd) m) :
    M.law.P U.Win ≤ M.law.P U.Short + M.law.P (fun H => ¬ M.Clash H ∧ ¬ M.Read H) + flat B Q T N Ws Wd +
      m * M.law.E (fun H => M.t.nq H) + ∑ f : Finder B.Kd, f.elim (fun _ => N * S.wb) (fun _ => 1) * U.excess T N Ws Wd f := by
  have T0 : (0 : ℝ) ≤ T := T.cast_nonneg
  have TW := div_nonneg T0 ok.W0.le
  have TW' := fun k => div_nonneg T0 (h.Wd0 k).le
  have u0 := div_nonneg T0 h.Ws0.le
  have wk := fun k id hd c => mul_nonneg (ind_nonneg (B.cls id = k)) (w0 ok id hd c)
  have one : ∀ (j : B.Kd) (f : B.Kd → ℝ) (x : ℝ), ∑ k, f k * (ind (j = k) * x) = f j * x := fun j f x => by simp [ind]
  have t0 := fun (ω : M.X) tp => add_nonneg (add_nonneg zero_le_two (sum_nonneg fun a (_ : a ∈ M.Need ω.1) => mul_nonneg
    (mul_nonneg (ind_nonneg (¬ S.leaf a.rc.id)) (ind_nonneg (∃ k, Holds B k a.rc.id a.rc.hd a.c))) (rc_nonneg ω.1 a)))
    (sum_nonneg fun a (_ : a ∈ M.Need ω.1) => add_nonneg (fillTime_nonneg ω tp a) (ind_nonneg (S.leaf a.rc.id)))
  have s1 : M.space.PP.real (Ev U.Solved) ≤ _ + U.excess T N Ws Wd (.inr (.inr ())) := (add_sub_cancel _ _).ge.trans (add_le_add
    (mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal ((M.space.Mean_nonneg 0 t0).trans (wide_time B M ok 0))
      (M.space.MeanU_le t0 (wide_time B M ok))) u0) le_rfl)
  have s2 := (M.space.μ.P_exists univ U.HeadWin).trans (sum_le_sum fun k _ => show _ ≤ _ + U.excess T N Ws Wd (.inr (.inl k)) from
    (add_sub_cancel _ _).ge.trans (add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl ((M.space.Mean_run 0 _).ge.trans
      (M.rc_le (fun id hd c => ind (Holds B k id hd c)) fun _ _ _ => ind_nonneg _))) (TW' k)) le_rfl))
  have s5 := U.split ok
  have s6 := M.not_open Q T h.hQ h.hT h.QT le_rfl
  have s7 := budget_mean M (fun id hd c i => ?_) hm
  swap
  · have := w0 ok id hd c; have := wh0 ok id hd c; have := ok.ε0 id i; have := ok.W0; have := h.Wd0 (B.cls id)
    have := wt.Ψ0 id hd c; have := Xi0 B ok h.Wd0 this (S.types id hd c); have := ind_nonneg (∃ k, Holds B k id hd c)
    have := h.Ws0; have := ind_nonneg (i = S.last id); have := ind_nonneg (S.leaf id)
    have := (S.rp id hd c).ζ0; have := (S.rp id hd c).n0
    have := ind_nonneg (i = 0); have := ind_nonneg (¬ S.leaf id ∧ i = S.io id)
    have := (ΛNL0 id hd c i).2
    have : 0 ≤ ∑ k, ind (Holds B k id hd c) / Wd k := sum_nonneg fun k _ => div_nonneg (ind_nonneg _) (h.Wd0 k).le
    unfold charge; positivity
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨c1, h1⟩ : ∃ c, ∀ n, M.SI n _ ≤ c := ⟨_, M.dev_cost ok⟩
  obtain ⟨c2, h2, e2⟩ : ∃ c, (∀ n, M.SI n _ ≤ c) ∧ c = _ := ⟨_, M.col_cost ok, rfl⟩
  obtain ⟨c3, h3⟩ : ∃ c, ∀ n, M.SI n _ ≤ c := ⟨_, M.fill_cost ok⟩
  obtain ⟨k, hk⟩ := exists_nat_gt ((c1 + c2 + c3) / η)
  have n0 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  have small : (c1 + c2 + c3) / (k + 1 : ℕ) ≤ η := by
    rw [div_le_iff₀ n0]; rw [div_lt_iff₀ hη] at hk; push_cast; nlinarith
  have a1 := (M.space.compl_le (A := Good M) (B := Wins M) (fun _ _ _ p g => ⟨g.1, fun a ha => (g.2 a ha).imp
    fun b x => ⟨x.1, fun l => (x.2.1 l).wit x.1 p, x.2.2⟩⟩) (k + 1)).trans (fail_le M ok _ n0)
  have a2 := M.missed_le ok (k + 1) wt
  have a3 := M.dirty_le ok (k + 1)
  have a4 := M.caught_le ok _ n0
  have a5 : ∀ j, _ ≤ _ + N * S.wb * U.excess T N Ws Wd (.inl (.inl j)) := fun j => work' M (k + 1) (u := T / Wd j) (f := fun a => ind (B.cls a.rc.id = j) * a.w)
    (A := M.DevWin) (fun a => wk _ _ _ _) devTime_nonneg h.Z0 (TW' j) (fun _ _ _ _ => DevWin.mono) (fun _ _ _ => B.dev_win) fun n =>
      dev_cost M n (fun id hd c => ind (B.cls id = j) * S.w id hd c) (wk j)
  replace a5 := sum_le_sum fun j (_ : j ∈ univ) => a5 j
  have a6 : _ ≤ _ + N * S.wb * U.excess T N Ws Wd (.inl (.inr ())) := work' M (k + 1) (u := T / S.W) (f := Item.wh) (A := M.ColWin) (fun a => wh0 ok _ _ _)
    colTime_nonneg h.Z0 TW (fun _ _ _ _ => ColWin.mono) (fun _ _ _ => id) h2
  have a8 := C_terms B M ok wt T T0 h.Wd0
  have a9 := M.SI_add (k + 1) (fun ω tp a => (a.w - 1) * ind (M.Caught ω tp a)) fun ω tp a => ind (M.Caught ω tp a)
  have b1 := div_le_div_of_nonneg_right (h1 (k + 1)) n0.le
  have b2 := div_le_div_of_nonneg_right (h2 (k + 1)) n0.le
  have b3 := div_le_div_of_nonneg_right (h3 (k + 1)) n0.le
  replace a5 : M.SI (k + 1) (fun ω tp a => a.w * ind (M.DevWin ω tp a)) ≤ N * S.wb * ∑ j, T / Wd j +
      M.NN (fun id hd c _ => T / Wd (B.cls id) * S.w id hd c) +
      M.CC (fun id hd c => T / Wd (B.cls id) * ((S.last id + 2) * S.w id hd c)) + ∑ j, N * S.wb * U.excess T N Ws Wd (.inl (.inl j)) := by
    simp only [mul_add (_ / Wd _), sum_add_distrib, NN_sum, CC_sum, SI_sum, one] at a5
    refine le_trans (le_of_eq ?_) (a5.trans_eq (congrArg (· + _) ?_))
    · exact congrArg _ (by funext ω tp a; simp [ind])
    · rw [← sum_mul, mul_comm, add_assoc]
      exact congrArg _ (congrArg _ (congrArg _ (by funext id hd c; simp [ind])))
  simp only [mul_add (_ / Wd _), sum_add_distrib, NN_sum, mul_one] at s2
  have e : M.NN (charge B Ψ T Ws Wd) = M.NN (fun id hd c i => S.w id hd c * S.ε id i) +
      M.NN (fun id hd c _ => T / Wd (B.cls id) * S.w id hd c) +
      T / S.W * M.NN (fun id hd c i => ind (i = 0) * S.wh id hd c * S.ℓ id) +
      M.NN (fun id hd c i => ind (¬ S.leaf id ∧ i = S.io id) * ((1 + Ψ id hd c) * (S.rp id hd c).ζ)) +
      M.NN (fun id hd c i => ∑ k, T / Wd k * (ind (¬ S.leaf id ∧ i = S.io id) * ((S.rp id hd c).n * ind (Holds B k id hd c)))) +
      M.NN (fun id hd c i => ind (¬ S.leaf id ∧ i = S.io id) *
        ((S.rp id hd c).n * (T * Xi B Wd (Ψ id hd c) (S.types id hd c)))) + T / Ws * (M.NN (fun id hd c i =>
      ind (¬ S.leaf id ∧ i = S.io id) * ((S.rp id hd c).n * ind (∃ k, Holds B k id hd c))) +
      M.NN fun id hd c i => S.ΛL id hd c i + ind (i = S.last id) * ind (S.leaf id)) := by
    simp only [← NN_mul, ← NN_add]
    refine congrArg _ ?_
    funext id hd c i
    have : ∑ k, T / Wd k * (ind (¬ S.leaf id ∧ i = S.io id) * ((S.rp id hd c).n * ind (Holds B k id hd c))) =
      ind (¬ S.leaf id ∧ i = S.io id) * ((S.rp id hd c).n * T * ∑ k, ind (Holds B k id hd c) / Wd k) := by
      simp only [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    rw [this]; unfold charge; ring
  simp only [sub_mul (Item.w _) 1, one_mul, sub_add_cancel] at a2 a9
  simp only [SI_add, SI_div, add_div] at a1 a4 small
  rw [e2] at a6
  rw [e] at s7
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, Sum.elim_inl, Sum.elim_inr, one_mul]
  rw [flat, add_mul, one_mul]
  rw [mul_add, mul_add] at s1 a6
  rw [mul_add] at s7
  clear one hk
  linarith
end Use
end LoggedLedger
