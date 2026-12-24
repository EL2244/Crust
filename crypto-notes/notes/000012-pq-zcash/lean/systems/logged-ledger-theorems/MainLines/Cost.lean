import MainLines.Path
/-! The subtraction, the descent from the tops, and the costs. -/
open Finset BigOperators Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace TapeTheorems.CompiledLine.Main
open Car Sys Space
variable {S : Sys} (M : Main S)
noncomputable def mis (ω : M.X) (tp : M.Tapes) (a : S.Item) : ℝ := (M.site ω.1 a (S.io a.rc.id)).elim 0 (M.gMiss · ω tp)
noncomputable def fls (ω : M.X) (tp : M.Tapes) (a : S.Item) : ℝ := (M.site ω.1 a (S.io a.rc.id)).elim 0 (M.gFalse · ω tp)
def Good (ω : M.X) (tp : M.Tapes) : Prop := M.Open ω.1 ∧ ¬ M.PortWin ω ∧ ∀ a ∈ M.Need ω.1, ∃ b, M.opn ω a = some b ∧
  if S.leaf a.rc.id then M.Filled ω tp a b else S.Valid a.rc.id a.rc.hd a.c a.R b.y (M.word ω a)
/-- C[f] in draws. -/
noncomputable def CC (f : S.Ty → S.Hd → S.Sl → ℝ) : ℝ :=
  M.space.μ.E fun ω => ∑ a ∈ M.Need ω.1, f a.rc.id a.rc.hd a.c * M.oc ω.1 a
variable {M} {ω : M.X} {a : S.Item} {tp tp' : M.Tapes} (ok : S.OK)
theorem F0 (id hd c) : 0 ≤ S.F id hd c := List.sum_nonneg (List.forall_mem_map.mpr fun _ _ => by
  unfold Sys.cnt; split_ifs <;> positivity)
theorem le_fold (l : List ℝ) : 0 ≤ l.foldr max 0 ∧ ∀ x ∈ l, x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp
  | cons a l ih => exact ⟨ih.1.trans (le_max_right _ _), List.forall_mem_cons.mpr ⟨le_max_left _ _,
      fun x hx => (ih.2 x hx).trans (le_max_right _ _)⟩⟩
theorem Ξ0 (id hd c) : 0 ≤ S.Ξ id hd c := (le_fold _).1
theorem mis_nonneg : 0 ≤ M.mis ω tp a := elim_nonneg _ fun _ => ind_nonneg _
theorem fls_nonneg : 0 ≤ M.fls ω tp a := elim_nonneg _ fun _ => ind_nonneg _
theorem Good.wins (h : M.Good ω tp) (pre : ∀ x, tp x <+: tp' x) : M.Wins ω tp' := by
  obtain ⟨op, np, h⟩ := h
  have chk : ∀ r b, M.Held ω r b → S.Check r b := by
    rintro r b (⟨o, ho, rfl⟩ | hs | ⟨a, ha, j, hj, rfl⟩)
    · exact M.top_ok _ op.2 _ ho
    · exact M.sim_ok _ _ hs
    · obtain ⟨b, -, v⟩ := h a ha
      split_ifs at v with l
      exacts [by simp [leaf_R ha l] at hj, v.1 j r hj]
  let y : S.Qry → S.Port := fun q => if e : ∃ b r, M.Held ω r b ∧ r.q 0 = q then e.choose.y else default
  have key : ∀ r b, M.Held ω r b → b.y = y (r.q 0) := fun r b hb => by
    have e : ∃ b r', M.Held ω r' b ∧ r'.q 0 = r.q 0 := ⟨b, r, hb, rfl⟩
    obtain ⟨r', h1, h2⟩ := e.choose_spec
    refine (Tau.first.inj (not_not.mp fun ne => np ⟨r, b, r', _, hb, h1, ne, ?_⟩ : b.τ 0 = e.choose.τ 0)).1.trans
      (show y (r.q 0) = e.choose.y from dif_pos e).symm
    exact ((chk r b hb).1 0 (Nat.zero_le _)).symm.trans ((Rec.of_q h2).2.2.1.symm.trans
      ((Rec.of_q h2).1 ▸ (chk _ _ h1).1 0 (Nat.zero_le _)))
  refine ⟨op, y, fun a ha => ?_, key⟩
  obtain ⟨b, hb, v⟩ := h a ha
  rw [← key _ b (opn_spec ha hb).2]
  split_ifs at v ⊢
  exacts [v.wit hb pre, v]
include ok
theorem one_le_w (id hd c) : 1 ≤ S.w id hd c := by
  unfold Sys.w; split_ifs; exacts [le_rfl, ok.wn1 _ _ _]
theorem w0 (id hd c) : 0 ≤ S.w id hd c := zero_le_one.trans (one_le_w ok id hd c)
theorem wh0 (id hd c) : 0 ≤ S.wh id hd c := by unfold Sys.wh; split_ifs; exacts [by positivity, w0 ok id hd c]
theorem good_of (op : M.Open ω.1) (np : ¬ M.PortWin ω) (nc : ∀ a ∈ M.Need ω.1, ¬ M.Caught ω tp a)
    (nm : ∀ a ∈ M.Need ω.1, ¬ S.leaf a.rc.id → M.mis ω tp a < 1)
    (fl : ∀ a ∈ M.Need ω.1, S.leaf a.rc.id → ∀ b, M.opn ω a = some b → M.Filled ω tp a b) : M.Good ω tp := by
  have va : ∀ a ∈ M.Need ω.1, ¬ S.leaf a.rc.id → ∀ b, M.opn ω a = some b →
      S.Valid a.rc.id a.rc.hd a.c a.R b.y (M.word ω a) := fun a ha nl b hb => by
    obtain ⟨x, W, hs, t, v⟩ := true_of ok ha nl hb (nc a ha)
    have := nm a ha nl
    simp only [mis, word, hs, Option.elim_some, gMiss] at this ⊢
    rwa [not_not.mp fun ne => this.ne (ind_pos ⟨W, t, ne⟩)]
  have all : ∀ a ∈ M.Need ω.1, ∃ b, M.opn ω a = some b := by
    by_contra no
    push Not at no
    obtain ⟨a, ha, mx⟩ := exists_max_image {a ∈ M.Need ω.1 | ¬ ∃ b, M.opn ω a = some b} (M.rk ω.1)
      (no.imp fun a h => mem_filter.mpr ⟨h.1, not_exists.mpr h.2⟩)
    refine (mem_filter.mp ha).2 (opened_of (mem_filter.mp ha).1 fun a' j _ h3 h4 lt => ?_)
    obtain ⟨b, hb⟩ := not_not.mp fun n => absurd (mx a' (mem_filter.mpr ⟨h3, n⟩)) (not_le.mpr lt)
    exact ⟨_, va a' h3 h4 b hb⟩
  refine ⟨op, np, fun a ha => (all a ha).imp fun b hb => ⟨hb, ?_⟩⟩
  split_ifs with l
  exacts [fl a ha l b hb, va a ha l b hb]
/-- A false item is caught, or its parent is false or missed. -/
theorem false_le (ha : a ∈ M.Need ω.1) (nl : ¬ S.leaf a.rc.id) :
    M.fls ω tp a ≤ ind (M.Caught ω tp a) + (M.up ω.1 a).elim 0 fun z => M.fls ω tp z.1 + M.mis ω tp z.1 := by
  have n2 : 0 ≤ (M.up ω.1 a).elim 0 fun z => M.fls ω tp z.1 + M.mis ω tp z.1 :=
    elim_nonneg _ fun _ => add_nonneg fls_nonneg mis_nonneg
  obtain ⟨x, h1, h2, -⟩ := ex_site ha (ok.io _).le
  rw [fls, site_eq.mpr ⟨h1, h2⟩]
  refine ind_le (add_nonneg (ind_nonneg _) n2) fun f => ?_
  by_cases c : M.Caught ω tp a
  · rw [ind_pos c]; linarith
  refine le_add_of_nonneg_of_le (ind_nonneg _) (not_lt.mp fun lt => f ?_)
  obtain ⟨b, hb⟩ := opened_of ha fun a' j h2 h3 h4 _ => by
    obtain ⟨x', k1, k2, -⟩ := ex_site h3 (ok.io _).le
    simp only [h2, Option.elim_some, fls, mis, word, site_eq.mpr ⟨k1, k2⟩, gFalse, gMiss] at lt ⊢
    obtain ⟨W, t⟩ : ∃ W, M.tru x' ω.1 tp W := not_not.mp fun n => by
      rw [ind_pos n] at lt; linarith [ind_nonneg (∃ W, M.tru x' ω.1 tp W ∧ ω.2 x' ≠ W)]
    obtain rfl : ω.2 x' = W := not_not.mp fun ne => by
      rw [ind_pos (p := ∃ W, M.tru x' ω.1 tp W ∧ ω.2 x' ≠ W) ⟨W, t, ne⟩] at lt
      linarith [ind_nonneg (¬ ∃ W, M.tru x' ω.1 tp W)]
    obtain ⟨z, c, -, v⟩ := t.1
    rw [(c.fix k1).1, (c.fix k1).2.1, (c.fix k1).2.2.1, ← k1.2.2.1] at v
    exact ⟨_, v⟩
  obtain ⟨x', W, hs, t, -⟩ := true_of ok ha nl hb c
  exact ⟨W, h1.uniq (site_eq.mp hs).1 (h2.trans (site_eq.mp hs).2.symm) ▸ t⟩
/-- The subtraction inequality. -/
theorem subtract {Ψ} (wt : S.Weights Ψ) : ∑ a ∈ M.Need ω.1, ind (¬ S.leaf a.rc.id) * (1 + Ψ a.rc.id a.rc.hd a.c) * S.α a.rc.id a.rc.hd a.c *
      M.fls ω tp a ≤ ∑ a ∈ M.Need ω.1, ((a.w - 1) * ind (M.Caught ω tp a) +
      ind (¬ S.leaf a.rc.id) * Ψ a.rc.id a.rc.hd a.c * M.mis ω tp a) := by
  have f0 := fun id hd c => sub_nonneg.mpr (one_le_w ok id hd c)
  have h1 := up_sum (H := ω.1) _ Ψ f0 (fun a => M.fls ω tp a + M.mis ω tp a) (fun _ => add_nonneg fls_nonneg mis_nonneg)
    fun a ha nl => by simp only [live_w]; exact wt.W _ _ _ _ (((loc' ha).2.2.2 _ _ (content ha)).2 nl).2.2.2
  have h2 := sum_le_sum (s := M.Need ω.1) (f := fun a => ind (¬ S.leaf a.rc.id) * (1 + Ψ a.rc.id a.rc.hd a.c) *
      S.α a.rc.id a.rc.hd a.c * M.fls ω tp a + ind (¬ S.leaf a.rc.id) * Ψ a.rc.id a.rc.hd a.c * M.fls ω tp a)
    (g := fun a => (a.w - 1) * ind (M.Caught ω tp a) + (a.w - 1) * (M.up ω.1 a).elim 0 fun z =>
      M.fls ω tp z.1 + M.mis ω tp z.1) fun a ha => by
    by_cases l : S.leaf a.rc.id
    · simp [Sys.w, ind, l]
    · refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left (false_le ok ha l) (f0 _ _ _)).trans_eq (mul_add _ _ _))
      rw [ind_pos l, Sys.w, if_neg l, wt.w_eq]; ring
  simp only [mul_add (_ * _) (M.fls ω tp _), sum_add_distrib] at h1 h2 ⊢
  linarith

omit ok
variable (M) (n : ℕ)
theorem SI_C (f : S.Ty → S.Hd → S.Sl → ℝ) : M.SI n (fun ω _ a => f a.rc.id a.rc.hd a.c * M.oc ω.1 a) = M.CC f :=
  M.space.Mean_run n _
theorem CC_lin (f g : S.Ty → S.Hd → S.Sl → ℝ) (k k' : ℝ) :
    M.CC (fun id hd c => k * f id hd c + k' * g id hd c) = k * M.CC f + k' * M.CC g := by
  simp only [CC, add_mul, sum_add_distrib, mul_assoc, ← mul_sum, Law.E_add, Law.E_mul]
theorem SS_pc (f : S.Ty → S.Hd → S.Sl → ℝ) (ι : S.Ty → ℕ) (f0 : ∀ id hd c, 0 ≤ f id hd c) :
    M.SS n (fun id hd c i => ind (i = ι id) * f id hd c) (fun x ω _ => M.pc x ω) ≤ M.CC f := by
  rw [← SI_site, ← M.SI_C n]
  refine M.SI_mono n fun ω _ _ a _ => mul_le_mul_of_nonneg_left ?_ (f0 _ _ _)
  cases h : M.site ω.1 a (ι a.rc.id)
  exacts [oc_nonneg _ _, by simp [pc, occ_eq.mpr (site_eq.mp h).1]]
theorem rc_le (G : S.Ty → S.Hd → S.Sl → ℝ) (G0 : ∀ id hd c, 0 ≤ G id hd c) :
    M.SI 0 (fun ω _ a => ind (¬ S.leaf a.rc.id) * G a.rc.id a.rc.hd a.c * M.rc ω.1 a) ≤
    M.NN fun id hd c i => ind (¬ S.leaf id ∧ i = S.io id) * ((S.rp id hd c).n * G id hd c) :=
  (M.SI_site 0 (fun id hd c => ind (¬ S.leaf id) * G id hd c) S.io fun x ω _ => (M.read x ω.1).2).trans_le
    ((M.SS_le' 0 _ (fun id hd c _ => (S.rp id hd c).n) _ (fun _ _ _ _ => mul_nonneg (ind_nonneg _)
      (mul_nonneg (ind_nonneg _) (G0 _ _ _))) fun _ _ _ h => loc_read h 0).trans_eq
        (congrArg _ (by funext id hd c i; rw [ind_and]; ring)))
theorem C_le (f G : S.Ty → S.Hd → S.Sl → ℝ) (f0 : ∀ id hd c, 0 ≤ f id hd c) (G0 : ∀ id hd c, 0 ≤ G id hd c)
    (hG : ∀ H, ∀ a ∈ M.Need H, ¬ S.leaf a.rc.id →
      (a.R.map fun r => ∑ c ∈ S.live r, f r.id r.hd c).sum ≤ G a.rc.id a.rc.hd a.c) :
    M.CC f ≤ M.NN fun id hd c i => ind (¬ S.leaf id ∧ i = S.io id) * ((S.rp id hd c).n * G id hd c) :=
  (M.SI_C 0 f).ge.trans ((M.space.Mean_mono 0 fun ω _ _ => up_sum f G f0 (M.rc ω.1) (rc_nonneg _) (hG _)).trans (M.rc_le G G0))
theorem TN_le : M.TN ≤ M.NN fun id hd c i => ind (¬ S.leaf id ∧ i = S.io id) * (S.rp id hd c).n := by
  refine le_trans (le_of_eq ?_) ((M.rc_le 1 fun _ _ _ => zero_le_one).trans_eq (by simp))
  simp only [SI, Mean_run, space, Law.E_ext, Law.E_const]
  refine Law.E_congr _ fun H => sum_congr rfl fun a _ => ?_
  by_cases l : S.leaf a.rc.id
  · rw [rc]
    cases h : M.site H a (S.io a.rc.id)
    exacts [by simp, by simp [Main.read, occ_eq.mpr (site_eq.mp h).1, readK, l]]
  · simp [ind, l]
include ok
/-- Time of the finders, and time of Fill. -/
theorem dev_cost : M.SI n (fun ω tp a => a.w * M.devTime ω tp a) ≤
    M.NN (fun id hd c _ => S.w id hd c) + M.CC fun id hd c => (S.last id + 2) * S.w id hd c := by
  have h1 := M.SS_le n (fun id hd c _ => S.w id hd c) 1 1 _ _ (fun _ _ _ _ => w0 ok _ _ _) fun _ _ _ _ _ => loc_dev n
  have h2 : M.SS n (fun id hd c _ => S.w id hd c) (fun x ω _ => M.pc x ω) ≤ M.CC fun id hd c => (S.last id + 1) * S.w id hd c := by
    rw [← M.SI_C n]
    refine M.SI_mono n fun ω _ _ a ha => le_of_eq ?_
    rw [← sum_At ha, mul_assoc, sum_mul]
    refine sum_congr rfl fun x _ => ?_
    by_cases h : M.At x ω.1 a
    exacts [by simp [pc, occ_eq.mpr h], by simp [ind, h]]
  have h3 := M.CC_lin S.w (fun id hd c => (S.last id + 1) * S.w id hd c) 1 1
  simp only [devTime, mul_add, SI_add, M.SI_C n S.w, mul_sum, mul_left_comm (S.w _ _ _), Pi.one_apply, mul_one, one_mul] at *
  rw [show (fun id hd c => (S.last id + 2) * S.w id hd c) = fun id hd c => S.w id hd c + (S.last id + 1) * S.w id hd c by
    funext id hd c; ring, h3]
  exact (add_le_add le_rfl (h1.trans (add_le_add le_rfl h2))).trans_eq (add_left_comm _ _ _)
theorem col_cost : M.SI n (fun ω tp a => a.wh * M.colTime ω tp a) ≤
    M.NN (fun id hd c i => ind (i = 0) * S.wh id hd c * S.ℓ id) + M.CC fun id hd c => (S.t id + 2) * S.wh id hd c := by
  have h1 := M.SS_le n (fun id hd c i => ind (i = 0) * S.wh id hd c) (fun id _ _ _ => S.ℓ id) (fun id _ _ _ => S.t id + 1) _ _
    (fun _ _ _ _ => mul_nonneg (ind_nonneg _) (wh0 ok _ _ _)) fun _ _ _ h _ => loc_col ok h n
  have h2 := M.SS_pc n (fun id hd c => S.wh id hd c * (S.t id + 1)) (fun _ => 0) fun _ _ _ =>
    mul_nonneg (wh0 ok _ _ _) (by positivity)
  have h3 := M.CC_lin S.wh (fun id hd c => S.wh id hd c * (S.t id + 1)) 1 1
  simp only [one_mul, ← mul_assoc] at h2 h3
  simp only [colTime, mul_add, SI_add, M.SI_C n S.wh, M.SI_site n S.wh (fun _ => 0) fun x ω tp => M.colAt x ω (tp x)]
  rw [show (fun id hd c => (S.t id + 2) * S.wh id hd c) = fun id hd c => S.wh id hd c + S.wh id hd c * (S.t id + 1) by
    funext id hd c; ring, h3]
  linarith
theorem fill_cost : M.SI n M.fillTime ≤ M.NN fun id hd c i => ind (S.leaf id ∧ i = S.last id) * S.v id +
    ind (¬ S.leaf id ∧ i = S.io id) * ((S.rp id hd c).n * S.vs id hd c) := by
  have f0 : ∀ (id : S.Ty) (_ : S.Hd) (_ : S.Sl), 0 ≤ ind (S.leaf id) * (S.v id : ℝ) := fun _ _ _ =>
    mul_nonneg (ind_nonneg _) (Nat.cast_nonneg _)
  have h1 := M.SS_le n (fun id _ _ i => ind (i = S.last id) * ind (S.leaf id)) (fun id _ _ _ => S.v id) (fun id _ _ _ => S.v id)
    _ _ (fun _ _ _ _ => mul_nonneg (ind_nonneg _) (ind_nonneg _)) fun _ _ _ h _ => loc_fill ok h n
  have h2 := (M.SS_pc n _ S.last f0).trans (M.C_le _ S.vs f0 (fun _ hd c => List.sum_nonneg (List.forall_mem_map.mpr fun i _ =>
      f0 i hd c)) fun H a ha nl => le_of_eq (by
    rw [Sys.vs, ← (((loc' ha).2.2.2 _ _ (content ha)).2 nl).1, List.map_map]
    refine congrArg _ (List.map_congr_left fun r _ => ?_)
    by_cases l : S.leaf r.id
    exacts [by simp [Sys.live, l], by simp [ind, l]]))
  simp only [← mul_assoc] at h2
  simp only [NN_add, ind_and (S.leaf _), mul_comm (ind (S.leaf _)), ← mul_assoc]
  exact (M.SI_site n (fun id _ _ => ind (S.leaf id)) S.last _).trans_le (h1.trans (add_le_add le_rfl h2))
end TapeTheorems.CompiledLine.Main
