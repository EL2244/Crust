import MainLines.Extractor
/-! What a site fixes; parents; sums over items as sums over sites; the budget lemma. -/
open Finset BigOperators Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace TapeTheorems.CompiledLine
open Car Sys
namespace Main
variable {S : Sys} {M : Main S} {H H' : M.Run} {a a' : S.Item} {x x' : M.Site}
theorem nc (ha : a ∈ M.Need H) : ¬ M.Clash H := (M.need_ok H a ha).1.1
theorem loc' (ha : a ∈ M.Need H) : S.Local (M.L H) a.o := M.accepted H _ _ (M.need_ok H a ha).2.1
theorem content (ha : a ∈ M.Need H) : a.o.content a.c = some a.R := by
  have := (M.need_ok H a ha).2.2.2
  unfold Item.R
  cases h : a.o.content a.c
  exacts [absurd h this, rfl]
theorem slot_mem (ha : a ∈ M.Need H) : a.c ∈ S.slots a.rc.id := ((loc' ha).2.2.2 _ _ (content ha)).1
theorem leaf_R (ha : a ∈ M.Need H) (l : S.leaf a.rc.id) : a.R = [] :=
  (((loc' ha).2.2.1 l).2 _ _ (content ha)).2
theorem live_mem (ha : a ∈ M.Need H) : a.c ∈ S.live a.rc := by
  unfold Sys.live; split_ifs with l
  exacts [mem_singleton.mpr (((loc' ha).2.2.1 l).2 _ _ (content ha)).1, slot_mem ha]
theorem ex_site (ha : a ∈ M.Need H) {i} (hi : i ≤ S.last a.rc.id) :
    ∃ x, M.At x H a ∧ M.rnd x.1 = i ∧ (x.1, (a.rc.st i).lk, (a.rc.st i).ρ) ∈ M.t.log H := by
  obtain ⟨s, h1, h2⟩ := sampled (nc ha) (loc' ha).1 (M.need_ok H a ha).2.2.1 i hi
  have r : M.rnd s = i := by simp [rnd, h2]
  exact ⟨(s, a.c), ⟨⟨_, h1⟩, ha, rfl, r ▸ hi, r ▸ h2⟩, r, h1⟩
theorem At.uniq (h : M.At x H a) (h' : M.At x' H a) (e : M.rnd x.1 = M.rnd x'.1) : x = x' := by
  obtain ⟨b, hb⟩ := h.1
  obtain ⟨b', hb'⟩ := h'.1
  exact Prod.ext (Prod.mk.inj (Main.uniq hb hb' (by rw [h.2.2.2.2, h'.2.2.2.2, e]))).1 (h.2.2.1.symm.trans h'.2.2.1)
theorem site_eq {i} : M.site H a i = some x ↔ M.At x H a ∧ M.rnd x.1 = i := by
  unfold site; split_ifs with h
  · exact ⟨fun e => Option.some.inj e ▸ h.choose_spec, fun e =>
      congrArg some (h.choose_spec.1.uniq e.1 (h.choose_spec.2.trans e.2.symm))⟩
  · simp only [false_iff]; exact fun e => h ⟨x, e⟩
theorem chal_eq {s b} (h : (s, b) ∈ M.t.log H) : M.chal s H = b.2 := by
  have o : M.On s H := ⟨b, h⟩
  rw [chal, dif_pos o, (Prod.mk.inj (Main.uniq o.choose_spec h rfl)).2]
theorem At.chal (h : M.At x H a) : M.chal x.1 H = (a.rc.st (M.rnd x.1)).ρ := by
  obtain ⟨x', h1, h2, h3⟩ := ex_site h.2.1 h.2.2.2.1
  obtain rfl := h1.uniq h h2
  exact chal_eq h3
theorem at0 (ha : a ∈ M.Need H) {s} (o : M.On s H) (q : (M.t.qry s).1 = a.rc.q 0) : M.site H a 0 = some (s, a.c) := by
  obtain ⟨x, h1, h2, h3⟩ := ex_site ha (Nat.zero_le _)
  obtain ⟨b, hb⟩ := o
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Main.uniq hb h3 (by rw [q, h1.2.2.2.2, h2]))
  rw [h1.2.2.1]; exact site_eq.mpr ⟨h1, h2⟩
/-- A fork point fixes type, header, the earlier rounds, digest and clear part; a site also s_1 and the content. -/
theorem cands (h : M.At x H a) (h' : M.At x' H' a') (e : x.1 = x'.1) : a.rc.id = a'.rc.id ∧ a.rc.hd = a'.rc.hd ∧
    a.rc.past (M.rnd x.1) = a'.rc.past (M.rnd x.1) ∧ a.rc.q (M.rnd x.1) = a'.rc.q (M.rnd x.1) ∧ a.rc.q 0 = a'.rc.q 0 ∧
    (x.2 = x'.2 → a.R = a'.R ∧ M.site H a 0 = M.site H' a' 0) := by
  have q := (Prod.mk.inj (h.2.2.2.2.symm.trans (e ▸ h'.2.2.2.2))).1
  obtain ⟨a1, a2, a3, s0, b1, b2, b3, -⟩ := chain_back (nc h.2.1) (nc h'.2.1) (loc' h.2.1).1 (loc' h'.2.1).1 _ h.2.2.2.1 _
    h.1 (e ▸ h'.1) (congrArg Prod.fst h.2.2.2.2) q
  refine ⟨(Rec.of_q q).1, a1, Rec.past_eq a2, q, a3, fun c => ?_⟩
  have ec : a'.c = a.c := h'.2.2.1.trans (c.symm.trans h.2.2.1.symm)
  exact ⟨(content_eq (nc h.2.1) (nc h'.2.1) (M.need_ok _ _ h.2.1).2.1 (M.need_ok _ _ h'.2.1).2.1 b1 b2 b3 a3 (content h.2.1)
    (ec ▸ content h'.2.1)).1, by rw [at0 h.2.1 b1 b3, at0 h'.2.1 b2 (b3.trans a3), ec]⟩
theorem occ_eq : M.occ x H = some a ↔ M.At x H a := by
  unfold occ; split_ifs with h
  · exact ⟨fun e => Option.some.inj e ▸ h.choose_spec, fun e => congrArg some (M.need_one H _ h.choose_spec.2.1 _ e.2.1
      (cands h.choose_spec e rfl).2.2.2.2.1 (h.choose_spec.2.2.1.trans e.2.2.1.symm))⟩
  · simp only [false_iff]; exact fun e => h ⟨a, e⟩
/-- A needed item with the first query of a placed occurrence has that occurrence's content at its slot; its first site exists, and each record in that content has its first query on the run at an earlier rank than that site. -/
theorem same_slot (ha : a ∈ M.Need H) {o p R} (h : Placed (M.tops H) o p) (q : a.rc.q 0 = o.rc.q 0)
    (hc : o.content a.c = some R) : a.R = R ∧ ∃ x, M.site H a 0 = some x ∧ ∀ (j : ℕ) r, R[j]? = some r →
      ∃ s, M.On s H ∧ (M.t.qry s).1 = r.q 0 ∧ M.rank s < M.rank x.1 := by
  obtain ⟨x, h1, h2, -⟩ := ex_site ha (Nat.zero_le _)
  obtain ⟨rfl, r⟩ := content_eq (nc ha) (nc ha) (M.need_ok _ _ ha).2.1 h h1.1 h1.1 (by rw [h1.2.2.2.2, h2]) q (content ha) hc
  exact ⟨rfl, x, site_eq.mpr ⟨h1, h2⟩, r⟩
variable (M) in
noncomputable def rk (H : M.Run) (a : S.Item) : ℕ := (M.site H a 0).elim 0 fun x => M.rank x.1
/-- The parent is needed, holds rec(u) in its content, and its first query is later. -/
theorem up_spec (ha : a ∈ M.Need H) : (∃ b, a.par = .inl b ∧ (a.o, b) ∈ M.tops H) ∨ ∃ z a' j, a.par = .inr z ∧
    M.up H a = some (a', j) ∧ a' ∈ M.Need H ∧ ¬ S.leaf a'.rc.id ∧ a'.R[j]? = some a.rc ∧ M.rk H a < M.rk H a' := by
  obtain ⟨op, pl, -, -⟩ := M.need_ok H a ha
  rcases hp : a.par with b | ⟨o, c, j⟩ <;> rw [hp] at pl
  · exact Or.inl ⟨b, rfl, pl.of_top⟩
  obtain ⟨⟨p, po⟩, R, hR, hj⟩ := pl.parent
  have lo := M.accepted H o p po
  have nl : ¬ S.leaf o.rc.id := fun l => by
    rw [((lo.2.2.1 l).2 c R hR).2] at hj; simp at hj
  have ex := M.need_all H op.1 op.2 o p c po (node_fresh lo.1 nl) (by simp [hR])
  obtain ⟨h1, h2, h3⟩ := ex.choose_spec
  obtain ⟨e, x, hx, r⟩ := same_slot h1 po h2 (h3.symm ▸ hR)
  obtain ⟨s, s1, s2, s3⟩ := r j _ hj
  refine Or.inr ⟨_, _, j, rfl, by rw [up, hp]; exact dif_pos ex, h1, (Rec.of_q h2).1 ▸ nl, e ▸ hj, ?_⟩
  rwa [rk, rk, hx, at0 ha s1 s2]
theorem opn_spec {ω : M.X} {b} (ha : a ∈ M.Need ω.1) (h : M.opn ω a = some b) : S.Check a.rc b ∧ M.Held ω a.rc b := by
  rcases up_spec ha with ⟨b', h1, h2⟩ | ⟨z, a', j, h1, h2, h3, -, h5, -⟩ <;> simp only [opn, h1, Sum.elim_inl, Sum.elim_inr] at h
  · obtain rfl := Option.some.inj h
    exact ⟨M.top_ok _ (M.need_ok _ a ha).1.2 _ h2, Or.inl ⟨_, h2, rfl⟩⟩
  · simp only [h2, Option.map_some, Option.filter_eq_some_iff, Option.some.injEq, decide_eq_true_eq] at h
    exact ⟨h.2, Or.inr (Or.inr ⟨a', h3, j, h5, h.1.symm⟩)⟩
theorem prf_eq {ω : M.X} {b} : M.prf x ω = some (a, b) ↔ M.At x ω.1 a ∧ M.opn ω a = some b := by
  simp [prf, Option.bind_eq_some_iff, occ_eq]
theorem val_eq {ω : M.X} {u} : M.val x ω = some u ↔ ∃ a b, M.prf x ω = some (a, b) ∧ b.τ (M.rnd x.1) = u := by
  simp [val]
theorem At.pos {ω : M.X} (h : M.At x ω.1 a) : M.posAt x ω = S.rpos a.rc := by simp [posAt, occ_eq.mpr h]

theorem kids (f : S.Ty → S.Hd → S.Sl → ℝ) (f0 : ∀ id hd c, 0 ≤ f id hd c) (R : List S.Rec) :
    ∑ a ∈ M.Need H, ind (a.rc ∈ R) * f a.rc.id a.rc.hd a.c ≤ (R.map fun r => ∑ c ∈ S.live r, f r.id r.hd c).sum := by
  induction R with
  | nil => simp [ind]
  | cons r R ih =>
    refine le_trans (sum_le_sum (g := fun a => (if a.rc = r then f r.id r.hd a.c else 0) +
      ind (a.rc ∈ R) * f a.rc.id a.rc.hd a.c) fun a _ => ?_) ?_
    · have := mul_nonneg (ind_nonneg (a.rc ∈ R)) (f0 a.rc.id a.rc.hd a.c)
      split_ifs with c
      · subst c; rw [ind_pos List.mem_cons_self]; linarith
      · simp [c]
    · rw [sum_add_distrib, List.map_cons, List.sum_cons, ← sum_filter, ← sum_image (g := fun a : S.Item => a.c)
        fun a ha a' ha' e => M.need_one H a (mem_filter.mp ha).1 a' (mem_filter.mp ha').1
          (by rw [(mem_filter.mp ha).2, (mem_filter.mp ha').2]) e]
      refine add_le_add (sum_le_sum_of_subset_of_nonneg (fun c hc => ?_) fun _ _ _ => f0 _ _ _) ih
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hc
      exact (mem_filter.mp ha).2 ▸ live_mem (mem_filter.mp ha).1
/-- The items with parent u' are slots of records in its content. -/
theorem up_sum (f G : S.Ty → S.Hd → S.Sl → ℝ) (f0 : ∀ id hd c, 0 ≤ f id hd c) (g : S.Item → ℝ) (g0 : ∀ a, 0 ≤ g a)
    (hG : ∀ a ∈ M.Need H, ¬ S.leaf a.rc.id →
      (a.R.map fun r => ∑ c ∈ S.live r, f r.id r.hd c).sum ≤ G a.rc.id a.rc.hd a.c) :
    ∑ a ∈ M.Need H, f a.rc.id a.rc.hd a.c * (M.up H a).elim 0 (fun z => g z.1) ≤
    ∑ a ∈ M.Need H, ind (¬ S.leaf a.rc.id) * G a.rc.id a.rc.hd a.c * g a := by
  refine (sum_le_sum (g := fun a => ∑ a' ∈ M.Need H, ind (¬ S.leaf a'.rc.id) *
    (ind (a.rc ∈ a'.R) * f a.rc.id a.rc.hd a.c) * g a') fun a ha => ?_).trans (sum_comm.trans_le (sum_le_sum fun a' ha' => ?_))
  · have nn : ∀ a' ∈ M.Need H, 0 ≤ ind (¬ S.leaf a'.rc.id) * (ind (a.rc ∈ a'.R) * f a.rc.id a.rc.hd a.c) * g a' :=
      fun a' _ => mul_nonneg (mul_nonneg (ind_nonneg _) (mul_nonneg (ind_nonneg _) (f0 _ _ _))) (g0 _)
    rcases up_spec ha with ⟨b, h1, -⟩ | ⟨z, a', j, -, h2, h3, h4, h5, -⟩
    · simpa [up, h1] using sum_nonneg nn
    · refine le_trans (le_of_eq ?_) (single_le_sum nn h3)
      simp [h2, ind_pos h4, ind_pos (List.mem_of_getElem? h5)]
  · rw [← sum_mul, ← mul_sum]
    by_cases l : S.leaf a'.rc.id
    · simp [ind, l]
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((kids f f0 _).trans (hG a' ha' l)) (ind_nonneg _)) (g0 _)

theorem site_sum (i : ℕ) (f : M.Site → ℝ) :
    (M.site H a i).elim 0 f = ∑ x, ind (M.At x H a) * (ind (M.rnd x.1 = i) * f x) := by
  simp only [← mul_assoc, ← ind_and, ← site_eq]
  cases M.site H a i <;> simp [ind]
theorem sum_At (ha : a ∈ M.Need H) : ∑ x, ind (M.At x H a) = S.last a.rc.id + 1 := by
  have : ∑ i ∈ range (S.last a.rc.id + 1), (M.site H a i).elim 0 (fun _ => (1 : ℝ)) = S.last a.rc.id + 1 := by
    rw [sum_congr rfl (g := fun _ => 1) fun i hi => ?_]
    · simp
    · obtain ⟨x, h1, h2, -⟩ := ex_site ha (Nat.lt_succ_iff.mp (mem_range.mp hi))
      rw [site_eq.mpr ⟨h1, h2⟩]; rfl
  simp only [← this, site_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : M.At x H a
  · simp [ind, h, Nat.lt_succ_iff, h.2.2.2.1]
  · simp [ind, h]

abbrev Wt (S : Sys) := S.Ty → S.Hd → S.Sl → ℕ → ℝ
variable (M)
/-- The value of a function of (type, header, slot, round) at a site; 0 if no run occupies it. -/
noncomputable def kw (x : M.Site) (wt : Wt S) : ℝ :=
  if h : ∃ a H, M.At x H a then wt h.choose.rc.id h.choose.rc.hd x.2 (M.rnd x.1) else 0
/-- Σ_i N_i[Λ] -/
noncomputable def NN (wt : Wt S) : ℝ := ∑ x : M.Site, M.reach x.1 * M.kw x wt
variable {M}
theorem At.kw (h : M.At x H a) (wt : Wt S) : M.kw x wt = wt a.rc.id a.rc.hd a.c (M.rnd x.1) := by
  have ex : ∃ a H, M.At x H a := ⟨a, H, h⟩
  obtain ⟨_, h'⟩ := ex.choose_spec
  rw [Main.kw, dif_pos ex, (cands h' h rfl).1, (cands h' h rfl).2.1, h.2.2.1]
theorem NN_add (f g : Wt S) : M.NN (fun id hd c i => f id hd c i + g id hd c i) = M.NN f + M.NN g := by
  simp only [NN, ← sum_add_distrib, ← mul_add]
  exact sum_congr rfl fun x _ => congrArg _ (by unfold kw; split_ifs <;> simp)
theorem NN_mul (k : ℝ) (f : Wt S) : M.NN (fun id hd c i => k * f id hd c i) = k * M.NN f := by
  simp only [NN, mul_sum]
  exact sum_congr rfl fun x _ => by unfold kw; split_ifs <;> ring
theorem At.oracle (h : M.At x H a) : S.oracle.γ (M.t.qry x.1) = (1 / 2) ^ S.b a.rc.id (M.rnd x.1) ∧
    S.oracle.law (M.t.qry x.1) = (Law.uniform S.Link).prod (S.law a.rc.id (M.rnd x.1)) := by
  rw [h.2.2.2.2]; generalize M.rnd x.1 = i; cases i <;> exact ⟨rfl, rfl⟩
/-- The budget lemma. -/
theorem budget {Q : ℕ} (hQ : ∀ H, M.t.nq H ≤ Q) {Λ : Wt S} (Λ0 : ∀ id hd c i, 0 ≤ Λ id hd c i) {m : ℝ} (hm : S.Max Λ m) :
    M.NN Λ ≤ Q * m := by
  simp only [NN, Fintype.sum_prod_type, ← mul_sum]
  refine (M.t.budget' S.oracle m _ fun s => ?_).trans ((mul_comm _ _).trans_le
    (mul_le_mul_of_nonneg_right (Law.E_le _ fun H => Nat.cast_le.mpr (hQ H)) hm.1))
  by_cases ex : ∃ c a H, M.At (s, c) H a
  · obtain ⟨c0, a0, H0, h0⟩ := ex
    rw [h0.oracle.1]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (hm.2 _ _ (loc' h0.2.1).2.1 _ h0.2.2.2.1)
    rw [← univ_inter (S.slots _), ← sum_ite_mem]
    refine sum_le_sum fun c _ => ?_
    by_cases e : ∃ a H, M.At (s, c) H a
    · obtain ⟨a, H, h⟩ := e
      obtain rfl : a.c = c := h.2.2.1
      rw [h.kw, ← (cands h h0 rfl).1, ← (cands h h0 rfl).2.1, if_pos (slot_mem h.2.1)]
    · rw [kw, dif_neg e]; split_ifs; exacts [Λ0 _ _ _ _, le_rfl]
  · rw [sum_eq_zero fun c _ => dif_neg fun h => ex ⟨c, h⟩, mul_zero]; exact hm.1
end Main
end TapeTheorems.CompiledLine
