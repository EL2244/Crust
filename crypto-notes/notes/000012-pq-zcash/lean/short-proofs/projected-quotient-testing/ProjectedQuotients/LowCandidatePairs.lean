import ProjectedQuotients.StaggeredTestDefinitions
import ProjectedQuotients.ClosedFormBound
import Support.Planes
/-! `staggered_test`: the pairs of low candidates (the sum `Ξ`). -/
open Polynomial Finset Module
open scoped Classical
namespace ProjQuotientTest
open PolyMultLevels (Pr Ex Pr_mono)
open PinProtocolCounts (Ag)
variable {B W ι : Type} [Field B] [Fintype B] [Fintype W] [Fintype ι]
  {d n As r : ℕ} {x : ι → B} {U : ι → W → B}

lemma packS {α : Type} (hn : Fintype.card ι ≤ n) (P : Finset α) (G : α → Finset ι → Prop) {o j : ℕ} (hj : j ≤ o)
    {m : ℝ} (m0 : 0 ≤ m) (h1 : ∀ a ∈ P, ∃ S : Finset ι, #S = o ∧ ∀ T ⊆ S, G a T)
    (h2 : ∀ T, #T = j → ∀ P' ⊆ P, (∀ a ∈ P', G a T) → (#P' : ℝ) ≤ m) : (#P : ℝ) ≤ n.choose j / o.choose j * m := by
  have c : (0 : ℝ) < o.choose j := by exact_mod_cast Nat.choose_pos hj
  rw [div_mul_eq_mul_div, le_div_iff₀ c]
  calc (#P : ℝ) * o.choose j = ∑ _a ∈ P, (o.choose j : ℝ) := by simp
    _ ≤ ∑ a ∈ P, ∑ T ∈ powersetCard j (univ : Finset ι), if G a T then (1 : ℝ) else 0 := by
        refine sum_le_sum fun a ha => ?_
        obtain ⟨S, rfl, h⟩ := h1 a ha
        rw [sum_boole, ← card_powersetCard, Nat.cast_le]
        exact card_le_card fun T hT => mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, (mem_powersetCard.1 hT).2⟩,
          h T (mem_powersetCard.1 hT).1⟩
    _ ≤ ∑ _T ∈ powersetCard j (univ : Finset ι), m := by
        rw [sum_comm]
        exact sum_le_sum fun T hT => by rw [sum_boole]; exact h2 T (mem_powersetCard.1 hT).2 _ (filter_subset _ _) fun a h => (mem_filter.1 h).2
    _ ≤ _ := by
        rw [sum_const, card_powersetCard, card_univ, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_choose _ hn) m0

lemma exTr (E : Finset ι) {o : ℕ} (h : o ≤ #(E.image x)) : ∃ S ⊆ E, Tr x S ∧ #S = o := by
  obtain ⟨T, h1, h2⟩ := exists_subset_card_eq h
  obtain ⟨S, h3, h4, h5⟩ := exists_subset_injOn_image_eq_of_surjOn (f := x) (↑E) T
    (fun a ha => by simpa using h1 ha)
  exact ⟨S, by exact_mod_cast h3, h4, by rw [← card_image_of_injOn h4, h5, h2]⟩

lemma count1 (hn : Fintype.card ι ≤ n) (P : Finset (Vec B W)) {Y : Finset ι} (hY : Tr x Y) {u j : ℕ}
    (hj : j + u + #Y ≤ As) (h1 : ∀ φ ∈ P, Y ⊆ Ag x U φ ∧ miss x U As φ ≤ u)
    (h2 : ∀ φ ∈ P, ∀ φ' ∈ P, ∀ S, Tr x S → #S = j + #Y → S ⊆ Ag x U φ → S ⊆ Ag x U φ' → φ = φ') :
    (#P : ℝ) ≤ n.choose j / (As - u - #Y).choose j := by
  refine (packS hn P (fun φ T => Tr x (T ∪ Y) ∧ #(T ∪ Y) = #T + #Y ∧ T ∪ Y ⊆ Ag x U φ) (by omega) zero_le_one
    (fun φ hφ => ?_) fun T hT P' p1 p2 => ?_).trans_eq (mul_one _)
  · obtain ⟨a, b⟩ := h1 φ hφ
    rw [miss_eq, PinProtocolCounts.uu] at b
    have k : #((Ag x U φ).image x) ≤ #(({p ∈ Ag x U φ | x p ∉ Y.image x}).image x) + #Y :=
      (card_le_card (fun c hc => by
        obtain ⟨p, hp, rfl⟩ := mem_image.1 hc
        by_cases h : x p ∈ Y.image x
        · exact mem_union_right _ h
        · exact mem_union_left _ (mem_image_of_mem _ (mem_filter.2 ⟨hp, h⟩)))).trans
        ((card_union_le _ (Y.image x)).trans (Nat.add_le_add_left card_image_le _))
    obtain ⟨S, s1, s2, s3⟩ := exTr (x := x) {p ∈ Ag x U φ | x p ∉ Y.image x} (o := As - u - #Y) (by omega)
    refine ⟨S, s3, fun T hT => ?_⟩
    have nx : ∀ p ∈ T, ∀ q ∈ Y, x p ≠ x q := fun p hp q hq e =>
      (mem_filter.1 (s1 (hT hp))).2 (e ▸ mem_image_of_mem _ hq)
    have dj : Disjoint T Y := disjoint_left.2 fun p hp hq => nx p hp p hq rfl
    refine ⟨?_, card_union_of_disjoint dj, union_subset (fun p hp => (mem_filter.1 (s1 (hT hp))).1) a⟩
    rw [Tr, coe_union, Set.injOn_union (disjoint_coe.2 dj)]
    exact ⟨Set.InjOn.mono (coe_subset.2 hT) s2, hY, nx⟩
  · exact_mod_cast card_le_one.2 fun φ a φ' a' => by
      obtain ⟨a2, a3, a4⟩ := p2 _ a
      exact h2 φ (p1 a) φ' (p1 a') _ a2 (hT ▸ a3) a4 (p2 _ a').2.2

lemma vv_nn {Q : ℕ} {ε' : ℝ} (h : 0 < ε') (t : ℕ × ℕ) : 0 ≤ vv Q n ε' t :=
  le_min zero_le_one (by unfold ws; positivity)
lemma FF_nn {Q : ℕ} {ε' : ℝ} (h : 0 < ε') (ts : Finset (ℕ × ℕ)) (y : ℕ) : 0 ≤ FF Q n d As ε' ts y :=
  sum_nonneg fun t _ => mul_nonneg (vv_nn h t) (by positivity)
lemma cand_red {φ : Vec B W} (h : φ ∈ cands d x U As r) : PinProtocolCounts.Red φ := isFrac_iff.1 (mem_cands.1 h).1

lemma Fsum (hn : Fintype.card ι ≤ n) {Q : ℕ} {ε' : ℝ} (h1 : 0 < ε') {ts : Finset (ℕ × ℕ)}
    (ht : ∀ t ∈ ts, d + 1 + 2 * t.1 + t.2 ≤ As) {Y : Finset ι} (hY : Tr x Y) (hy : #Y ≤ d + 1) :
    ∑ φ ∈ cands d x U As r, (if (nrm d φ, miss x U As φ) ∈ ts ∧ Y ⊆ Ag x U φ then
      vv Q n ε' (nrm d φ, miss x U As φ) else 0) ≤ FF Q n d As ε' ts #Y := by
  rw [← sum_filter, ← sum_fiberwise_of_maps_to (g := fun φ => (nrm d φ, miss x U As φ)) (t := ts)
    fun φ h => (mem_filter.1 h).2.1]
  refine sum_le_sum fun t hts => ?_
  rw [sum_congr rfl (g := fun _ => vv Q n ε' t) fun φ h => by rw [(mem_filter.1 h).2], sum_const, nsmul_eq_mul,
    mul_comm]
  have := ht t hts
  refine mul_le_mul_of_nonneg_left (count1 (U := U) hn _ hY (by omega) (fun φ h => ?_) fun φ h φ' h' S s1 s2 s3 s4 => ?_)
    (vv_nn h1 t)
  · simp only [mem_filter] at h
    exact ⟨h.1.2.2, (congrArg Prod.snd h.2).le⟩
  · simp only [mem_filter] at h h'
    exact PinProtocolCounts.red_det (κ := d) (N := t.1) s1 (by omega) (congrArg Prod.fst h.2).le (congrArg Prod.fst h'.2).le s3 s4
      (cand_red h.1.1) (cand_red h'.1.1)

/-- the plane of two vectors -/
noncomputable def pl (φ φ' : Vec B W) : Submodule B[X] (Vec B W) := SampledLists.satX (Submodule.span B[X] {φ, φ'})

lemma pl_eq {lam : ℕ} {P : Submodule B[X] (Vec B W)} (H : SampledLists.IsPl d lam P) {φ φ' : Vec B W} (h : φ ∈ P)
    (h' : φ' ∈ P) (a : PinProtocolCounts.Red φ) (a' : PinProtocolCounts.Red φ') (ne : φ ≠ φ') : pl φ φ' = P := by
  obtain ⟨ν, e, s, -⟩ := H.basis h a
  refine le_antisymm ((SampledLists.satX_le ((SampledLists.pair_le h h').trans SampledLists.le_satX)).trans s) ?_
  rw [e] at h' ⊢
  exact SampledLists.sat_swap (LinearIndependent.pair_iff.1 (indep_of_cross fun c => ne (PinProtocolCounts.red_eq a a' c)))
    (SampledLists.le_satX SampledLists.sp1) (SampledLists.le_satX h')

lemma onP {P : Submodule B[X] (Vec B W)} {φ : Vec B W} (h : φ ∈ P) (a : PinProtocolCounts.Red φ) {s : ι} (hs : s ∈ Ag x U φ) :
    SampledLists.OnP x U P s := by
  have := a.ne hs
  refine ⟨C (φ.1.eval (x s))⁻¹ • φ, P.smul_mem _ h, by simp [this], fun i => ?_⟩
  simp [← PinProtocolCounts.mem_Ag.1 hs i, this]

variable (d x U As) in
/-- the ordered pair lies in the class -/
def Mt (low : Finset (ℕ × ℕ)) (κ : Cls) (φ φ' : Vec B W) : Prop :=
  φ ≠ φ' ∧ (nrm d φ, miss x U As φ) ∈ low ∧ κ.Has (nrm d φ, miss x U As φ) (nrm d φ', miss x U As φ') κ.lam
    #((Ag x U φ ∩ Ag x U φ').image x) ∧ SampledLists.IsPl d κ.lam (pl φ φ')

variable {low : Finset (ℕ × ℕ)} {cls : Finset Cls} (hs : Sorted d As r low cls) (hn : Fintype.card ι ≤ n)
  {κ : Cls} (hκ : κ ∈ cls) {φ : Vec B W}
include hs hκ

lemma Mt.off {φ' : Vec B W} (h : Mt d As x U low κ φ φ') :
    ∃ S : Finset ι, #S = As - κ.ub - κ.y₁ ∧ ∀ T ⊆ S, Tr x T ∧ ∀ s ∈ T, s ∉ Ag x U φ ∧ s ∈ Ag x U φ' := by
  obtain ⟨-, -, ⟨-, a, -, -, b⟩, -⟩ := h
  have c : miss x U As φ' ≤ κ.ub := (hs.ts' κ hκ _ a).2.2
  rw [miss_eq, PinProtocolCounts.uu] at c
  have k : #((Ag x U φ').image x) ≤ #((Ag x U φ' \ Ag x U φ).image x) + #((Ag x U φ ∩ Ag x U φ').image x) := by
    refine le_trans (le_of_eq ?_) (card_union_le _ _)
    rw [← image_union, inter_comm, sdiff_union_inter]
  obtain ⟨S, s1, s2, s3⟩ := exTr (x := x) (Ag x U φ' \ Ag x U φ) (o := As - κ.ub - κ.y₁) (by omega)
  exact ⟨S, s3, fun T hT => ⟨Set.InjOn.mono (coe_subset.2 hT) s2, fun s h => (mem_sdiff.1 (s1 (hT h))).symm⟩⟩

include hn
lemma cnt_planes (hφ : φ ∈ cands d x U As r) (hm : κ.mode ≤ 1) :
    (#(({φ' ∈ cands d x U As r | Mt d As x U low κ φ φ'}).image (pl φ)) : ℝ) ≤
      n.choose κ.j / (As - κ.ub - κ.y₁).choose κ.j := by
  have := hs.j κ hκ hm
  refine (packS hn _ (fun P T => Tr x T ∧ ∀ s ∈ T, s ∉ Ag x U φ ∧ SampledLists.OnP x U P s) (by omega) zero_le_one
    (fun P hP => ?_) fun T hT P' p1 p2 => ?_).trans_eq (mul_one _)
  · obtain ⟨φ', h, rfl⟩ := mem_image.1 hP
    obtain ⟨S, s1, s2⟩ := (mem_filter.1 h).2.off hs hκ
    exact ⟨S, s1, fun T hT => ⟨(s2 T hT).1, fun s e => ⟨((s2 T hT).2 s e).1,
      onP (SampledLists.le_satX SampledLists.sp2) (cand_red (mem_filter.1 h).1) ((s2 T hT).2 s e).2⟩⟩⟩
  · exact_mod_cast card_le_one.2 fun P a P'' a' => by
      obtain ⟨a2, a3⟩ := p2 _ a
      obtain ⟨-, b3⟩ := p2 _ a'
      obtain ⟨φ', h, rfl⟩ := mem_image.1 (p1 a)
      obtain ⟨φ'', h', rfl⟩ := mem_image.1 (p1 a')
      have i : κ.i ≤ PinProtocolCounts.nrm d φ := (hs.ts κ hκ _ (mem_filter.1 h).2.2.2.1.1).2
      exact SampledLists.plane_eq_of_points (mem_filter.1 h).2.2.2.2 (mem_filter.1 h').2.2.2.2 (SampledLists.le_satX SampledLists.sp1) (SampledLists.le_satX SampledLists.sp1)
        (cand_red hφ) a2 (fun s e => ⟨(a3 s e).1, (a3 s e).2, (b3 s e).2⟩) (by rw [hT, Cls.j]; omega)

lemma cnt_partners (hφ : φ ∈ cands d x U As r) (hm : κ.mode = 1) :
    (#{φ' ∈ cands d x U As r | Mt d As x U low κ φ φ'} : ℝ) ≤ n.choose κ.j / (As - κ.ub - κ.y₁).choose κ.j *
      (n.choose (κ.j' d) / (As - κ.ub - κ.j).choose (κ.j' d)) := by
  have := hs.j κ hκ hm.le
  have := hs.j' κ hκ hm
  refine packS hn _ (fun φ' T => Tr x T ∧ ∀ s ∈ T, s ∉ Ag x U φ ∧ s ∈ Ag x U φ') (by omega) (by positivity)
    (fun φ' h => (mem_filter.1 h).2.off hs hκ) fun T hT P' p1 p2 => ?_
  by_cases t : Tr x T
  · rw [← hT]
    refine count1 (U := U) hn _ t (by omega) (fun a h => ?_) fun a h b h' S s1 s2 s3 s4 => ?_
    · replace h := And.intro (mem_filter.1 (p1 h)) (p2 _ h)
      exact ⟨fun s e => (h.2.2 s e).2, (hs.ts' κ hκ _ h.1.2.2.2.1.2.1).2.2⟩
    · replace h := And.intro (mem_filter.1 (p1 h)) (p2 _ h)
      replace h' := And.intro (mem_filter.1 (p1 h')) (p2 _ h')
      have i : κ.i ≤ PinProtocolCounts.nrm d φ := (hs.ts κ hκ _ h.1.2.2.2.1.1).2
      have ia : PinProtocolCounts.nrm d a ≤ κ.i' := (hs.ts' κ hκ _ h.1.2.2.2.1.2.1).2.1
      have ib : PinProtocolCounts.nrm d b ≤ κ.i' := (hs.ts' κ hκ _ h'.1.2.2.2.1.2.1).2.1
      have e := SampledLists.plane_eq_of_points h.1.2.2.2.2 h'.1.2.2.2.2 (SampledLists.le_satX SampledLists.sp1) (SampledLists.le_satX SampledLists.sp1) (cand_red hφ) t
        (fun s e => ⟨(h.2.2 s e).1, onP (SampledLists.le_satX SampledLists.sp2) (cand_red h.1.1) (h.2.2 s e).2,
          onP (SampledLists.le_satX SampledLists.sp2) (cand_red h'.1.1) (h'.2.2 s e).2⟩) (by rw [hT, Cls.j]; omega)
      by_contra ne
      have := SampledLists.common_points_le h.1.2.2.2.2 (SampledLists.le_satX SampledLists.sp2) (e ▸ SampledLists.le_satX SampledLists.sp2) (cand_red h.1.1) (cand_red h'.1.1)
        (fun c => ne (PinProtocolCounts.red_eq (cand_red h.1.1) (cand_red h'.1.1) c)) s1 s3 s4
      rw [s2, hT, Cls.j'] at this
      omega
  · rw [eq_empty_of_forall_notMem fun a h => t (p2 a h).1]; simp only [card_empty, Nat.cast_zero]; positivity

variable {Q : ℕ} {ε' : ℝ} (h1 : 0 < ε')
include h1
lemma first_sum {f : Vec B W → ℝ} {c : ℝ} (c0 : 0 ≤ c) (h : ∀ φ ∈ cands d x U As r, f φ ≤ c)
    (h0 : ∀ φ, (¬ ∃ φ', Mt d As x U low κ φ φ') → f φ = 0) :
    ∑ φ ∈ cands d x U As r, vv Q n ε' (nrm d φ, miss x U As φ) * f φ ≤ FF Q n d As ε' κ.ts 0 * c := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Fsum (r := r) (x := x) (U := U) hn h1 (Y := ∅)
    (fun t ht => (hs.low_sub t (hs.ts κ hκ t ht).1).2) (by simp [Tr]) (by simp)) c0)
  rw [sum_mul]
  refine sum_le_sum fun φ hφ => ?_
  split_ifs with k
  · exact mul_le_mul_of_nonneg_left (h φ hφ) (vv_nn h1 _)
  · rw [h0 φ fun ⟨φ', m⟩ => k ⟨m.2.2.1.1, empty_subset _⟩]; simp

lemma sum_m2 (hm : κ.mode = 1) : ∑ φ ∈ cands d x U As r, ∑ φ' ∈ cands d x U As r, (if Mt d As x U low κ φ φ' then
    2 * (vv Q n ε' (nrm d φ, miss x U As φ) * vv Q n ε' (nrm d φ', miss x U As φ')) else 0) ≤
    m2 Q n d As ε' κ := by
  have m0 : 0 ≤ mx κ.ts' (vv Q n ε') := (le_fold_max _).2 (Or.inl le_rfl)
  refine le_trans (le_of_eq ?_) ((first_sum hs hn hκ h1 (Q := Q) (x := x) (U := U) (f := fun φ => ∑ φ' ∈ cands d x U As r with
    Mt d As x U low κ φ φ', 2 * vv Q n ε' (nrm d φ', miss x U As φ')) (c := n.choose κ.j / (As - κ.ub - κ.y₁).choose κ.j *
      (n.choose (κ.j' d) / (As - κ.ub - κ.j).choose (κ.j' d)) * (2 * mx κ.ts' (vv Q n ε')))
    (by positivity) (fun φ hφ => ?_) fun φ h => ?_).trans_eq (by rw [m2, m1]; ring))
  · refine sum_congr rfl fun φ _ => ?_
    rw [← sum_filter, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  · refine (sum_le_card_nsmul _ _ (2 * mx κ.ts' (vv Q n ε')) fun φ' h => ?_).trans ?_
    · obtain ⟨-, -, ⟨-, b, -⟩, -⟩ := (mem_filter.1 h).2
      exact mul_le_mul_of_nonneg_left ((le_fold_max _).2 (Or.inr ⟨_, b, le_rfl⟩)) zero_le_two
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (cnt_partners hs hn hκ hφ hm) (by positivity)
  · exact sum_eq_zero fun φ' e => (h ⟨φ', (mem_filter.1 e).2⟩).elim

lemma sum_m3 {y : ℕ} (hy : y ≤ κ.y₀) : ∑ φ ∈ cands d x U As r, ∑ φ' ∈ cands d x U As r,
    (if Mt d As x U low κ φ φ' then
      2 * (vv Q n ε' (nrm d φ, miss x U As φ) * vv Q n ε' (nrm d φ', miss x U As φ')) else 0) ≤
    m3 Q n d As ε' κ y := by
  have y0 := hs.y₀ κ hκ
  let g : Finset (ℕ × ℕ) → Finset ι → Vec B W → ℝ := fun ts Y φ =>
    if (nrm d φ, miss x U As φ) ∈ ts ∧ Y ⊆ Ag x U φ then vv Q n ε' (nrm d φ, miss x U As φ) else 0
  have g0 : ∀ ts Y φ, 0 ≤ g ts Y φ := fun ts Y φ => by
    simp only [g]; split_ifs; exacts [vv_nn h1 _, le_rfl]
  calc _ ≤ ∑ φ ∈ cands d x U As r, ∑ φ' ∈ cands d x U As r, ∑ Y ∈ powersetCard y (univ : Finset ι) with Tr x Y,
        2 * (g κ.ts Y φ * g κ.ts' Y φ') := by
        refine sum_le_sum fun φ _ => sum_le_sum fun φ' _ => ?_
        have nn : ∀ Y, 0 ≤ 2 * (g κ.ts Y φ * g κ.ts' Y φ') := fun Y =>
          mul_nonneg zero_le_two (mul_nonneg (g0 _ _ _) (g0 _ _ _))
        split_ifs with k
        · obtain ⟨-, a, ⟨b1, b2, -, b4, -⟩, -⟩ := k
          obtain ⟨Y, s1, s2, s3⟩ := exTr (x := x) _ (hy.trans b4)
          refine le_trans (le_of_eq ?_) (single_le_sum (fun Y _ => nn Y)
            (mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ Y, s3⟩, s2⟩))
          simp only [g]
          rw [if_pos ⟨b1, s1.trans inter_subset_left⟩,
            if_pos ⟨b2, s1.trans inter_subset_right⟩]
        · exact sum_nonneg fun Y _ => nn Y
    _ = ∑ Y ∈ powersetCard y (univ : Finset ι) with Tr x Y, 2 * ((∑ φ ∈ cands d x U As r,
        g κ.ts Y φ) * ∑ φ' ∈ cands d x U As r, g κ.ts' Y φ') := by
        simp only [sum_mul_sum]
        simp only [mul_sum]
        exact (sum_congr rfl fun _ _ => sum_comm).trans sum_comm
    _ ≤ _ := by
        refine (sum_le_card_nsmul _ _ (2 * (FF Q n d As ε' κ.ts y *
          FF Q n d As ε' κ.ts' y)) fun Y h => ?_).trans ?_
        · obtain ⟨a, b⟩ := mem_filter.1 h
          obtain rfl := (mem_powersetCard.1 a).2
          refine mul_le_mul_of_nonneg_left (mul_le_mul
            (Fsum hn h1 (fun t ht => (hs.low_sub t (hs.ts κ hκ t ht).1).2) b (by omega))
            (Fsum hn h1 (fun t ht => ?_) b (by omega)) (sum_nonneg fun _ _ => g0 _ _ _) (FF_nn h1 _ _)) zero_le_two
          exact (hs.low_sub _ (hs.ts' κ hκ _ ht).1).2
        · have c : (#{Y ∈ powersetCard y (univ : Finset ι) | Tr x Y} : ℝ) ≤ n.choose y := by
            exact_mod_cast (card_filter_le _ _).trans (by
              rw [card_powersetCard, card_univ]; exact Nat.choose_le_choose _ hn)
          have := FF_nn (Q := Q) (n := n) (d := d) (As := As) h1
          rw [nsmul_eq_mul, m3]
          refine (mul_le_mul_of_nonneg_right c (mul_nonneg zero_le_two (mul_nonneg (this _ _) (this _ _)))).trans_eq ?_
          ring

omit hκ in
theorem ups_of {Ω : Type} [Fintype Ω] (Kp : Submodule B[X] (Vec B W) → Ω → Prop) {e : ℕ}
    (hp : ∀ lam P, SampledLists.IsPl d lam P → Pr (Kp P) ≤ 1 / (Q : ℝ) ^ (e + min lam e)) :
    Pr (fun z => ¬ ∀ L ⊆ cands d x U As r, (∀ φ ∈ L, (nrm d φ, miss x U As φ) ∈ low) →
      (∀ φ ∈ L, ∀ φ' ∈ L, φ ≠ φ' → ∃ lam Pl, SampledLists.IsPl d lam Pl ∧ φ ∈ Pl ∧ φ' ∈ Pl ∧ nrm d φ ≤ lam ∧
        nrm d φ' ≤ lam ∧ Kp Pl z) →
      ∃ φs : Option (Vec B W), (∀ φ ∈ φs, φ ∈ L) ∧
        ∑ φ ∈ L with φ ∉ φs, ws Q n 1 (nrm d φ, miss x U As φ) ≤ 2 * ε') ≤ PP Q n d As e ε' cls := by
  set Cd := cands d x U As r
  let v : Vec B W → ℝ := fun φ => vv Q n ε' (nrm d φ, miss x U As φ)
  have v0 : ∀ φ, 0 ≤ v φ := fun φ => vv_nn h1 _
  let Ev : Cls → Vec B W → Vec B W → Ω → Prop := fun κ φ φ' z => Mt d As x U low κ φ φ' ∧ Kp (pl φ φ') z
  let I : Prop → ℝ := fun p => if p then 1 else 0
  have I0 : ∀ p, 0 ≤ I p := fun p => by simp only [I]; split_ifs <;> norm_num
  have I1 : ∀ {p : Prop}, p → I p = 1 := fun h => if_pos h
  have EI : ∀ E : Ω → Prop, Ex (fun z => I (E z)) = Pr E := fun E => (PolyMultLevels.Pr_eq_sum E).symm
  let A : Cls → Ω → ℝ := fun κ z => ∑ φ ∈ Cd, v φ * I (κ.mode = 0 ∧ ∃ φ' ∈ Cd, Ev κ φ φ' z)
  let C : Cls → Ω → ℝ := fun κ z => ∑ φ ∈ Cd, ∑ φ' ∈ Cd, 2 * (v φ * v φ') * I (κ.mode ≠ 0 ∧ Ev κ φ φ' z)
  have A0 : ∀ κ z, 0 ≤ A κ z := fun κ z => sum_nonneg fun _ _ => mul_nonneg (v0 _) (I0 _)
  have C0 : ∀ κ z, 0 ≤ C κ z := fun κ z => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg zero_le_two (mul_nonneg (v0 _) (v0 _))) (I0 _)
  refine (Pr_mono (F := fun z => 1 ≤ ∑ κ ∈ cls, A κ z + ∑ κ ∈ cls, C κ z) fun z => not_imp_comm.1
    fun hz L hL lo pr => ?_).trans ((markov (fun z => add_nonneg (sum_nonneg fun κ _ => A0 κ z)
      (sum_nonneg fun κ _ => C0 κ z)) one_pos).trans ?_)
  · have a0 : 0 ≤ ∑ κ ∈ cls, A κ z := sum_nonneg fun κ _ => A0 κ z
    have c0 : 0 ≤ ∑ κ ∈ cls, C κ z := sum_nonneg fun κ _ => C0 κ z
    rw [not_le] at hz
    let Fl : Vec B W → Prop := fun φ => ∃ κ ∈ cls, κ.mode = 0 ∧ ∃ φ' ∈ Cd, Ev κ φ φ' z
    have small : ∀ s : Finset (Vec B W), ∑ φ ∈ s, v φ < 1 → ∑ φ ∈ s, ws Q n 1 (nrm d φ, miss x U As φ) ≤ ε' := by
      intro s h
      rw [sum_congr rfl (f := v) (g := fun φ => ws Q n 1 (nrm d φ, miss x U As φ) / ε') fun φ hφ =>
        (min_choice _ _).resolve_left ((single_le_sum (fun φ _ => v0 φ) hφ).trans_lt h).ne, ← sum_div,
        div_lt_one h1] at h
      exact h.le
    have f1 : ∑ φ ∈ L with Fl φ, v φ ≤ ∑ κ ∈ cls, A κ z := by
      rw [sum_comm]
      refine le_trans (sum_le_sum fun φ h => ?_) (sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans hL)
        fun φ _ _ => sum_nonneg fun _ _ => mul_nonneg (v0 _) (I0 _))
      obtain ⟨κ, k1, k2⟩ := (mem_filter.1 h).2
      exact le_trans (by rw [I1 k2, mul_one]) (single_le_sum (fun _ _ => mul_nonneg (v0 φ) (I0 _)) k1)
    let g : Vec B W → Vec B W → ℝ := fun a b => ∑ κ ∈ cls, v a * v b * I (κ.mode ≠ 0 ∧ Ev κ a b z)
    have g0 : ∀ a b, 0 ≤ g a b := fun a b => sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (v0 _) (v0 _)) (I0 _)
    have g1 : ∀ a ∈ L, ¬ Fl a → ∀ b ∈ L, ∀ κ ∈ cls, Ev κ a b z → v a * v b ≤ g a b := fun a _ na b hb κ k1 k2 =>
      le_trans (by rw [I1 ⟨fun h => na ⟨κ, k1, h, b, hL hb, k2⟩, k2⟩, mul_one])
        (single_le_sum (fun _ _ => mul_nonneg (mul_nonneg (v0 a) (v0 b)) (I0 _)) k1)
    have f2 : ∑ a ∈ L with ¬ Fl a, ∑ b ∈ ({a ∈ L | ¬ Fl a}).erase a, v a * v b ≤ ∑ κ ∈ cls, C κ z :=
      calc _ ≤ ∑ a ∈ Cd, ∑ b ∈ Cd, (g a b + g b a) := by
            refine le_trans (sum_le_sum fun a ha => le_trans (sum_le_sum fun b hb => ?_)
              (sum_le_sum_of_subset_of_nonneg ((erase_subset _ _).trans ((filter_subset _ _).trans hL))
                fun b _ _ => add_nonneg (g0 _ _) (g0 _ _)))
              (sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans hL)
                fun a _ _ => sum_nonneg fun b _ => add_nonneg (g0 _ _) (g0 _ _))
            obtain ⟨a1, a2⟩ := mem_filter.1 ha
            obtain ⟨ne, hb⟩ := mem_erase.1 hb
            obtain ⟨b1, b2⟩ := mem_filter.1 hb
            obtain ⟨lam, P, p1, p2, p3, p4, p5, p6⟩ := pr a a1 b b1 ne.symm
            have ra := cand_red (hL a1)
            have rb := cand_red (hL b1)
            obtain ⟨S, s1, s2, s3⟩ := exTr (x := x) (Ag x U a ∩ Ag x U b) le_rfl
            have := SampledLists.common_points_le p1 p2 p3 ra rb (fun c => ne.symm (PinProtocolCounts.red_eq ra rb c)) s2 (s1.trans inter_subset_left)
              (s1.trans inter_subset_right)
            obtain ⟨κ, k1, k2 | k2⟩ := hs.cover _ (lo a a1) _ (lo b b1) lam _ p4 p5 (s3 ▸ this)
            · obtain rfl := k2.2.2.1
              have e := pl_eq p1 p2 p3 ra rb ne.symm
              exact le_add_of_le_of_nonneg (g1 a a1 a2 b b1 κ k1 ⟨⟨ne.symm, lo a a1, k2, e ▸ p1⟩, e ▸ p6⟩) (g0 _ _)
            · obtain rfl := k2.2.2.1
              have e := pl_eq p1 p3 p2 rb ra ne
              rw [inter_comm] at k2
              rw [mul_comm]
              exact le_add_of_nonneg_of_le (g0 _ _) (g1 b b1 b2 a a1 κ k1 ⟨⟨ne, lo b b1, k2, e ▸ p1⟩, e ▸ p6⟩)
        _ = _ := by
            simp only [sum_add_distrib]
            rw [sum_comm (f := fun a b => g b a), ← two_mul]
            simp only [g, C, mul_sum, mul_assoc]
            exact ((sum_congr rfl fun _ _ => sum_comm).trans sum_comm)
    obtain ⟨o, o1, o2⟩ := heaviest {a ∈ L | ¬ Fl a} v v0 one_pos (by linarith)
    refine ⟨o, fun a h => (mem_filter.1 (o1 a h)).1, ?_⟩
    rw [← sum_filter_add_sum_filter_not _ Fl, two_mul]
    refine add_le_add (small _ (lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg
      (filter_subset_filter _ (filter_subset _ _)) fun φ _ _ => v0 φ) (by linarith))) (small _ ?_)
    rwa [filter_comm]
  · rw [div_one, PP]
    simp only [← sum_add_distrib]
    rw [Ex_sum]
    refine sum_le_sum fun κ hκ => ?_
    have p0 : (0 : ℝ) ≤ 1 / (Q : ℝ) ^ (e + min κ.lam e) := by positivity
    by_cases hm : κ.mode = 0
    · have : ∀ z, C κ z = 0 := fun z => by simp [C, I, hm]
      simp only [this, add_zero, A, Ex_sum, Ex_mul, EI, hm, true_and]
      refine (first_sum hs hn hκ h1 (c := n.choose κ.j / (As - κ.ub - κ.y₁).choose κ.j *
        (1 / (Q : ℝ) ^ (e + min κ.lam e))) (by positivity) (fun φ hφ => ?_) fun φ h => ?_).trans_eq ?_
      · refine union_le' _ Kp p0 (cnt_planes hs hn hκ hφ (by simp [hm])) (fun P hP => ?_)
          fun z ⟨φ', a, b, c⟩ => ⟨_, mem_image_of_mem _ (mem_filter.2 ⟨a, b⟩), c⟩
        obtain ⟨φ', h, rfl⟩ := mem_image.1 hP
        exact hp _ _ (mem_filter.1 h).2.2.2.2
      · exact PolyMultLevels.Pr_false fun z ⟨φ', _, b, _⟩ => h ⟨φ', b⟩
      · simp only [Matrix.cons_val_zero, m1]; ring
    · have : ∀ z, A κ z = 0 := fun z => by simp [A, I, hm]
      simp only [this, zero_add, C, Ex_sum, Ex_mul, EI]
      calc _ ≤ 1 / (Q : ℝ) ^ (e + min κ.lam e) * ∑ φ ∈ Cd, ∑ φ' ∈ Cd,
            (if Mt d As x U low κ φ φ' then 2 * (v φ * v φ') else 0) := by
            simp only [mul_sum]
            refine sum_le_sum fun φ _ => sum_le_sum fun φ' _ => ?_
            split_ifs with k
            · rw [mul_comm]
              exact mul_le_mul_of_nonneg_right ((Pr_mono fun z h => h.2.2).trans (hp _ _ k.2.2.2))
                (mul_nonneg zero_le_two (mul_nonneg (v0 _) (v0 _)))
            · rw [PolyMultLevels.Pr_false fun z h => k h.2.1]; simp
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_left ?_ p0
            have : κ.mode = 1 ∨ κ.mode = 2 ∨ κ.mode = 3 := by omega
            rcases this with k | k | k <;> rw [k]
            exacts [sum_m2 hs hn hκ h1 k, sum_m3 hs hn hκ h1 (Nat.zero_le _), sum_m3 hs hn hκ h1 le_rfl]
end ProjQuotientTest
