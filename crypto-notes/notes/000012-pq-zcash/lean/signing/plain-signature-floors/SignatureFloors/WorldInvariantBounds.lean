-- Part of the proof for an arbitrary distribution of worlds (definitions in WorldExperimentDefs).
import SignatureFloors.WorldInvariantSteps
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors
variable {X Y M R0 R SK PK S : Type}
variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]
variable [Tilt R0 X Y]
namespace Scheme
variable (sc : Scheme X Y M R0 R SK PK S) {pa : Par}

section stage
variable {sc} {st : State X (Om X Y M R0 R pa)} {s : Fin pa.S} {x : ℕ}

lemma Lam_sub_next (ω : (Om X Y M R0 R pa)) (U : Finset X) : st.Lam ω U ⊆ (sc.next st s x).Lam ω U :=
  subset_union_left.trans subset_union_left
lemma PC_sub_next (ω : (Om X Y M R0 R pa)) (U : Finset X) : sc.PC st s x ω ⊆ (sc.next st s x).Lam ω U :=
  subset_union_right.trans subset_union_left

lemma Inv.O_next {n} (hi : sc.Inv st n) (ω : (Om X Y M R0 R pa)) (W : Finset X) :
    st.O ω (st.pi ω W) ⊆ (sc.next st s x).O ω ((sc.next st s x).pi ω W) := fun y hy => by
  rcases mem_O.1 hy with hy | ⟨U, hU, hy⟩
  · exact mem_O.2 (Or.inl (Lam_sub_next ω _ hy))
  · obtain ⟨U', h1, h2⟩ := (hi.next_pi (s := s) (x := x) ω W).2.2 U hU
    exact mem_O.2 (Or.inr ⟨U', h1, Lam_sub_next ω _ (hi.mono ω _ _ h2 hy)⟩)

lemma Inv.pistop_next (hi : sc.Inv st s) (ω ω' : (Om X Y M R0 R pa)) (W : Finset X)
    (h : sc.PubN st s x ω' = sc.PubN st s x ω) (hA : sc.Adv (s + 1) ω' = sc.Adv (s + 1) ω)
    (h2 : ∀ y ∈ st.O ω (st.pi ω W), ω'.f y = ω.f y) :
    (sc.next st s x).pi ω' W = (sc.next st s x).pi ω W := by
  obtain ⟨a, b⟩ := hi.next_CC h hA
  have c := hi.pistop ω ω' W a h2
  have d : sc.Cl st s ω' = sc.Cl st s ω := by simp only [Cl, ClA, b]
  have e := (hi.view_eq (sc.Cl st s ω ∪ st.pi ω W) a fun y hy => by
    rcases mem_O.1 hy with hy | ⟨U, hU, hy⟩
    · exact h2 y (mem_O.2 (Or.inl hy))
    · rcases mem_union.1 hU with hU | hU
      · obtain ⟨j, -, hj⟩ := mem_biUnion.1 hU
        exact (PubN_eq h).2.2.1 y (hi.Lam_PC hj hy)
      · exact h2 y (mem_O.2 (Or.inr ⟨U, hU, hy⟩))).1
  have g : sc.linkP st s ω' W = sc.linkP st s ω W := by
    funext U U'; simp only [linkP, c, d, e]
  simp only [next, c, g]

lemma hv_card (h : sc.Hyp pa) (ω : (Om X Y M R0 R pa)) (U : Finset X) :
    ((sc.hv st s x ω U).card : ℝ) ≤ pa.v / pa.epsU U := by
  have hm : (0 : ℝ) < pa.m := by have := h.hm; have := h.hk; exact_mod_cast (by omega)
  have he : 0 < pa.epsU U := by have := h.eL; unfold Par.epsU; split_ifs <;> positivity
  have p0 : ∀ (A : Finset X) (ω : (Om X Y M R0 R pa)), 0 ≤ sc.pV A ω := fun _ _ => Law.E_nonneg _ fun _ => ind_nonneg _
  rw [le_div_iff₀ he, ← nsmul_eq_mul]
  refine (card_nsmul_le_sum _ _ _ fun y hy => (mem_filter.1 hy).2).trans ?_
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ =>
    Law.rat_nonneg _ _ _ (p0 _) (p0 _)).trans ?_
  rw [← Law.rat_sum]
  refine Law.rat_le _ _ _ (by positivity) (p0 _) fun ω' _ => ?_
  simp only [pV]
  rw [← Law.E_sum, ← Law.E_mul]
  refine Law.E_mono _ fun ρ => ?_
  simp only [insert_subset_iff, ind_and']
  rw [← sum_mul, sum_ind_mem]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast sc.Vr_card h ω' ρ) (ind_nonneg _)

lemma Inv.next (h : sc.Hyp pa) (hi : sc.Inv st s) : sc.Inv (sc.next st s x) (s + 1) where
  loc ω ω' h1 h2 h3 := by
    have h3' : ∀ a, pa.early s a → ω'.cell a = ω.cell a := fun a ha =>
      h3 a (early_mono (Nat.le_succ _) ha)
    have p := hi.PubN_of (x := x) (hi.loc ω ω' h1 h2 h3').1
      (fun a ha => by rw [h3 a ha, (sc.world_congr h1 h2).2.2.2.1]; exact ⟨rfl, rfl⟩)
      fun y _ => by rw [h2]
    refine ⟨p, funext fun U => hi.next_Lam U p fun y _ => by rw [h2],
      funext fun W => hi.pistop_next ω ω' W p ?_ fun y _ => by rw [h2]⟩
    funext s' j
    simp only [Adv, (sc.h0_congr h1 h2 fun i => h3 _ trivial).2.2.2.2.1]
    split_ifs with hs
    · rw [Om.pool_eq, h3 (.inr (s', .inl j)) hs]; rfl
    · rfl
  stop ω ω' U h1 h2 := hi.next_Lam U h1 fun y hy => h2 y (Lam_sub_next ω U hy)
  mono ω U U' hU := union_subset_union (union_subset_union_left (hi.mono ω _ _ hU))
    (biUnion_subset_biUnion_of_subset_left _ (powerset_mono.2 hU))
  sub ω U := (hi.sub ω U).trans (Lam_sub_next ω U)
  seen ω := (hi.seen ω).trans (Lam_sub_next ω _)
  pk ω ω' h1 := hi.pk ω ω' (PubN_eq h1).1
  pubV ω ω' h1 s' hs j := by
    by_cases e : s' = s
    · subst e; exact ((PubN_eq h1).2.2.2.2.1 j).2
    · exact hi.pubV ω ω' (PubN_eq h1).1 s' (by have := Fin.val_ne_of_ne e; omega) j
  pistop ω ω' W h1 h2 := hi.pistop_next ω ω' W (congrArg Prod.fst h1) (congrArg Prod.snd h1)
    fun y hy => h2 y (hi.O_next ω W hy)
  part ω W := by
    obtain ⟨a, b, -⟩ := hi.next_pi (s := s) (x := x) ω W
    by_cases hl : sc.Link st s ω W
    · obtain ⟨-, U, h1, U', h2, h3, -, e⟩ := b hl
      rw [e]; exact ((hi.part ω W).merge h1 h2 h3).1
    · rw [a hl]; exact hi.part ω W
  hist ω ω' h1 h2 h3 := hi.PubN_of (hi.hist ω ω' h1 (fun a ha => h2 a (early_mono (Nat.le_succ _) ha))
    fun y hy => h3 y (Lam_sub_next ω _ hy)) h2 fun y hy => h3 y (PC_sub_next ω _ hy)
  size1 ω U hU := by
    have a : (sc.next st s x).Lam ω U \ (sc.next st s x).Lam ω ∅ ⊆
        (st.Lam ω U \ st.Lam ω ∅) ∪ (U.powerset.erase ∅).biUnion (sc.hv st s x ω) := by
      intro y hy
      simp only [Scheme.next, mem_sdiff, mem_union, mem_biUnion, powerset_empty, mem_singleton,
        exists_eq_left, not_or, mem_erase] at hy ⊢
      obtain ⟨(h1 | h1) | ⟨U', h1, h2⟩, ⟨h3, h4⟩, h5⟩ := hy
      · exact Or.inl ⟨h1, h3⟩
      · exact absurd h1 h4
      · exact Or.inr ⟨U', ⟨fun e => h5 (e ▸ h2), h1⟩, h2⟩
    have b : (((U.powerset.erase ∅).biUnion (sc.hv st s x ω)).card : ℝ) ≤ 2 ^ pa.k * (pa.v / pa.eL) := by
      refine (card_biUnion_real _ _ (c := pa.v / pa.eL) fun U' hU' => ?_).trans
        (mul_le_mul_of_nonneg_right ?_ (by have := h.eL; positivity))
      · have := hv_card (st := st) (s := s) (x := x) h ω U'
        rwa [Par.epsU, if_neg (ne_of_mem_erase hU')] at this
      · have : (U.powerset.erase ∅).card ≤ 2 ^ pa.k := card_erase_le.trans (by
          rw [card_powerset]; exact Nat.pow_le_pow_right (by norm_num) hU)
        exact_mod_cast this
    have c : (((sc.next st s x).Lam ω U \ (sc.next st s x).Lam ω ∅).card : ℝ) ≤ _ :=
      Nat.cast_le.2 ((card_le_card a).trans (card_union_le _ _))
    have d := hi.size1 ω U hU
    push_cast at c ⊢
    have e : ((s : ℕ) + 1 : ℝ) * 2 ^ pa.k * pa.v / pa.eL
      = (s : ℕ) * 2 ^ pa.k * pa.v / pa.eL + 2 ^ pa.k * (pa.v / pa.eL) := by ring
    linarith
  size0 ω := by
    have he := h.eL
    let G : M × R → Finset X := fun ρ =>
      (small pa.k (sc.Vr ω ρ)).biUnion fun U => st.Lam ω U \ st.Lam ω ∅
    have hz : 0 ≤ pa.sz1 := by unfold Par.sz1; positivity
    have hG : ∀ ρ, ((G ρ).card : ℝ) ≤ (pa.v + 1) ^ pa.k * pa.sz1 := fun ρ => by
      refine (card_biUnion_real _ _ (c := pa.sz1) fun U hU => (hi.size1 ω U (mem_small.1 hU).2).trans ?_).trans
        (mul_le_mul_of_nonneg_right ?_ hz)
      · have : ((s : ℕ) : ℝ) ≤ pa.S := by exact_mod_cast s.2.le
        unfold Par.sz1; gcongr
      · have := (card_small (sc.Vr ω ρ) pa.k).trans
          (Nat.pow_le_pow_left (Nat.succ_le_succ (sc.Vr_card h ω ρ)) _)
        exact_mod_cast this
    have a : (sc.next st s x).Lam ω ∅ ⊆ st.Lam ω ∅ ∪
        ((univ.biUnion fun a : pa.PJ ⊕ Fin pa.N => G (ω.cell (.inr (s, a))).1) ∪ sc.hv st s x ω ∅) := by
      intro y hy
      by_cases h0 : y ∈ st.Lam ω ∅
      · exact mem_union_left _ h0
      refine mem_union_right _ ?_
      simp only [Scheme.next, mem_union, powerset_empty, singleton_biUnion, h0, false_or] at hy
      rcases hy with hy | hy
      · refine mem_union_left _ (mem_biUnion.2 ?_)
        rcases mem_PC.1 hy with ⟨j, hj⟩ | ⟨j, -, hj⟩
        · obtain ⟨U, h1, h2⟩ := mem_biUnion.1 hj
          exact ⟨.inl j, mem_univ _, mem_biUnion.2 ⟨U, h1, mem_sdiff.2 ⟨h2, h0⟩⟩⟩
        · obtain ⟨U, h1, h2⟩ := mem_biUnion.1 hj
          exact ⟨.inr j, mem_univ _, mem_biUnion.2 ⟨U, h1, mem_sdiff.2 ⟨h2, h0⟩⟩⟩
      · exact mem_union_right _ hy
    have b := card_biUnion_real univ (fun a : pa.PJ ⊕ Fin pa.N => G (ω.cell (.inr (s, a))).1)
      fun a _ => hG _
    rw [card_univ, Fintype.card_sum, card_PJ, Fintype.card_fin] at b
    have c := hv_card (st := st) (s := s) (x := x) h ω ∅
    rw [Par.epsU, if_pos rfl, div_div_eq_mul_div] at c
    have d : (((sc.next st s x).Lam ω ∅).card : ℝ) ≤ _ := Nat.cast_le.2 ((card_le_card a).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _)))
    have e := hi.size0 ω
    push_cast at b d ⊢
    linarith
end stage

lemma inv0 (h : sc.Hyp pa) : sc.Inv (sc.St pa 0) 0 := by
  have P : ∀ ω ω' : (Om X Y M R0 R pa), (sc.St pa 0).Pub ω' = (sc.St pa 0).Pub ω ↔ sc.pkO ω' = sc.pkO ω ∧
      ∀ i, sc.TT ω' (ω'.cell (.inl i)).1 = sc.TT ω (ω.cell (.inl i)).1 := fun ω ω' => by
    simp only [St]; rw [cls_eq, Prod.mk.injEq, funext_iff]
  have Q : ∀ ω ω' : (Om X Y M R0 R pa), (sc.St pa 0).Pub ω' = (sc.St pa 0).Pub ω → sc.Seen0 ω' = sc.Seen0 ω :=
    fun ω ω' e => biUnion_congr rfl fun i _ => (sc.TT_eq (((P ω ω').1 e).2 i)).1
  refine ⟨fun ω ω' h1 h2 h3 => ?_, fun ω ω' U h1 _ => ?_, fun ω U U' hU => union_subset_union_left hU,
    fun ω U => subset_union_left, fun ω => subset_union_right, fun ω ω' e => ((P ω ω').1 e).1,
    fun _ _ _ _ hs => absurd hs (Nat.not_lt_zero _), fun _ _ _ _ _ => rfl, fun ω W => ⟨?_, ?_, ?_⟩,
    fun ω ω' h1 h2 _ => (P ω ω').2 ⟨h1, fun i => (h2 (.inl i) trivial).1⟩, fun ω U hU => ?_, fun ω => ?_⟩
  · obtain ⟨a1, -, -, a4, -⟩ := sc.world_congr h1 h2
    have p := (P ω ω').2 ⟨a1, fun i => by rw [a4, h3 (.inl i) trivial]⟩
    exact ⟨p, by simp only [St, Q ω ω' p], rfl⟩
  · simp only [St, Q ω ω' h1]
  · ext y; simp [St]
  · simp [St]
  · intro U hU U' hU' hne
    simp only [St, mem_image] at hU hU'
    obtain ⟨a, -, rfl⟩ := hU
    obtain ⟨b, -, rfl⟩ := hU'
    simpa using hne
  · have : ((sc.St pa 0).Lam ω U \ (sc.St pa 0).Lam ω ∅).card ≤ pa.k :=
      (card_le_card fun y hy => by simp only [St, mem_sdiff, mem_union] at hy; tauto).trans hU
    simpa using this
  · have := card_biUnion_real univ (fun i : Fin pa.t => sc.Vr ω (ω.cell (.inl i)).1) (c := pa.v)
      fun i _ => by exact_mod_cast sc.Vr_card h ω _
    simpa [St, Seen0] using this

theorem inv (h : sc.Hyp pa) : ∀ n ≤ pa.S, sc.Inv (sc.St pa n) n
  | 0, _ => sc.inv0 h
  | n + 1, hn => by
      have := sc.St_succ (pa := pa) ⟨n, hn⟩
      simp only at this
      rw [this]
      exact Inv.next (s := ⟨n, hn⟩) h (inv h n (by omega))

lemma Lam_le {n n' : ℕ} (hn : n ≤ n') (ω : (Om X Y M R0 R pa)) (U : Finset X) :
    (sc.St pa n).Lam ω U ⊆ (sc.St pa n').Lam ω U := by
  induction n', hn using Nat.le_induction with
  | base => exact Subset.refl _
  | succ n' _ ih =>
    refine ih.trans ?_
    rw [St]; split_ifs
    · exact Lam_sub_next ω U
    · exact Subset.refl _

lemma CC_le (h : sc.Hyp pa) {n n' : ℕ} (hn : n ≤ n') (hS : n' ≤ pa.S) {ω ω' : (Om X Y M R0 R pa)}
    (e : sc.CC (sc.St pa n') n' ω' = sc.CC (sc.St pa n') n' ω) :
    sc.CC (sc.St pa n) n ω' = sc.CC (sc.St pa n) n ω := by
  induction n', hn using Nat.le_induction with
  | base => exact e
  | succ n' _ ih =>
    have := sc.St_succ (pa := pa) ⟨n', hS⟩
    simp only at this
    rw [this] at e
    exact ih (by omega) (Inv.next_CC (s := ⟨n', hS⟩) (sc.inv h n' (by omega))
      (congrArg Prod.fst e) (congrArg Prod.snd e)).1

lemma pi_le' (h : sc.Hyp pa) {n n' : ℕ} (hn : n ≤ n') (hS : n' ≤ pa.S) (ω : (Om X Y M R0 R pa)) (W : Finset X) :
    ((∀ U ∈ (sc.St pa n).pi ω W, ∃ U' ∈ (sc.St pa n').pi ω W, U ⊆ U') ∧
    (sc.St pa n).O ω ((sc.St pa n).pi ω W) ⊆ (sc.St pa n').O ω ((sc.St pa n').pi ω W) ∧
    (((sc.St pa n').pi ω W).card = ((sc.St pa n).pi ω W).card →
      (sc.St pa n').pi ω W = (sc.St pa n).pi ω W)) ∧
    ((sc.St pa n').pi ω W).card ≤ ((sc.St pa n).pi ω W).card := by
  induction n', hn using Nat.le_induction with
  | base => exact ⟨⟨fun U hU => ⟨U, hU, Subset.refl _⟩, Subset.refl _, fun _ => rfl⟩, le_rfl⟩
  | succ n' _ ih =>
    have := sc.St_succ (pa := pa) ⟨n', hS⟩
    simp only at this
    rw [this]
    obtain ⟨⟨i1, i2, i3⟩, i4⟩ := ih (by omega)
    have hi := sc.inv h n' (by omega)
    obtain ⟨a, b, c⟩ := hi.next_pi (s := ⟨n', hS⟩) (x := sc.pick (sc.St pa n') ⟨n', hS⟩) ω W
    refine ⟨⟨fun U hU => ?_, i2.trans (hi.O_next ω W), fun e => ?_⟩, ?_⟩
    · obtain ⟨U1, h1, h2⟩ := i1 U hU
      obtain ⟨U2, h3, h4⟩ := c U1 h1
      exact ⟨U2, h3, h2.trans h4⟩
    · by_cases hl : sc.Link (sc.St pa n') ⟨n', hS⟩ ω W
      · have := (b hl).1; omega
      · rw [a hl] at e ⊢; exact i3 e
    · by_cases hl : sc.Link (sc.St pa n') ⟨n', hS⟩ ω W
      · have := (b hl).1; omega
      · rw [a hl]; exact i4

lemma pi_le (h : sc.Hyp pa) {n n' : ℕ} (hn : n ≤ n') (hS : n' ≤ pa.S) (ω : (Om X Y M R0 R pa)) (W : Finset X) :
    (∀ U ∈ (sc.St pa n).pi ω W, ∃ U' ∈ (sc.St pa n').pi ω W, U ⊆ U') ∧
    (sc.St pa n).O ω ((sc.St pa n).pi ω W) ⊆ (sc.St pa n').O ω ((sc.St pa n').pi ω W) ∧
    (((sc.St pa n').pi ω W).card = ((sc.St pa n).pi ω W).card →
      (sc.St pa n').pi ω W = (sc.St pa n).pi ω W) := (sc.pi_le' h hn hS ω W).1

lemma links_le (h : sc.Hyp pa) (ω : (Om X Y M R0 R pa)) (W : Finset X) :
    ∑ s : Fin pa.S, ind (sc.Link (sc.St pa s) s ω W) ≤ W.card := by
  let c : ℕ → ℝ := fun n => ((sc.St pa n).pi ω W).card
  calc _ ≤ ∑ s : Fin pa.S, (c s - c (s + 1)) := by
        refine sum_le_sum fun s _ => ?_
        obtain ⟨a, b, -⟩ := (sc.inv h s s.2.le).next_pi (s := s) (x := sc.pick (sc.St pa s) s) ω W
        simp only [c, St_succ]
        by_cases hl : sc.Link (sc.St pa s) s ω W
        · rw [ind_pos hl, ← (b hl).1]; push_cast; linarith
        · rw [ind_neg hl, a hl, sub_self]
    _ = c 0 - c pa.S := by
        rw [Fin.sum_univ_eq_sum_range (fun n => c n - c (n + 1)), sum_range_sub']
    _ ≤ _ := by
        have h1 : c 0 ≤ W.card := Nat.cast_le.2 ((sc.inv0 h).part ω W).card_le
        have h2 : 0 ≤ c pa.S := Nat.cast_nonneg _
        linarith
end Scheme
end PlainSigFloors
