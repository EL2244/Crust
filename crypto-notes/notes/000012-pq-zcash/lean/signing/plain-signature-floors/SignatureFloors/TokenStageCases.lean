-- Part of the proof of the length bounds (definitions in ExperimentDefinitions).
import SignatureFloors.FamilyCounts
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors
variable {X Y M R0 R SK PK S : Type}
variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]

lemma mem_small {α : Type} {k : ℕ} {V U : Finset α} : U ∈ small k V ↔ U ⊆ V ∧ U.card ≤ k := by
  simp [small]

lemma card_biUnion_real {α β : Type} (s : Finset α) (t : α → Finset β) {c : ℝ}
    (h : ∀ a ∈ s, ((t a).card : ℝ) ≤ c) : ((s.biUnion t).card : ℝ) ≤ s.card * c := by
  have h1 : ((s.biUnion t).card : ℝ) ≤ ∑ a ∈ s, ((t a).card : ℝ) := by exact_mod_cast card_biUnion_le
  exact h1.trans ((sum_le_card_nsmul _ _ _ h).trans_eq (nsmul_eq_mul _ _))

lemma IsPart.merge {W U U' : Finset X} {τ : Fam X} (h : IsPart W τ) (hU : U ∈ τ) (hU' : U' ∈ τ)
    (hne : U ≠ U') : IsPart W (insert (U ∪ U') ((τ.erase U).erase U')) ∧
      (insert (U ∪ U') ((τ.erase U).erase U')).card + 1 = τ.card := by
  have hU0 : U ≠ ∅ := fun e => h.ne (e ▸ hU)
  have hd : ∀ B ∈ (τ.erase U).erase U', Disjoint (U ∪ U') B := fun B hB => by
    simp only [mem_erase] at hB
    exact disjoint_union_left.2 ⟨h.disj _ hU _ hB.2.2 (Ne.symm hB.2.1), h.disj _ hU' _ hB.2.2 (Ne.symm hB.1)⟩
  have hn : U ∪ U' ∉ (τ.erase U).erase U' := fun hm => by
    have := disjoint_self.1 (hd _ hm)
    simp only [bot_eq_empty, union_eq_empty] at this
    exact hU0 this.1
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [← h.union]; ext x
    simp only [mem_biUnion, mem_insert, mem_erase, id]
    constructor
    · rintro ⟨B, rfl | hB, hx⟩
      · rcases mem_union.1 hx with hx | hx
        exacts [⟨U, hU, hx⟩, ⟨U', hU', hx⟩]
      · exact ⟨B, hB.2.2, hx⟩
    · rintro ⟨B, hB, hx⟩
      by_cases e1 : B = U
      · exact ⟨_, Or.inl rfl, mem_union_left _ (e1 ▸ hx)⟩
      by_cases e2 : B = U'
      · exact ⟨_, Or.inl rfl, mem_union_right _ (e2 ▸ hx)⟩
      exact ⟨B, Or.inr ⟨e2, e1, hB⟩, hx⟩
  · intro hm
    rcases mem_insert.1 hm with e | e
    · exact hU0 (union_eq_empty.1 e.symm).1
    · exact h.ne (mem_of_mem_erase (mem_of_mem_erase e))
  · intro A hA B hB hAB
    rcases mem_insert.1 hA with rfl | hA <;> rcases mem_insert.1 hB with rfl | hB
    · exact absurd rfl hAB
    · exact hd _ hB
    · exact (hd _ hA).symm
    · exact h.disj _ (mem_of_mem_erase (mem_of_mem_erase hA)) _
        (mem_of_mem_erase (mem_of_mem_erase hB)) hAB
  · have h1 : U' ∈ τ.erase U := mem_erase.2 ⟨hne.symm, hU'⟩
    have h2 := card_erase_add_one h1
    have h3 := card_erase_add_one hU
    rw [card_insert_of_notMem hn]; omega

lemma scat_fam {k : ℕ} (W : Finset X) (l : X → Option (Fin k)) :
    IsFam k (scat W l) ∧ (scat W l).biUnion id ⊆ W := by
  unfold scat
  split_ifs with h
  · have hs : ((univ.image fun i : Fin k => W.filter fun x => l x = some i).erase ∅).biUnion id
        ⊆ W.filter fun x => l x ≠ none := by
      intro x hx
      simp only [mem_biUnion, mem_erase, mem_image, id] at hx
      obtain ⟨U, ⟨-, i, -, rfl⟩, hx⟩ := hx
      exact mem_filter.2 ⟨(mem_filter.1 hx).1, by simp [(mem_filter.1 hx).2]⟩
    refine ⟨⟨⟨rfl, notMem_erase _ _, fun U hU U' hU' hne => ?_⟩, (card_le_card hs).trans h⟩,
      hs.trans (filter_subset _ _)⟩
    simp only [mem_erase, mem_image] at hU hU'
    obtain ⟨-, i, -, rfl⟩ := hU
    obtain ⟨-, j, -, rfl⟩ := hU'
    refine disjoint_left.2 fun x h1 h2 => hne ?_
    have : i = j := Option.some_inj.1 ((mem_filter.1 h1).2.symm.trans (mem_filter.1 h2).2)
    rw [this]
  · exact ⟨⟨⟨rfl, by simp, by simp⟩, by simp⟩, by simp⟩

lemma IsPart.single {A : Finset X} {τ : Fam X} {y : X} (h : IsPart A τ) (hy : y ∉ A) :
    IsPart (insert y A) (insert {y} τ) ∧ {y} ∉ τ := by
  have hd : ∀ B ∈ τ, Disjoint {y} B := fun B hB => disjoint_singleton_left.2 fun e => hy (h.sub hB e)
  refine ⟨⟨by rw [biUnion_insert, h.union]; rfl, ?_, ?_⟩, fun e => hy (h.sub e (mem_singleton_self y))⟩
  · intro hm
    rcases mem_insert.1 hm with e | e
    · exact singleton_ne_empty y e.symm
    · exact h.ne e
  · intro B hB C hC hne
    rcases mem_insert.1 hB with rfl | hB <;> rcases mem_insert.1 hC with rfl | hC
    · exact absurd rfl hne
    · exact hd _ hC
    · exact (hd _ hB).symm
    · exact h.disj _ hB _ hC hne

lemma IsPart.triple {A U U' : Finset X} {τ : Fam X} {y : X} (h : IsPart A τ) (hy : y ∉ A)
    (hU : U ∈ τ) (hU' : U' ∈ τ) (hne : U ≠ U') :
    IsPart (insert y A) (insert (insert y (U ∪ U')) ((τ.erase U).erase U')) ∧
      (insert (insert y (U ∪ U')) ((τ.erase U).erase U')).card + 1 = τ.card := by
  obtain ⟨a1, a2⟩ := h.merge hU hU' hne
  obtain ⟨b1, b2⟩ := a1.single hy
  have hn : U ∪ U' ∉ (τ.erase U).erase U' := fun hm => by
    rw [insert_eq_of_mem hm] at a2
    have h2 := card_erase_add_one (mem_erase.2 ⟨hne.symm, hU'⟩ : U' ∈ τ.erase U)
    have h3 := card_erase_add_one hU
    omega
  obtain ⟨c1, c2⟩ := b1.merge (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _))
    fun e => b2 (e ▸ mem_insert_self _ _)
  rw [erase_insert b2, erase_insert hn, ← insert_eq] at c1 c2
  rw [card_insert_of_notMem b2] at c2
  exact ⟨c1, by omega⟩

namespace Scheme
variable (sc : Scheme X Y M R0 R SK PK S) {pa : Par}

lemma TT_eq {ω ω' : (Om X Y M R0 R pa)} {ρ ρ'} (h : sc.TT ω' ρ' = sc.TT ω ρ) :
    sc.Vr ω' ρ' = sc.Vr ω ρ ∧ ∀ x ∈ sc.Vr ω ρ, ω'.f x = ω.f x :=
  Om.tab_eq.1 (congrArg (fun t => t.2.2) h)

lemma early_mono {n n' : ℕ} (h : n ≤ n') {a : pa.Idx} (ha : pa.early n a) : pa.early n' a := by
  rcases a with i | a
  · trivial
  · exact lt_of_lt_of_le ha h

section stage
variable {sc} {st : State X (Om X Y M R0 R pa)} {n : ℕ}
lemma mem_O {ω : (Om X Y M R0 R pa)} {τ : Fam X} {x : X} :
    x ∈ st.O ω τ ↔ x ∈ st.Lam ω ∅ ∨ ∃ U ∈ τ, x ∈ st.Lam ω U := by
  simp [State.O]
lemma O_mono (st : State X (Om X Y M R0 R pa)) (ω : (Om X Y M R0 R pa)) {τ τ' : Fam X} (h : τ ⊆ τ') : st.O ω τ ⊆ st.O ω τ' :=
  biUnion_subset_biUnion_of_subset_left _ (insert_subset_insert _ h)
lemma Inv.leak_fam (hi : sc.Inv st n) (ω : (Om X Y M R0 R pa)) (c) :
    IsFam pa.k (sc.leak st ω c) ∧ (sc.leak st ω c).biUnion id ⊆ sc.W ω c.1 := by
  unfold leak
  split_ifs
  · exact hi.part ω _
  · exact scat_fam _ _
  all_goals exact ⟨⟨⟨rfl, by simp, by simp⟩, by simp⟩, by simp⟩
lemma Inv.leak_mem (hi : sc.Inv st n) {ω : (Om X Y M R0 R pa)} {c U} (h : U ∈ sc.leak st ω c) :
    sc.good ω c.1 ∧ U ≠ ∅ ∧ U ⊆ sc.W ω c.1 ∧ U ∈ small pa.k (sc.Vr ω c.1) := by
  obtain ⟨a, b⟩ := hi.leak_fam ω c
  have g : sc.good ω c.1 := by
    by_contra hn; simp [leak, hn] at h
  exact ⟨g, fun e => a.1.ne (e ▸ h), (a.1.sub h).trans b, mem_small.2
    ⟨((a.1.sub h).trans b).trans inter_subset_left, (card_le_card (a.1.sub h)).trans a.2⟩⟩
lemma Inv.leak_card (hi : sc.Inv st n) (ω : (Om X Y M R0 R pa)) (c) : (sc.leak st ω c).card ≤ pa.k :=
  (hi.leak_fam ω c).1.1.card_le.trans (hi.leak_fam ω c).1.2
lemma Inv.loc' (hi : sc.Inv st n) {ω ω' : (Om X Y M R0 R pa)} (h1 : ω'.1 = ω.1) (h2 : ω'.f = ω.f)
    (h3 : ∀ a, pa.early n a → ω'.cell a = ω.cell a) :
    sc.CC st n ω' = sc.CC st n ω ∧ sc.leak st ω' = sc.leak st ω ∧ st.O ω' = st.O ω ∧
      (∀ τ, sc.view st n τ ω' = sc.view st n τ ω) ∧ sc.That st ω' = sc.That st ω ∧
      sc.Lhat st ω' = sc.Lhat st ω := by
  obtain ⟨p1, p2, p3⟩ := hi.loc ω ω' h1 h2 h3
  obtain ⟨-, a2, -, a4, a5, -⟩ := sc.world_congr h1 h2
  obtain ⟨-, -, b3, b4, b5, -⟩ := sc.h0_congr h1 h2 fun i => h3 _ trivial
  have c1 : sc.CC st n ω' = sc.CC st n ω := by
    simp only [CC, p1, Prod.mk.injEq, true_and, Adv, b5,
      (sc.hist_eq (sc.hist_congr0 h1 h2 fun i => h3 _ trivial)).2]
    funext s' j
    split_ifs with hs
    · rw [Om.pool_eq, h3 (.inr (s', .inl j)) hs]; rfl
    · rfl
  have c3 : st.O ω' = st.O ω := by funext τ; simp only [State.O, p2]
  have c6 : sc.Lhat st ω' = sc.Lhat st ω := by funext ρ; simp only [Lhat, p2, a2]
  refine ⟨c1, ?_, c3, fun τ => by simp only [view, c1, c3, a5], ?_, c6⟩
  · funext c; simp only [leak, p3, b3, b4]
  · funext ρ; simp only [That, a4, a5, c6]
lemma Inv.O_stop (hi : sc.Inv st n) {ω ω' : (Om X Y M R0 R pa)} (τ : Fam X) (h : st.Pub ω' = st.Pub ω)
    (h2 : ∀ x ∈ st.O ω τ, ω'.f x = ω.f x) : st.O ω' τ = st.O ω τ :=
  biUnion_congr rfl fun U hU => hi.stop ω ω' U h fun x hx => h2 x (mem_biUnion.2 ⟨U, hU, hx⟩)
lemma Inv.view_eq (hi : sc.Inv st n) {ω ω' : (Om X Y M R0 R pa)} (τ : Fam X) (h : sc.CC st n ω' = sc.CC st n ω)
    (h2 : ∀ x ∈ st.O ω τ, ω'.f x = ω.f x) :
    sc.view st n τ ω' = sc.view st n τ ω := by
  have hO := hi.O_stop τ (congrArg Prod.fst h) h2
  simp only [view, h, Om.tab_eq.2 ⟨hO, h2⟩]
lemma Inv.CC_hist (hi : sc.Inv st n) {ω ω' : (Om X Y M R0 R pa)} (h1 : ω'.1 = ω.1)
    (h3 : ∀ a, pa.early n a → ω'.cell a = ω.cell a)
    (h2 : ∀ x ∈ sc.dom ω (pa.early n) ∪ st.Lam ω ∅, ω'.f x = ω.f x) :
    sc.CC st n ω' = sc.CC st n ω := by
  obtain ⟨a1, -, -, a4, a5⟩ := sc.dom_congr (pa.early n) h1 (fun a ha => by rw [h3 a ha])
    fun x hx => h2 x (mem_union_left _ hx)
  have p := hi.hist ω ω' a1 (fun a ha => by rw [h3 a ha]; exact ⟨(a4 a ha).1, rfl⟩)
    fun x hx => h2 x (mem_union_right _ hx)
  obtain ⟨e1, e2⟩ := sc.hist_eq (sc.hist_congr (A := pa.early n) h1 (fun a ha => by rw [h3 a ha])
    (fun x hx => h2 x (mem_union_left _ hx)) fun _ => trivial)
  simp only [CC, p, Prod.mk.injEq, true_and, Adv, e2]
  funext s' j
  split_ifs with hs
  · obtain ⟨b1, b2⟩ := (a5 fun _ => trivial).2.2 (.inr (s', .inl j)) hs
    rw [Om.pool_eq, Om.pool_eq, h3 (.inr (s', .inl j)) hs]
    simp only [adv1, b1, b2, e1]
  · rfl
variable {s : Fin pa.S} {x : ℕ}
lemma PubN_iff {ω ω' : (Om X Y M R0 R pa)} : sc.PubN st s x ω' = sc.PubN st s x ω ↔ st.Pub ω' = st.Pub ω ∧
    (∀ j, (ω'.pool s j).2.1 = (ω.pool s j).2.1 ∧
      sc.That st ω' (ω'.pool s j).1 = sc.That st ω (ω.pool s j).1) ∧
    ∀ i : Fin pa.N, (i : ℕ) < x → sc.That st ω' (ω'.tail s i).1 = sc.That st ω (ω.tail s i).1 := by
  rw [PubN, cls_eq, Prod.mk.injEq, Prod.mk.injEq, funext_iff, funext_iff]
  refine and_congr Iff.rfl (and_congr (forall_congr' fun j => Prod.mk_inj) (forall_congr' fun i => ?_))
  split_ifs with hi
  · simp only [Option.some_inj, hi, true_imp_iff]
  · simp [hi]
lemma That_eq {ω ω' : (Om X Y M R0 R pa)} {ρ ρ'} (h : sc.That st ω' ρ' = sc.That st ω ρ) :
    sc.Vr ω' ρ' = sc.Vr ω ρ ∧ sc.Lhat st ω' ρ' = sc.Lhat st ω ρ ∧
      ∀ y ∈ sc.Lhat st ω ρ, ω'.f y = ω.f y :=
  ⟨(sc.TT_eq (congrArg Prod.fst h)).1, Om.tab_eq.1 (congrArg Prod.snd h)⟩
lemma mem_PC {ω : (Om X Y M R0 R pa)} {y : X} : y ∈ sc.PC st s x ω ↔ (∃ j, y ∈ sc.Lhat st ω (ω.pool s j).1) ∨
    ∃ i : Fin pa.N, (i : ℕ) < x ∧ y ∈ sc.Lhat st ω (ω.tail s i).1 := by
  simp only [PC, mem_union, mem_biUnion, mem_filter, mem_univ, true_and]
lemma PubN_eq {ω ω' : (Om X Y M R0 R pa)} (h : sc.PubN st s x ω' = sc.PubN st s x ω) :
    st.Pub ω' = st.Pub ω ∧ sc.PC st s x ω' = sc.PC st s x ω ∧
      (∀ y ∈ sc.PC st s x ω, ω'.f y = ω.f y) ∧ ω'.un s = ω.un s ∧
      (∀ j, (ω'.pool s j).2.1 = (ω.pool s j).2.1 ∧
        sc.Vr ω' (ω'.pool s j).1 = sc.Vr ω (ω.pool s j).1) ∧
      ∀ x' ≤ x, sc.PubN st s x' ω' = sc.PubN st s x' ω := by
  obtain ⟨a, b, c⟩ := PubN_iff.1 h
  refine ⟨a, ?_, fun y hy => ?_, ?_, fun j => ⟨(b j).1, (That_eq (b j).2).1⟩,
    fun x' hx => PubN_iff.2 ⟨a, b, fun i hi => c i (by omega)⟩⟩
  · unfold PC
    congr 1
    · exact biUnion_congr rfl fun j _ => (That_eq (b j).2).2.1
    · exact biUnion_congr rfl fun i hi => (That_eq (c i (mem_filter.1 hi).2)).2.1
  · rcases mem_PC.1 hy with ⟨j, hj⟩ | ⟨i, hi, hj⟩
    · exact (That_eq (b j).2).2.2 y hj
    · exact (That_eq (c i hi)).2.2 y hj
  · simp only [Om.un, fun j => (b j).1]
lemma Inv.That_of (hi : sc.Inv st n) {ω ω' : (Om X Y M R0 R pa)} (h : st.Pub ω' = st.Pub ω) {ρ ρ'}
    (hT : sc.TT ω' ρ' = sc.TT ω ρ) (h2 : ∀ y ∈ sc.Lhat st ω ρ, ω'.f y = ω.f y) :
    sc.That st ω' ρ' = sc.That st ω ρ := by
  have : sc.Lhat st ω' ρ' = sc.Lhat st ω ρ := by
    unfold Lhat
    rw [(sc.TT_eq hT).1]
    exact biUnion_congr rfl fun U hU => hi.stop ω ω' U h fun y hy => h2 y (mem_biUnion.2 ⟨U, hU, hy⟩)
  simp only [That, hT, Om.tab_eq.2 ⟨this, h2⟩]
lemma Inv.PubN_of (hi : sc.Inv st s) {ω ω' : (Om X Y M R0 R pa)} (h : st.Pub ω' = st.Pub ω)
    (hT : ∀ a, pa.early (s + 1) a → sc.TT ω' (ω'.cell a).1 = sc.TT ω (ω.cell a).1 ∧
      (ω'.cell a).2.1 = (ω.cell a).2.1)
    (h2 : ∀ y ∈ sc.PC st s x ω, ω'.f y = ω.f y) : sc.PubN st s x ω' = sc.PubN st s x ω :=
  PubN_iff.2 ⟨h, fun j => ⟨(hT (.inr (s, .inl j)) (Nat.lt_succ_self _)).2,
      hi.That_of h (hT (.inr (s, .inl j)) (Nat.lt_succ_self _)).1
        fun y hy => h2 y (mem_PC.2 (Or.inl ⟨j, hy⟩))⟩,
    fun i hx => hi.That_of h (hT (.inr (s, .inr i)) (Nat.lt_succ_self _)).1
        fun y hy => h2 y (mem_PC.2 (Or.inr ⟨i, hx, hy⟩))⟩
lemma Inv.next_Lam (hi : sc.Inv st s) {ω ω' : (Om X Y M R0 R pa)} (U : Finset X)
    (h : sc.PubN st s x ω' = sc.PubN st s x ω) (h2 : ∀ y ∈ st.Lam ω U, ω'.f y = ω.f y) :
    (sc.next st s x).Lam ω' U = (sc.next st s x).Lam ω U := by
  obtain ⟨a, b, -⟩ := PubN_eq h
  simp only [next, hi.stop ω ω' U a h2, b]
  congr 1
  refine biUnion_congr rfl fun U' hU' => ?_
  have h3 : ∀ y ∈ st.Lam ω U', ω'.f y = ω.f y := fun y hy =>
    h2 y (hi.mono ω _ _ (mem_powerset.1 hU') hy)
  have : sc.GU st s x U' ω' = sc.GU st s x U' ω := by
    simp only [GU, h, Om.tab_eq.2 ⟨hi.stop ω ω' U' a h3, h3⟩]
  simp only [hv, this]
lemma Lam_small_PC {ω : (Om X Y M R0 R pa)} {j U} (h : U ∈ small pa.k (sc.Vr ω (ω.pool s j).1)) :
    st.Lam ω U ⊆ sc.PC st s x ω := fun _ hy => mem_PC.2 (Or.inl ⟨j, mem_biUnion.2 ⟨U, h, hy⟩⟩)
lemma Inv.Lam_PC (hi : sc.Inv st n) {ω : (Om X Y M R0 R pa)} {j U} (h : U ∈ sc.leak st ω (ω.pool s j)) :
    st.Lam ω U ⊆ sc.PC st s x ω := Lam_small_PC (hi.leak_mem h).2.2.2
lemma Inv.next_CC (hi : sc.Inv st s) {ω ω' : (Om X Y M R0 R pa)} (h : sc.PubN st s x ω' = sc.PubN st s x ω)
    (hA : sc.Adv (s + 1) ω' = sc.Adv (s + 1) ω) :
    sc.CC st s ω' = sc.CC st s ω ∧
      ∀ j, sc.leak st ω' (ω'.pool s j) = sc.leak st ω (ω.pool s j) := by
  obtain ⟨a, -, c, -, d, -⟩ := PubN_eq h
  have hC : sc.CC st s ω' = sc.CC st s ω := by
    refine Prod.ext a (Prod.ext (congrArg Prod.fst hA :) ?_)
    funext s' j
    have := congrFun (congrFun (congrArg Prod.snd hA) s') j
    simp only [CC, Adv] at this ⊢
    split_ifs with hs
    · rwa [if_pos (by omega), if_pos (by omega)] at this
    · rfl
  refine ⟨hC, fun j => ?_⟩
  have e := congrFun (congrFun (congrArg Prod.snd hA) s) j
  simp only [Adv, Nat.lt_succ_self, if_true, adv1, (d j).1] at e
  by_cases ht : (ω.pool s j).2.1 = 1
  · simp only [ht, if_true] at e
    by_cases g : sc.good ω (ω.pool s j).1
    · have hl : sc.leak st ω (ω.pool s j) = st.pi ω (sc.W ω (ω.pool s j).1) := by
        simp only [leak, g, ht, if_true]
      by_cases g' : sc.good ω' (ω'.pool s j).1
      · simp only [g, g', if_true] at e
        have e' := congrArg (·.biUnion id) e
        simp only [chain, chainOf_union] at e'
        rw [e'] at e
        simp only [leak, g, g', (d j).1, ht, if_true, e']
        refine hi.pistop ω ω' _ hC e fun y hy => c y ?_
        rcases mem_O.1 hy with hy | ⟨U, hU, hy⟩
        · exact Lam_small_PC (j := j) (mem_small.2 (by simp)) hy
        · exact hi.Lam_PC (hl ▸ hU) hy
      · simp only [g, g', if_true, if_false] at e
        exact absurd e.symm (insert_ne_empty _ _)
    · by_cases g' : sc.good ω' (ω'.pool s j).1
      · simp [g, g', chain, chainOf] at e
      · simp only [leak, g, g', if_false]
  · simp only [ht, if_false] at e
    simp only [leak, (d j).1, ht, if_false, e]
lemma Inv.next_pi (hi : sc.Inv st n) (ω : (Om X Y M R0 R pa)) (W : Finset X) :
    (¬ sc.Link st s ω W → (sc.next st s x).pi ω W = st.pi ω W) ∧
    (sc.Link st s ω W → ((sc.next st s x).pi ω W).card + 1 = (st.pi ω W).card ∧
      ∃ U ∈ st.pi ω W, ∃ U' ∈ st.pi ω W, U ≠ U' ∧ sc.linkP st s ω W U U' ∧
        (sc.next st s x).pi ω W = insert (U ∪ U') (((st.pi ω W).erase U).erase U')) ∧
    ∀ U ∈ st.pi ω W, ∃ U' ∈ (sc.next st s x).pi ω W, U ⊆ U' := by
  have a : ¬ sc.Link st s ω W → (sc.next st s x).pi ω W = st.pi ω W := fun h => dif_neg h
  have b : sc.Link st s ω W → ∃ U ∈ st.pi ω W, ∃ U' ∈ st.pi ω W, U ≠ U' ∧ sc.linkP st s ω W U U' ∧
        (sc.next st s x).pi ω W = insert (U ∪ U') (((st.pi ω W).erase U).erase U') := fun h =>
    ⟨_, h.choose_spec.1, _, h.choose_spec.2.1, h.choose_spec.2.2.1, h.choose_spec.2.2.2, dif_pos h⟩
  refine ⟨a, fun h => ⟨?_, b h⟩, fun B hB => ?_⟩
  · obtain ⟨U, h1, U', h2, h3, -, e⟩ := b h
    rw [e]; exact ((hi.part ω W).1.1.merge h1 h2 h3).2
  · by_cases h : sc.Link st s ω W
    · obtain ⟨U, h1, U', h2, h3, -, e⟩ := b h
      rw [e]
      by_cases e1 : B = U
      · exact ⟨_, mem_insert_self _ _, e1 ▸ subset_union_left⟩
      by_cases e2 : B = U'
      · exact ⟨_, mem_insert_self _ _, e2 ▸ subset_union_right⟩
      exact ⟨B, mem_insert_of_mem (by simp [e1, e2, hB]), Subset.refl _⟩
    · exact ⟨B, (a h).symm ▸ hB, Subset.refl _⟩

/-- the three cases of a token stage -/
lemma tokRule_cases (k : ℕ) (τ : Fam X) (Z : Finset X) (P : X → Finset X → Finset X → Prop) :
    (¬ (Z.Nonempty ∧ (τ.biUnion id).card < k) ∧ tokRule k τ Z P = τ) ∨
    ((τ.biUnion id).card < k ∧ ∃ y ∈ Z,
      (∃ U ∈ τ, ∃ U' ∈ τ, U ≠ U' ∧ P y U U' ∧
        tokRule k τ Z P = insert (insert y (U ∪ U')) ((τ.erase U).erase U')) ∨
      ((¬ ∃ pr : Finset X × Finset X, pr.1 ∈ τ ∧ pr.2 ∈ τ ∧ pr.1 ≠ pr.2 ∧ P y pr.1 pr.2) ∧
        tokRule k τ Z P = insert {y} τ)) := by
  unfold tokRule
  split_ifs with hz h
  · exact Or.inr ⟨hz.2, _, hz.1.choose_spec, Or.inl ⟨_, h.choose_spec.1, _, h.choose_spec.2.1,
      h.choose_spec.2.2.1, h.choose_spec.2.2.2, rfl⟩⟩
  · exact Or.inr ⟨hz.2, _, hz.1.choose_spec, Or.inr ⟨h, rfl⟩⟩
  · exact Or.inl ⟨hz, rfl⟩

lemma Inv.union_O (hi : sc.Inv st n) (ω : (Om X Y M R0 R pa)) (τ : Fam X) :
    τ.biUnion id ⊆ (sc.next st s x).O ω τ := fun y hy => by
  obtain ⟨U, hU, hy⟩ := mem_biUnion.1 hy
  exact mem_O.2 (Or.inr ⟨U, hU, mem_union_left _ (mem_union_left _ (hi.sub ω U hy))⟩)

/-- 2 |union| - |τ|: rises at every change of the state -/
def pot (τ : Fam X) : ℕ := 2 * (τ.biUnion id).card - τ.card

lemma Inv.nextB_pi (hi : sc.Inv st n) (b : Prop) (ω : (Om X Y M R0 R pa)) (W : Finset X) :
    (IsFam pa.k ((sc.nextB st s x b).pi ω W) ∧ ((sc.nextB st s x b).pi ω W).biUnion id ⊆ W) ∧
    (∀ U ∈ st.pi ω W, ∃ U' ∈ (sc.nextB st s x b).pi ω W, U ⊆ U') ∧
    ((sc.nextB st s x b).pi ω W = st.pi ω W ∨ pot (st.pi ω W) < pot ((sc.nextB st s x b).pi ω W)) ∧
    ((sc.nextB st s x b).pi ω W).card ≤ (st.pi ω W).card + 1 := by
  obtain ⟨⟨p1, p2⟩, p3⟩ := hi.part ω W
  have p4 := p1.card_le
  by_cases hb : b
  · simp only [nextB, if_pos hb]
    rcases tokRule_cases pa.k (st.pi ω W) (firstOf (sc.chain ω W) (W \ (sc.next st s x).O ω (st.pi ω W)))
      (sc.tripP st s ω W) with ⟨-, e⟩ | ⟨hk, y, hy, H⟩
    · rw [e]; exact ⟨hi.part ω W, fun U hU => ⟨U, hU, Subset.refl _⟩, Or.inl rfl, by omega⟩
    replace hy := firstOf_sub _ _ hy
    have hy1 : y ∉ (st.pi ω W).biUnion id := fun h => (mem_sdiff.1 hy).2 (hi.union_O ω _ h)
    have hc := card_insert_of_notMem hy1
    rcases H with ⟨U, hU, U', hU', hne, -, e⟩ | ⟨-, e⟩
    · obtain ⟨a1, a2⟩ := p1.triple hy1 hU hU' hne
      rw [e]
      refine ⟨⟨⟨by rw [a1.union]; exact a1, by rw [a1.union]; omega⟩, by
        rw [a1.union]; exact insert_subset (mem_sdiff.1 hy).1 p3⟩, fun B hB => ?_,
        Or.inr (by unfold pot; rw [a1.union]; omega), by omega⟩
      by_cases e1 : B = U
      · exact ⟨_, mem_insert_self _ _, e1 ▸ subset_union_left.trans (subset_insert _ _)⟩
      by_cases e2 : B = U'
      · exact ⟨_, mem_insert_self _ _, e2 ▸ subset_union_right.trans (subset_insert _ _)⟩
      exact ⟨B, mem_insert_of_mem (by simp [e1, e2, hB]), Subset.refl _⟩
    · obtain ⟨a1, a2⟩ := p1.single hy1
      have a3 := card_insert_of_notMem a2
      rw [e]
      exact ⟨⟨⟨by rw [a1.union]; exact a1, by rw [a1.union]; omega⟩, by
        rw [a1.union]; exact insert_subset (mem_sdiff.1 hy).1 p3⟩,
        fun B hB => ⟨B, mem_insert_of_mem hB, Subset.refl _⟩,
        Or.inr (by unfold pot; rw [a1.union]; omega), by omega⟩
  · simp only [nextB, if_neg hb]
    obtain ⟨a, b, c⟩ := hi.next_pi (s := s) (x := x) ω W
    by_cases hl : sc.Link st s ω W
    · obtain ⟨hc, U, h1, U', h2, h3, -, e⟩ := b hl
      have a1 := (p1.merge h1 h2 h3).1
      rw [← e] at a1
      exact ⟨⟨⟨by rw [a1.union]; exact a1, by rw [a1.union]; exact p2⟩, by rw [a1.union]; exact p3⟩, c,
        Or.inr (by unfold pot; rw [a1.union]; omega), by omega⟩
    · refine ⟨?_, c, Or.inl (a hl), by rw [a hl]; omega⟩
      rw [a hl]; exact hi.part ω W
end stage
end Scheme
end PlainSigFloors
