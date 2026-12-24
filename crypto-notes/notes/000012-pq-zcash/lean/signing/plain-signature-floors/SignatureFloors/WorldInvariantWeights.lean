-- Part of the proof for an arbitrary distribution of worlds (definitions in WorldExperimentDefs).
import SignatureFloors.WorldExpectationTools
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors
variable {X Y M R0 R SK PK S : Type}
variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]
variable [Tilt R0 X Y]

lemma DD_nonneg {β : Type} {w : Finset β → ℝ} (hw : ∀ τ, 0 ≤ w τ) (τ : Finset β) : 0 ≤ DD w τ := by
  induction τ using Finset.strongInduction with
  | H τ ih =>
    by_cases h : τ = ∅
    · rw [h, DD_empty]; exact zero_le_one
    · rw [DD_ne w h]; exact sum_nonneg fun τ2 h2 => mul_nonneg (hw _) (ih _ (mem_ssubsets.1 h2))

lemma pi_E_prod {ι Z : Type} [Fintype ι] [Fintype Z] (μ : ι → Law Z) (g : ι → Z → ℝ) :
    ((Law.pi μ).E fun c => ∏ i, g i (c i)) = ∏ i, (μ i).E (g i) := by
  simp only [Law.E, Law.pi, ← prod_mul_distrib]
  rw [← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => univ) fun x y => (μ x).p y * g x y]

lemma ind_forall {ι : Type} [Fintype ι] (p : ι → Prop) : ind (∀ i, p i) = ∏ i, ind (p i) := by
  by_cases h : ∀ i, p i
  · rw [ind_pos h, prod_eq_one fun i _ => ind_pos (h i)]
  · rw [ind_neg h]; push Not at h
    obtain ⟨i, hi⟩ := h
    exact (prod_eq_zero (mem_univ i) (ind_neg hi)).symm

lemma ind_exists_le {ι : Type} (s : Finset ι) (p : ι → Prop) :
    ind (∃ i ∈ s, p i) ≤ ∑ i ∈ s, ind (p i) := by
  by_cases h : ∃ i ∈ s, p i
  · rw [ind_pos h]; obtain ⟨i, hi, hp⟩ := h
    rw [← ind_pos hp]; exact single_le_sum (f := fun i => ind (p i)) (fun _ _ => ind_nonneg _) hi
  · rw [ind_neg h]; exact sum_nonneg fun _ _ => ind_nonneg _

lemma sum_ind_mem {ι : Type} [Fintype ι] (A : Finset ι) : ∑ x, ind (x ∈ A) = A.card := by
  have : ∀ x, ind (x ∈ A) = if x ∈ A then (1 : ℝ) else 0 := fun x => by
    by_cases h : x ∈ A <;> simp [ind, h]
  simp [this]

lemma a_pow_le {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) (t : ℕ) : a * (1 - a) ^ t ≤ 1 / (t + 1) := by
  have key : ∀ t : ℕ, (1 + t * a) * (1 - a) ^ t ≤ 1 := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have hp : 0 ≤ (1 - a) ^ t := pow_nonneg (by linarith) _
      have : (1 + (t + 1) * a) * (1 - a) ≤ 1 + t * a := by
        have : (0 : ℝ) ≤ t := by positivity
        nlinarith [mul_nonneg this (mul_nonneg h0 h0)]
      rw [pow_succ]; push_cast; nlinarith
  have hp : 0 ≤ (1 - a) ^ t := pow_nonneg (by linarith) _
  rw [le_div_iff₀ (by positivity)]
  nlinarith [key t]

lemma scat_prob {k : ℕ} {W A : Finset X} {τ : Fam X} (hp : IsPart A τ) (hne : τ ≠ ∅) (hA : A ⊆ W)
    (hW : W.card ≤ k) : 1 ≤ (((k : ℝ) + 1) ^ 3) ^ A.card * (Scheme.labs X k).E fun l => ind (scat W l = τ) := by
  have hc : Fintype.card τ ≤ Fintype.card (Fin k) := by
    simpa using hp.card_le.trans ((card_le_card hA).trans hW)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  let l0 : X → Option (Fin k) := fun x =>
    if h : ∃ U : τ, x ∈ U.1 then some (e h.choose) else none
  have hl0 : ∀ x (U : τ), l0 x = some (e U) ↔ x ∈ U.1 := by
    intro x U
    simp only [l0]
    split_ifs with h
    · rw [Option.some_inj, e.apply_eq_iff_eq]
      refine ⟨fun h' => h' ▸ h.choose_spec, fun h' => ?_⟩
      by_contra hn
      exact disjoint_left.1 (hp.disj _ h.choose.2 _ U.2 fun e' => hn (Subtype.ext e')) h.choose_spec h'
    · simp only [false_iff]; exact fun h' => h ⟨U, h'⟩
  have hs : ∀ l : X → Option (Fin k), (∀ x, x ∈ W → l x = l0 x) → scat W l = τ := by
    intro l hl
    have hf : ∀ U : τ, (W.filter fun x => l x = some (e U)) = U.1 := by
      intro U; ext x
      simp only [mem_filter]
      exact ⟨fun h => (hl0 x U).1 (hl x h.1 ▸ h.2), fun h =>
        ⟨hA (hp.sub U.2 h), (hl x (hA (hp.sub U.2 h))).trans ((hl0 x U).2 h)⟩⟩
    ext U
    simp only [scat, mem_erase, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨h1, i, rfl⟩
      obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 h1
      obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
      rw [hl x hx1] at hx2
      simp only [l0] at hx2
      split_ifs at hx2 with h
      rw [← Option.some_inj.1 hx2, hf]; exact h.choose.2
    · intro h; exact ⟨fun e' => hp.ne (e' ▸ h), e ⟨U, h⟩, hf ⟨U, h⟩⟩
  have hA1 : 1 ≤ A.card := (card_pos.2 (nonempty_iff_ne_empty.2 hne)).trans_le hp.card_le
  set K : ℝ := k + 1 with hK
  have hK1 : 1 ≤ K := by have : (0 : ℝ) ≤ k := by positivity
                         linarith
  have hp0 : 0 ≤ 1 - k / K ^ 2 := (labLaw k).nonneg none
  have hp1 : 1 - k / K ^ 2 ≤ 1 := by have : (0 : ℝ) ≤ k / K ^ 2 := by positivity
                                     linarith
  have h1 : (∏ x, (if x ∈ A then 1 / K ^ 2 else 1) * (if x ∈ W then 1 - k / K ^ 2 else 1))
      ≤ (Scheme.labs X k).E fun l => ind (scat W l = τ) := by
    refine le_trans ?_ (Law.E_mono _ fun l => ind_mono (hs l))
    simp only [ind_forall, Scheme.labs]
    rw [pi_E_prod (fun _ => labLaw k) fun x o => ind (x ∈ W → o = l0 x)]
    refine prod_le_prod₀ (fun x _ => mul_nonneg (by split_ifs <;> positivity)
      (by split_ifs; exacts [hp0, zero_le_one])) fun x _ => ?_
    by_cases hx : x ∈ W
    · have : ((labLaw k).E fun o => ind (x ∈ W → o = l0 x)) = (labLaw k).p (l0 x) := by
        simp [Law.E, ind, hx]
      rw [this, if_pos hx]
      by_cases hxA : x ∈ A
      · rw [if_pos hxA]
        rw [← hp.union] at hxA
        obtain ⟨U, hU, hxU⟩ := mem_biUnion.1 hxA
        rw [(hl0 x ⟨U, hU⟩).2 hxU]
        exact mul_le_of_le_one_right (by positivity) hp1
      · have : l0 x = none := dif_neg fun ⟨U, hU⟩ => hxA (hp.sub U.2 hU)
        rw [if_neg hxA, this, one_mul]; exact le_rfl
    · simp [hx, show x ∉ A from fun h => hx (hA h), ind]
  rw [prod_mul_distrib, prod_ite_mem_eq, prod_ite_mem_eq, prod_const, prod_const] at h1
  have h2 : 1 / K ≤ (1 - k / K ^ 2) ^ W.card := by
    refine le_trans ?_ (pow_le_pow_of_le_one hp0 hp1 hW)
    have := one_add_mul_le_pow (a := -(k / K ^ 2)) (by linarith) k
    refine le_trans ?_ (this.trans_eq (by ring))
    have e : (k : ℝ) = K - 1 := by linarith
    rw [e]; field_simp; nlinarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans h1) (by positivity))
  rw [← mul_assoc, ← mul_pow, show K ^ 3 * (1 / K ^ 2) = K by field_simp, mul_one_div,
    one_le_div (by positivity)]
  exact le_self_pow₀ hK1 (by omega)

namespace Scheme
variable (sc : Scheme X Y M R0 R SK PK S) {pa : Par}

lemma world_congr {ω ω' : (Om X Y M R0 R pa)} (h1 : ω'.1 = ω.1) (h2 : ω'.f = ω.f) :
    sc.pkO ω' = sc.pkO ω ∧ sc.Vr ω' = sc.Vr ω ∧ sc.Qr ω' = sc.Qr ω ∧ sc.TT ω' = sc.TT ω ∧
      ω'.tab = ω.tab ∧ ∀ U, sc.pV U ω' = sc.pV U ω := by
  obtain ⟨r, f, c⟩ := ω
  obtain ⟨r', f', c'⟩ := ω'
  simp only [Om.f] at h1 h2
  subst h1 h2
  exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

lemma early0 {a : pa.Idx} (h : pa.early 0 a) : ∃ i, a = .inl i := by
  rcases a with i | a
  · exact ⟨i, rfl⟩
  · simp [Par.early] at h

lemma h0_congr {ω ω' : (Om X Y M R0 R pa)} (h1 : ω'.1 = ω.1) (h2 : ω'.f = ω.f)
    (h3 : ∀ i, ω'.cell (.inl i) = ω.cell (.inl i)) :
    sc.Seen0 ω' = sc.Seen0 ω ∧ sc.U0 ω' = sc.U0 ω ∧ sc.W ω' = sc.W ω ∧ sc.good ω' = sc.good ω ∧
      sc.adv1 ω' = sc.adv1 ω ∧ sc.scp ω' = sc.scp ω ∧ (∀ τ y, sc.h1 τ y ω' = sc.h1 τ y ω) ∧
      ∀ τ, sc.h2 τ ω' = sc.h2 τ ω := by
  obtain ⟨-, a2, a3, -, -, -⟩ := sc.world_congr h1 h2
  have b1 : sc.Seen0 ω' = sc.Seen0 ω := by simp only [Seen0, a2, h3]
  have b2 : sc.U0 ω' = sc.U0 ω := by
    simp only [U0, b1, dom, h1, h2, a3]
    congr 2
    refine biUnion_congr rfl fun a ha => ?_
    obtain ⟨i, rfl⟩ := early0 (mem_filter.1 ha).2
    rw [h3]
  have b3 : sc.W ω' = sc.W ω := by funext ρ; simp only [W, a2, b2]
  have b4 : sc.good ω' = sc.good ω := by funext ρ; simp only [good, h1, h2, b3]
  have b5 : sc.scp ω' = sc.scp ω := by funext τ; simp only [scp, b3, b4]
  refine ⟨b1, b2, b3, b4, ?_, b5, fun τ y => by simp only [Scheme.h1, b3, b4, a2],
    fun τ => by simp only [Scheme.h2, b5]⟩
  funext c; simp only [adv1, b3, b4]

lemma dom_mono (ω : (Om X Y M R0 R pa)) {A B : pa.Idx → Prop} (h : ∀ a, A a → B a) : sc.dom ω A ⊆ sc.dom ω B :=
  union_subset_union_right (biUnion_subset_biUnion_of_subset_left _ fun a ha => by
    simp only [mem_filter, mem_univ, true_and] at *; exact h a ha)

lemma dom_congr0 {ω ω' : (Om X Y M R0 R pa)} (A : pa.Idx → Prop) (h1 : ω'.1 = ω.1)
    (h3 : ∀ a, A a → (ω'.cell a).1 = (ω.cell a).1) (h2 : ∀ x ∈ sc.dom ω A, ω'.f x = ω.f x) :
    sc.pkO ω' = sc.pkO ω ∧ sc.sk ω'.1 ω'.f = sc.sk ω.1 ω.f ∧ sc.dom ω' A = sc.dom ω A ∧
      (∀ a, A a → (sc.TT ω' (ω.cell a).1 = sc.TT ω (ω.cell a).1 ∧
        sc.Vr ω' (ω.cell a).1 = sc.Vr ω (ω.cell a).1 ∧ sc.Qr ω' (ω.cell a).1 = sc.Qr ω (ω.cell a).1) ∧
        (sc.Acc ω'.1 ω'.f (ω.cell a).1 ω'.f ↔ sc.Acc ω.1 ω.f (ω.cell a).1 ω.f)) := by
  have g := (sc.Gen ω.1).congr (f := ω.f) (g := ω'.f) fun x hx => h2 x (by simp [dom, hx])
  have hsk : sc.sk ω'.1 ω'.f = sc.sk ω.1 ω.f := by simp [sk, h1, g]
  have hpk : sc.pk ω'.1 ω'.f = sc.pk ω.1 ω.f := by simp [pk, h1, g]
  have key : ∀ a, A a → (sc.TT ω' (ω.cell a).1 = sc.TT ω (ω.cell a).1 ∧
        sc.Vr ω' (ω.cell a).1 = sc.Vr ω (ω.cell a).1 ∧ sc.Qr ω' (ω.cell a).1 = sc.Qr ω (ω.cell a).1) ∧
        (sc.Acc ω'.1 ω'.f (ω.cell a).1 ω'.f ↔ sc.Acc ω.1 ω.f (ω.cell a).1 ω.f) := by
    intro a ha
    have hQ : ∀ x ∈ sc.Qr ω (ω.cell a).1, ω'.f x = ω.f x := fun x hx =>
      h2 x (mem_union_right _ (mem_biUnion.2 ⟨a, by simp [ha], hx⟩))
    set ρ := (ω.cell a).1
    have s1 := (sc.Sign (sc.sk ω.1 ω.f) ρ.1 ρ.2).congr (f := ω.f) (g := ω'.f)
      fun x hx => hQ x (by simp [Qr, hx])
    have hT : sc.verT ω'.1 ω'.f ρ ω'.f = sc.verT ω.1 ω.f ρ ω.f := by simp only [verT, hsk, hpk, s1]
    have s2 := (sc.verT ω.1 ω.f ρ ω.f).congr (f := ω.f) (g := ω'.f)
      fun x hx => hQ x (by simp [Qr, Vr, V, hx])
    have hV : sc.Vr ω' ρ = sc.Vr ω ρ := by simp only [Vr, V, hT, s2]
    refine ⟨⟨?_, hV, by simp only [Qr, hsk, s1, hV]⟩, by simp only [Acc, hT, s2]⟩
    simp only [TT, hsk, s1]
    rw [Om.tab_eq.2 ⟨hV, fun x hx => hQ x (mem_union_right _ hx)⟩]
  refine ⟨hpk, hsk, ?_, key⟩
  simp only [dom, h1, g]
  congr 1
  refine biUnion_congr rfl fun a ha => ?_
  have ha := (mem_filter.1 ha).2
  rw [h3 a ha, (key a ha).1.2.2]

lemma dom_congr {ω ω' : (Om X Y M R0 R pa)} (A : pa.Idx → Prop) (h1 : ω'.1 = ω.1)
    (h3 : ∀ a, A a → (ω'.cell a).1 = (ω.cell a).1) (h2 : ∀ x ∈ sc.dom ω A, ω'.f x = ω.f x) :
    sc.pkO ω' = sc.pkO ω ∧ sc.sk ω'.1 ω'.f = sc.sk ω.1 ω.f ∧ sc.dom ω' A = sc.dom ω A ∧
      (∀ a, A a → sc.TT ω' (ω.cell a).1 = sc.TT ω (ω.cell a).1 ∧
        sc.Vr ω' (ω.cell a).1 = sc.Vr ω (ω.cell a).1 ∧ sc.Qr ω' (ω.cell a).1 = sc.Qr ω (ω.cell a).1) ∧
      ((∀ i, A (.inl i)) → sc.Seen0 ω' = sc.Seen0 ω ∧ sc.U0 ω' = sc.U0 ω ∧ ∀ a, A a →
        sc.W ω' (ω.cell a).1 = sc.W ω (ω.cell a).1 ∧
        (sc.good ω' (ω.cell a).1 ↔ sc.good ω (ω.cell a).1)) := by
  obtain ⟨a1, a2, a3, a4⟩ := sc.dom_congr0 A h1 h3 h2
  refine ⟨a1, a2, a3, fun a ha => (a4 a ha).1, fun h0 => ?_⟩
  have hA : ∀ a, pa.early 0 a → A a := fun a ha => by obtain ⟨i, rfl⟩ := early0 ha; exact h0 i
  have b0 := (sc.dom_congr0 (pa.early 0) h1 (fun a ha => h3 a (hA a ha))
    fun x hx => h2 x (sc.dom_mono ω hA hx)).2.2.1
  have b1 : sc.Seen0 ω' = sc.Seen0 ω :=
    biUnion_congr rfl fun i _ => by rw [h3 _ (h0 i), (a4 _ (h0 i)).1.2.1]
  have b2 : sc.U0 ω' = sc.U0 ω := by simp only [U0, b0, b1]
  refine ⟨b1, b2, fun a ha => ?_⟩
  have b3 : sc.W ω' (ω.cell a).1 = sc.W ω (ω.cell a).1 := by simp only [W, b2, (a4 a ha).1.2.1]
  exact ⟨b3, by simp only [good, b3, (a4 a ha).2]⟩

lemma Vr_card (h : sc.Hyp pa) (ω : (Om X Y M R0 R pa)) (ρ : M × R) : (sc.Vr ω ρ).card ≤ pa.v := sc.V_card h.bd ..
lemma card_PJ : Fintype.card pa.PJ = pa.m := by simp [Par.m]
lemma card_Idx : Fintype.card pa.Idx = pa.t + pa.nw := by simp [Par.nw, Par.m]
lemma dom_card (h : sc.Hyp pa) (ω : (Om X Y M R0 R pa)) (A : pa.Idx → Prop) : (sc.dom ω A).card ≤ pa.d := by
  refine (card_union_le _ _).trans (add_le_add
    ((List.toFinset_card_le _).trans ((h.bd.gen _).len _)) ?_)
  refine (card_biUnion_le_card_mul _ _ pa.q fun a _ => ?_).trans ?_
  · exact (card_union_le _ _).trans (le_trans (add_le_add ((List.toFinset_card_le _).trans
      ((h.bd.sign _ _ _).len _)) (sc.Vr_card h _ _)) h.hq)
  · rw [mul_comm, ← card_Idx]; exact Nat.mul_le_mul_left _ (card_le_univ _)
lemma h1_nonneg (τ : Fam X) (y : X) (ω : (Om X Y M R0 R pa)) : 0 ≤ sc.h1 τ y ω :=
  mul_nonneg (by positivity) (Law.E_nonneg _ fun _ => ind_nonneg _)
lemma scp_nonneg0 (τ : Fam X) (ω : (Om X Y M R0 R pa)) : 0 ≤ sc.scp ω τ :=
  Law.E_nonneg _ fun _ => Law.E_nonneg _ fun _ => ind_nonneg _
lemma h2_nonneg (τ : Fam X) (ω : (Om X Y M R0 R pa)) : 0 ≤ sc.h2 τ ω :=
  DD_nonneg (fun _ => mul_nonneg (by positivity) (sc.scp_nonneg0 _ _)) _

lemma subset_prob_bound (ω : (Om X Y M R0 R pa)) {τ : Fam X} {A : Finset X} (hp : IsPart A τ) (hne : τ ≠ ∅) :
    (sc.rho.E fun ρ => ind (sc.good ω ρ ∧ A ⊆ sc.W ω ρ)) ≤ pa.c3 ^ A.card * sc.scp ω τ := by
  rw [scp, ← Law.E_mul]
  refine Law.E_mono _ fun ρ => ?_
  by_cases h : sc.good ω ρ ∧ A ⊆ sc.W ω ρ
  · rw [ind_pos h]
    simp only [h.1, true_and]
    exact scat_prob hp hne h.2 h.1.2
  · rw [ind_neg h]
    exact mul_nonneg (by unfold Par.c3; positivity) (Law.E_nonneg _ fun _ => ind_nonneg _)

lemma h1_le (h : sc.Hyp pa) (ω : (Om X Y M R0 R pa)) {τ : Fam X} {A : Finset X} (hp : IsPart A τ) (y : X) :
    sc.h1 τ y ω ≤ pa.m * pa.c3 ^ pa.k * sc.h2 τ ω := by
  have hc : 1 ≤ pa.c3 := one_le_pow₀ (by have : (0 : ℝ) ≤ pa.k := by positivity
                                         linarith)
  have hck : 1 ≤ pa.c3 ^ pa.k := one_le_pow₀ hc
  have hm : (1 : ℝ) ≤ pa.m := by have := h.hm; have := h.hk; exact_mod_cast (by omega)
  rw [h1, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  by_cases hne : τ = ∅
  · rw [h2, hne, DD_empty, mul_one]; exact (Law.E_le _ fun _ => ind_le_one _).trans hck
  by_cases hA : A.card ≤ pa.k
  · have e1 : pa.m * sc.scp ω τ ≤ sc.h2 τ ω := by
      rw [h2, DD_ne _ hne]
      have := single_le_sum (f := fun τ2 => pa.m * sc.scp ω (τ \ τ2) * DD (fun τ1 => pa.m * sc.scp ω τ1) τ2)
        (fun τ2 _ => mul_nonneg (mul_nonneg (by positivity) (sc.scp_nonneg0 _ _)) (sc.h2_nonneg τ2 ω))
        (mem_ssubsets.2 (empty_ssubset.2 (nonempty_iff_ne_empty.2 hne)))
      simpa [DD_empty] using this
    have e2 := sc.scp_nonneg0 τ ω
    refine le_trans (Law.E_mono _ fun ρ => ind_mono fun H => ⟨H.1, by rw [H.2.1, hp.union]⟩)
      ((sc.subset_prob_bound ω hp hne).trans (mul_le_mul (pow_le_pow_right₀ hc hA) (by nlinarith) e2 (by linarith)))
  · refine le_trans (Law.E_le _ fun ρ => (ind_neg fun H => hA ?_).le)
      (mul_nonneg (by linarith) (sc.h2_nonneg _ _))
    rw [← hp.union, ← H.2.1]; exact H.1.2

lemma meet (h : sc.Hyp pa) (B : R0 → (X → Y) → M × R → Finset X) (a b : Fin pa.S × (pa.PJ ⊕ Fin pa.N))
    (hab : a ≠ b) : ((sc.PO pa).E fun ω => ind (∃ x ∈ sc.Vr ω (ω.cell (.inr a)).1,
      x ∈ B ω.1 ω.f (ω.cell (.inr b)).1 ∧ ∀ i, x ∉ B ω.1 ω.f (ω.cell (.inl i)).1))
      ≤ pa.v / (pa.t + 1) := by
  rw [PO_E]
  refine Law.E_le _ fun ⟨r, f⟩ => ?_
  let g : X → pa.Idx → Cell X M R pa.k → ℝ := fun x i c => match i with
    | .inl _ => ind (x ∉ B r f c.1)
    | .inr z => if z = a then ind (x ∈ sc.V r f c.1 f) else if z = b then ind (x ∈ B r f c.1) else 1
  have two : ∀ u : Fin pa.S × (pa.PJ ⊕ Fin pa.N) → ℝ, (∀ z, z ≠ a → z ≠ b → u z = 1) →
      ∏ z, u z = u a * u b := fun u hu => Fintype.prod_eq_mul a b hab fun z hz => hu z hz.1 hz.2
  calc _ ≤ (Law.pi fun _ => sc.cellLaw pa.k).E fun c => ∑ x, ∏ i, g x i (c i) := by
        refine Law.E_mono _ fun c => ?_
        refine le_trans (ind_mono fun ⟨x, H⟩ => ⟨x, mem_univ x, H⟩) ((ind_exists_le _ _).trans_eq ?_)
        refine sum_congr rfl fun x _ => ?_
        rw [Fintype.prod_sum_type, two _ fun z h1 h2 => by simp [g, h1, h2], ind_and', ind_and',
          ind_forall]
        simp only [g, if_true, if_neg hab.symm, Vr, Om.f, Om.cell]
        ring
    _ ≤ ∑ x, ((sc.cellLaw pa.k).E fun c => ind (x ∈ sc.V r f c.1 f)) * (1 / (pa.t + 1)) := by
        rw [Law.E_sum]
        refine sum_le_sum fun x _ => ?_
        rw [pi_E_prod (fun _ => sc.cellLaw pa.k) (g x), Fintype.prod_sum_type,
          two _ fun z h1 h2 => by simp [g, h1, h2]]
        simp only [g, if_true, if_neg hab.symm, ind_not, Law.E_sub, Law.E_const, prod_const,
          card_univ, Fintype.card_fin]
        rw [mul_comm, mul_assoc]
        exact mul_le_mul_of_nonneg_left (a_pow_le (Law.E_nonneg _ fun _ => ind_nonneg _)
          (Law.E_le _ fun _ => ind_le_one _) _) (Law.E_nonneg _ fun _ => ind_nonneg _)
    _ ≤ _ := by
        rw [← sum_mul, ← Law.E_sum, mul_one_div]
        refine div_le_div_of_nonneg_right (Law.E_le _ fun c => ?_) (by positivity)
        rw [sum_ind_mem]; exact_mod_cast sc.V_card h.bd ..
end Scheme
end PlainSigFloors
