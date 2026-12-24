import RedrawFloors.MarkedRunEvent
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors
variable {X Y M R0 R SK PK S : Type}
variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]
lemma imp_exists' (μ : X → Law Y) {γ : ℝ} (hγ : 0 < γ) (V : Finset X) (acc : (X → Y) → Prop)
    (hacc : ∀ f g, (∀ x ∈ V, g x = f x) → acc f → acc g) : ∃ A I, Imp μ γ V acc A I ∧ (∀ g, A g → acc g) ∧
      ∀ s : ℕ, (Law.pi μ).E (fun g => ind (A g ∧ s < (I g).card)) ≤ (2 : ℝ) ^ (-(γ * (s + 1))) := by
  obtain ⟨B, I, hp, ha, hb, hm⟩ := moment_bound V Y (fun i => μ i)
    (univ.filter fun y => 0 < ∏ i : V, (μ i).p (y i) ∧ ∃ g, acc g ∧ ∀ i : V, g i = y i) γ
    (fun y hy => (mem_filter.1 hy).2.1) hγ
  set Acc := univ.filter fun y : V → Y =>
    0 < ∏ i : V, (μ i).p (y i) ∧ ∃ g, acc g ∧ ∀ i : V, g i = y i with hAcc
  refine ⟨fun g => (fun i : V => g i) ∈ Acc,
    fun g => (I fun i : V => g i).map (Function.Embedding.subtype _), ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro f g h
    have : (fun i : V => g i) = fun i : V => f i := funext fun i => h i i.2
    simp only [this, and_self]
  · intro g x hx
    obtain ⟨i, -, rfl⟩ := mem_map.1 hx
    exact i.2
  · intro g h1 h2
    refine mem_filter.2 ⟨mem_univ _, prod_pos fun i _ => lt_of_le_of_ne ((μ i).nonneg _)
      (prod_ne_zero_iff.1 h2 i (mem_univ _)).symm, g, h1, fun _ => rfl⟩
  · intro a h0 h1
    simp only [card_map]
    rw [marg_sub μ V fun y => ind (y ∈ Acc) * a ^ (I y).card]
    exact hm a h0 h1
  · intro g hg m h1
    have := hb _ hg m h1
    rw [Fintype.card_coe] at this
    refine this.trans (piE_mono _ fun w => ind_mono fun ⟨c, hc⟩ => ⟨c, fun f2 a1 a2 => ?_⟩)
    obtain ⟨-, g', b1, b2⟩ := (mem_filter.1 (hp.sub _ hg hc)).2
    refine hacc g' f2 (fun x hx => ?_) b1
    rw [b2 ⟨x, hx⟩]
    unfold patch
    split_ifs with hi
    · exact a1 x (mem_map.2 ⟨_, hi, rfl⟩)
    · refine a2 ⟨x, hx⟩ fun h => hi ?_
      obtain ⟨i, h1, h2⟩ := mem_map.1 h
      have : i = ⟨x, hx⟩ := Subtype.ext h2
      exact this ▸ h1
  · intro g hg
    obtain ⟨-, g', b1, b2⟩ := (mem_filter.1 hg).2
    exact hacc g' g (fun x hx => (b2 ⟨x, hx⟩).symm) b1
  · intro s
    simp only [card_map]
    rw [marg_sub μ V fun y => ind (y ∈ Acc ∧ s < (I y).card)]
    exact (ha s).le

namespace Scheme
variable (sc : Scheme X Y M R0 R SK PK S)

lemma off_D0 (r0 : R0) (Φ : PK → (X → Option Y) → (X → Y) → ℝ) {b : ℝ}
    (h : ∀ k c g g', (∀ x, c x = none → g' x = g x) → Φ k c g' = Φ k c g)
    (hb : ∀ k c, (Law.pi sc.μ).E (Φ k c) ≤ b) :
    ((Law.pi sc.μ).E fun f => Φ (sc.pk r0 f) (restr (sc.D r0 f []) f) f) ≤ b := by
  rw [pi_stop sc.μ (fun f => sc.D r0 f []) (sc.D_hist r0 [])]
  refine Law.E_le _ fun f => le_trans (Law.E_mono _ fun f' => le_of_eq ?_)
    (hb (sc.pk r0 f) (restr (sc.D r0 f []) f))
  set g := fun x => if x ∈ sc.D r0 f [] then f x else f' x with hg
  have H : ∀ x ∈ sc.D r0 f [], g x = f x := fun x hx => if_pos hx
  have h0 := congrArg Prod.fst (sc.gen_hist r0 _ f g H)
  have h1 : sc.D r0 g [] = sc.D r0 f [] := sc.D_hist r0 [] f g H
  have h2 : restr (sc.D r0 f []) g = restr (sc.D r0 f []) f := by
    funext x; unfold restr; split_ifs with hx
    · rw [H x hx]
    · rfl
  simp only at h0
  rw [pk, h0, h1, h2]
  exact h _ _ _ _ fun x hx => if_neg fun hx' => by simp [restr, hx'] at hx

lemma det_mark [Fintype S] {Q0 qS v : ℕ} (hb : sc.Bounds Q0 qS v) (hdq : sc.DetQuery) {γ : ℝ}
    (hγ : 0 < γ) (s' : ℕ) : ∃ ms : MS X Y M R0 R SK PK S, ms.toScheme = sc ∧
      (∀ n : ℕ, 1 ≤ n → ms.Fins False (v * n + v) (1 - v * (2 : ℝ) ^ γ / n)) ∧
      ms.Bounds Q0 qS (min v s') ∧ ms.alpha ≤ sc.alpha ∧
      sc.alpha - Fintype.card S * (2 : ℝ) ^ (-(γ * (s' + 1))) ≤ ms.alpha ∧
      (v ≤ s' → sc.alpha ≤ ms.alpha) ∧
      ∀ r0 m s, ((Law.pi sc.μ).E fun f => ind (ms.Am r0 f m s f) *
        ((2 : ℝ) ^ (γ - 1)) ^ (ms.Vm r0 f m s f \ sc.D r0 f []).card) ≤ 2 := by
  obtain ⟨f0⟩ := (Law.pi sc.μ).nonempty
  set Vc : PK → M → S → Finset X := fun k m s => ((sc.Ver k m s).calls f0).toFinset
  have hV : ∀ k m s f, ((sc.Ver k m s).calls f).toFinset = Vc k m s := fun k m s f => hdq k m s f f0
  have hacc : ∀ k m s f g, (∀ x ∈ Vc k m s, g x = f x) → (sc.Ver k m s).run f = true →
      (sc.Ver k m s).run g = true := fun k m s f g h h1 =>
    ((sc.Ver k m s).congr fun x hx => h x (hV k m s f ▸ List.mem_toFinset.2 hx)).1.trans h1
  choose A I hI hA hT using fun k (c : X → Option Y) m s => imp_exists' sc.μ hγ
    ((Vc k m s).filter fun x => c x = none) (fun f => (sc.Ver k m s).run (over c f) = true)
    fun f g h => hacc k m s _ _ fun x hx => by
      cases hc : c x with
      | none => simp [over, hc, h x (mem_filter.2 ⟨hx, hc⟩)]
      | some y => simp [over, hc]
  have hIv : ∀ k c m s g, (I k c m s g).card ≤ v := fun k c m s g =>
    (card_le_card (((hI k c m s).sub g).trans (filter_subset _ _))).trans (sc.Vc_card hb hV k m s)
  let c0 : R0 → (X → Y) → X → Option Y := fun r0 f => restr (sc.D r0 f []) f
  have hov : ∀ r0 f g, (∀ x ∈ sc.D r0 f [], g x = f x) → over (c0 r0 f) g = g := fun r0 f g h => by
    rw [over_restr]; funext x; split_ifs with hx
    · exact (h x hx).symm
    · rfl
  let Am : R0 → (X → Y) → M → S → (X → Y) → Prop := fun r0 f m s g =>
    A (sc.pk r0 f) (c0 r0 f) m s g ∧ (I (sc.pk r0 f) (c0 r0 f) m s g).card ≤ s'
  let Vm : R0 → (X → Y) → M → S → (X → Y) → Finset X := fun r0 f m s g =>
    if Am r0 f m s g then (Vc (sc.pk r0 f) m s ∩ sc.D r0 f []) ∪ I (sc.pk r0 f) (c0 r0 f) m s g else ∅
  have hVm : ∀ r0 f m s g, Am r0 f m s g →
      Vm r0 f m s g \ sc.D r0 f [] = I (sc.pk r0 f) (c0 r0 f) m s g := fun r0 f m s g h => by
    ext x
    have : x ∈ I (sc.pk r0 f) (c0 r0 f) m s g → x ∉ sc.D r0 f [] := fun h1 h2 => by
      simpa [c0, restr, h2] using (mem_filter.1 ((hI _ _ _ _).sub g h1)).2
    simp only [Vm, if_pos h, mem_sdiff, mem_union, mem_inter]; tauto
  have dep : ∀ k c m s g g', (∀ x, c x = none → g' x = g x) →
      A k c m s g' = A k c m s g ∧ I k c m s g' = I k c m s g := fun k c m s g g' h =>
    (hI k c m s).dep g g' fun x hx => h x (mem_filter.1 hx).2
  have low : ∀ b : ℝ, (∀ k c m s, ((Law.pi sc.μ).E fun g =>
        ind (A k c m s g ∧ s' < (I k c m s g).card)) ≤ b) →
      sc.alpha - Fintype.card S * b ≤
        sc.EW fun r0 f => sc.rho.E fun ρ => ind (Am r0 f ρ.1 (sc.sg r0 f ρ f) f) := by
    intro b hb'
    unfold alpha EW
    rw [← sc.coin0.E_const (_ * b), ← Law.E_sub]
    refine Law.E_mono _ fun r0 => ?_
    rw [Law.E_comm, Law.E_comm (Law.pi sc.μ), ← sc.rho.E_const (_ * b), ← Law.E_sub]
    refine Law.E_mono _ fun ρ => ?_
    have h1 : ∑ s : S, ((Law.pi sc.μ).E fun f => ind (A (sc.pk r0 f) (c0 r0 f) ρ.1 s f ∧
        s' < (I (sc.pk r0 f) (c0 r0 f) ρ.1 s f).card)) ≤ Fintype.card S * b := by
      refine (sum_le_card_nsmul _ _ b fun s _ => sc.off_D0 r0
        (fun k c g => ind (A k c ρ.1 s g ∧ s' < (I k c ρ.1 s g).card))
        (fun k c g g' h => by simp only [dep k c _ _ g g' h]) fun k c => hb' k c _ _).trans ?_
      simp
    rw [sub_le_iff_le_add]
    refine le_trans ?_ (add_le_add_right h1 _)
    rw [← Law.E_sum, ← Law.E_add]
    refine sum_le_sum fun f _ => ?_
    by_cases hf : (Law.pi sc.μ).p f = 0
    · simp [hf]
    refine mul_le_mul_of_nonneg_left ?_ ((Law.pi sc.μ).nonneg f)
    have h2 := single_le_sum (f := fun s => ind (A (sc.pk r0 f) (c0 r0 f) ρ.1 s f ∧
        s' < (I (sc.pk r0 f) (c0 r0 f) ρ.1 s f).card)) (fun _ _ => ind_nonneg _)
        (mem_univ (sc.sg r0 f ρ f))
    refine le_trans ?_ (add_le_add_right h2 _)
    by_cases ha : sc.Acc r0 f ρ f
    · have h3 : A (sc.pk r0 f) (c0 r0 f) ρ.1 (sc.sg r0 f ρ f) f :=
        (hI _ _ _ _).ae f (by rw [hov r0 f f fun _ _ => rfl]; exact ha) hf
      simp only [Am, h3, true_and, ← not_le, ind_not]
      linarith [ind_le_one (sc.Acc r0 f ρ f)]
    · beta_reduce; rw [ind_neg ha]; exact add_nonneg (ind_nonneg _) (ind_nonneg _)
  refine ⟨⟨sc, Am, Vm, fun r0 f g H => ?_, fun r0 f m s g g' h => ?_, fun r0 f m s g => ?_⟩, rfl,
    fun n hn r0 f m s g ms h1 h2 hm => ?_, ⟨⟨v, hb⟩, fun r0 f ρ => ?_⟩, ?_, low _ fun k c m s => hT k c m s s',
    fun h => ?_, fun r0 m s => ?_⟩
  · have h0 := congrArg Prod.fst (sc.gen_hist r0 _ f g H)
    have h1 : sc.D r0 g [] = sc.D r0 f [] := sc.D_hist r0 [] f g H
    have h2 : c0 r0 g = c0 r0 f := by
      funext x; simp only [c0, restr, h1]; split_ifs with hx
      · rw [H x hx]
      · rfl
    have h3 : sc.pk r0 g = sc.pk r0 f := congrArg Prod.snd h0
    have h4 : Am r0 g = Am r0 f := by simp only [Am, h2, h3]
    simp only [Vm, h1, h2, h3, h4]
  · have := (hI (sc.pk r0 f) (c0 r0 f) m s).dep g g' fun x hx =>
      h x (List.mem_toFinset.1 (hV _ m s g ▸ (mem_filter.1 hx).1))
    have h4 : Am r0 f m s g' = Am r0 f m s g := by simp only [Am, this]
    exact ⟨h4, by simp only [Vm, h4, this]⟩
  · rw [hV]; simp only [Vm]; split_ifs
    · exact union_subset inter_subset_left (((hI _ _ _ _).sub g).trans (filter_subset _ _))
    · exact empty_subset _
  · have hc : ((Vc (sc.pk r0 f) m s).filter fun x => c0 r0 f x = none).card ≤ v :=
      (card_le_card (filter_subset _ _)).trans (sc.Vc_card hb hV _ m s)
    have h2' : Am r0 f m s g := h2
    refine (sc.can_finish (hI _ _ m s) h2.1 hn s hm hc).mono le_rfl ?_ fun f2 h3 => ?_
    · have : (((Vc (sc.pk r0 f) m s).filter fun x => c0 r0 f x = none).card : ℝ) ≤ v := by
        exact_mod_cast hc
      gcongr
    · simp only [Vm, if_pos h2'] at h3
      refine ⟨fun x hx => h3 x (mem_union_right _ hx), fun f3 h4 => hacc _ _ _ _ _ fun x hx => ?_⟩
      rw [over_restr]
      beta_reduce
      split_ifs with hD
      · rw [h4 x fun h => by simpa [c0, restr, hD] using (mem_filter.1 h).2,
          h3 x (mem_union_left _ (mem_inter.2 ⟨hx, hD⟩)), h1 x hD]
      · rfl
  · show (Vm r0 f ρ.1 (sc.sg r0 f ρ f) f \ sc.D r0 f []).card ≤ _
    by_cases h : Am r0 f ρ.1 (sc.sg r0 f ρ f) f
    · rw [hVm _ _ _ _ _ h]; exact le_min (hIv ..) h.2
    · simp [Vm, h]
  · refine sc.EW_mono fun r0 f => Law.E_mono _ fun ρ => ind_mono fun h => ?_
    have := hA _ _ _ _ _ h.1
    rwa [hov r0 f f fun _ _ => rfl] at this
  · have := low 0 fun k c m s => Law.E_le _ fun g => (ind_neg fun H => by
      have := hIv k c m s g; omega).le
    rw [mul_zero, sub_zero] at this; exact this
  · refine le_trans (Law.E_mono _ fun f => ?_) (sc.off_D0 r0
      (fun k c g => ind (A k c m s g) * ((2 : ℝ) ^ (γ - 1)) ^ (I k c m s g).card)
      (fun k c g g' h => by simp only [dep k c _ _ g g' h])
      fun k c => (hI k c m s).mom _ (by positivity) le_rfl)
    show ind (Am r0 f m s f) * _ ^ (Vm r0 f m s f \ _).card ≤ _
    by_cases h : Am r0 f m s f
    · rw [hVm _ _ _ _ _ h, ind_pos h, ind_pos h.1]
    · rw [ind_neg h, zero_mul]; exact mul_nonneg (ind_nonneg _) (by positivity)

theorem coinless_floor [Fintype S] : sc.CoinlessFloor := by
  intro Q0 qS v J t0 s q l γ d1 η δ hb hdq hv hqS hvq hl hS d0 d11 hη hη1 hδ hδ1 hγ hs hJ ht hQ
    h1 h2 h3 hM
  set s' := ⌈(l + 1 + Real.logb 2 (1 / d1)) / γ⌉₊ with hs'
  obtain ⟨ms, rfl, f1, f2, -, f4, -, -⟩ := sc.det_mark hb hdq hγ s'
  rw [← hs] at f2
  have lg : 0 ≤ Real.logb 2 (1 / d1) := Real.logb_nonneg (by norm_num) (one_le_one_div d0 d11)
  have s1 : 1 ≤ s := hs ▸ le_min hv (Nat.ceil_pos.2 (by positivity))
  have sv : (s : ℝ) ≤ v := by exact_mod_cast hs ▸ min_le_left _ _
  have s0 : (0 : ℝ) < s := by exact_mod_cast s1
  have J0 : (0 : ℝ) < J := by exact_mod_cast hJ
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hev := ms.no_rewind_floor_event_eta Q0 qS s J t0 q η δ f2 s1 hqS (sv.trans hvq) hη hη1 hδ hJ ht hQ h1 h2 (by
    rw [div_le_iff₀ (by positivity)] at h3
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith)
  have hε : 0 < epsA η q s J := by unfold epsA; positivity
  set ε := epsA η q s J
  set K := ⌈2 * Real.log (1 / δ) / ε⌉₊
  set G := (2 : ℝ) ^ γ
  have G0 : 0 < G := by positivity
  set n := ⌊v * G / δ⌋₊ + 1 with hn
  have n1 : (n : ℝ) ≤ v * G / δ + 1 := by
    rw [hn]; push_cast; linarith [Nat.floor_le (show 0 ≤ v * G / δ by positivity)]
  have n2 : v * G / n ≤ δ := by
    have := Nat.lt_floor_add_one (v * G / δ)
    rw [div_lt_iff₀ hδ] at this
    rw [div_le_iff₀ (by positivity), hn]; push_cast; linarith
  have k1 : 2 * Real.log (1 / δ) / ε ≤ K := Nat.le_ceil _
  rw [div_le_iff₀ hε, one_div, Real.log_inv] at k1
  have k2 : Real.exp (-(K * ε / 2)) ≤ δ := by rw [← Real.le_log_iff_exp_le hδ]; linarith
  have hd : Fintype.card S * (2 : ℝ) ^ (-(γ * (s' + 1))) ≤ d1 := by
    have e1 : (l + 1 + Real.logb 2 (1 / d1)) / γ ≤ s' := Nat.le_ceil _
    rw [div_le_iff₀ hγ, one_div, Real.logb_inv] at e1
    refine (mul_le_mul_of_nonneg_right hS (by positivity)).trans ?_
    rw [← Real.rpow_add (by norm_num)]
    refine le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (z := Real.logb 2 d1) (by linarith))
      (Real.rpow_logb (by norm_num) (by norm_num) d0).le
  have hg : ms.alpha - η ≤ ms.prGood η := by
    have : ms.alpha ≤ ms.EW fun r f => ind (η ≤ ms.alphaW r f) + η := ms.EW_mono fun r f => by
      have a1 : ms.alphaW r f ≤ 1 := Law.E_le _ fun _ => ind_le_one _
      show ms.alphaW r f ≤ _
      by_cases h : η ≤ ms.alphaW r f
      · rw [ind_pos h]; linarith
      · rw [ind_neg h]; linarith [not_le.1 h]
    simp only [EW, Law.E_add, Law.E_const] at this
    simp only [MS.prGood, EW]; linarith
  refine ms.forges_of_can hb False (K * (qS + v) + (v * n + v)) ((1 - δ) * (1 - δ)) le_rfl ?_ ?_
  · have := mul_le_mul_of_nonneg_left n1 (show (0 : ℝ) ≤ v by positivity)
    push_cast; linarith
  · have e1 : ms.prEv ε (t0 * 2 ^ J) ≤ ms.EE (t0 * 2 ^ J) fun r0 f l =>
        ind (ms.CanS False (K * (qS + v) + (v * n + v)) ((1 - δ) * (1 - δ)) r0 f l) := by
      refine ms.EE_mono (G := fun r f l => ind (ms.Ev ε r f l)) fun r f l hl =>
        ind_mono fun ⟨l', ⟨u, hu⟩, _, h⟩ => ?_
      have W0 : 0 ≤ 1 - v * G / n := by linarith
      refine (ms.can_tries hb W0 (ε := ε) ?_ (h.trans (le_trans ?_ (ms.tryQ_ge (f1 n (by omega)) r f l'
        (ms.D r f l' \ ms.Seen r f l)))) K).mono le_rfl
        (mul_le_mul (by linarith) (by linarith) (by linarith) W0) fun g hg x y hx hB => ?_
      · have hc : (0 : ℝ) < Fintype.card M := by exact_mod_cast Fintype.card_pos
        rw [List.length_map, hl, div_le_iff₀ hc]
        rw [div_le_iff₀ hε] at hM
        linarith
      · refine Law.E_mono _ fun ρ => Law.E_mono _ fun f' => ind_mono fun H =>
          ⟨H.1, disjoint_left.2 fun x a b => ?_⟩
        obtain ⟨b1, b2⟩ := mem_sdiff.1 b
        exact b2 (H.2 (mem_inter.2 ⟨a, mem_sdiff.2 ⟨b1, fun c => b2 (hu ▸ ms.Seen_sub r f l' u c)⟩⟩))
      · obtain ⟨a, rfl⟩ := restr_real hx
        exact hg x (by simpa [a] using hB)
    have e2 : (ms.EE (t0 * 2 ^ J) fun r0 f l =>
        ind (ms.CanS False (K * (qS + v) + (v * n + v)) ((1 - δ) * (1 - δ)) r0 f l)) ≤ 1 := by
      refine le_trans (ms.EE_mono fun _ _ _ _ => ind_le_one _) (ms.EE_const _ 1).le
    nlinarith [mul_nonneg (mul_nonneg hδ.le (show 0 ≤ 2 - δ by linarith)) (sub_nonneg.2 e2),
      mul_self_nonneg δ]
end Scheme
end PlainSigFloors
#print axioms PlainSigFloors.Scheme.coinless_floor
#print axioms PlainSigFloors.Scheme.coinTransfer
