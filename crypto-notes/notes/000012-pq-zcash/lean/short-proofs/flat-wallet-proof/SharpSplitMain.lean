import Support.SeededPinTheorem
import Support.GoodSetReduction

/-! The sharper bound from a bound sp on Pr Sp(T,ρ). -/
open Polynomial Finset Module
namespace SampledLists
open PinProtocolCounts
open UniformProbability (Pr Pr_mono Pr_false Pr_nonneg)

/-- ρ uses the split term on κ + mq ρ points -/
def SplitAt (κ a : ℕ) (mq : ℕ → ℕ) (ρ : ℕ) : Prop := ρ + 2 ≤ mq ρ ∧ κ + mq ρ ≤ a
instance (κ a mq ρ) : Decidable (SplitAt κ a mq ρ) := by unfold SplitAt; infer_instance
def sz (κ a : ℕ) (mq : ℕ → ℕ) (ρ : ℕ) : ℕ := if SplitAt κ a mq ρ then κ + mq ρ else κ + ρ
def cnt (κ a : ℕ) (mq : ℕ → ℕ) (ρ : ℕ) : ℕ :=
  if SplitAt κ a mq ρ then (a - ρ - 2).choose (a - κ - mq ρ) else (a - ρ).choose κ
def bd (q n κ a : ℕ) (Em : ℕ → ℚ → ℚ) (mq : ℕ → ℕ) (sp : ℕ → ℚ) (ρ : ℕ) : ℚ :=
  if SplitAt κ a mq ρ then sp ρ else n.choose 2 * ((q : ℚ) ^ (2 * ρ) * Em ρ 0)
def splS2 (q n κ a t0 : ℕ) (Q : ℚ) (Em : ℕ → ℚ → ℚ) (mq : ℕ → ℕ) (sp : ℕ → ℚ) : ℚ :=
  ∑ ρ ∈ (range t0).filter fun ρ => κ + ρ + 2 ≤ a, (n.choose (sz κ a mq ρ) : ℚ) *
    (1 / (cnt κ a mq ρ : ℚ) * (1 / Q ^ ρ) * bd q n κ a Em mq sp ρ)
def epsPin2 (q n κ a t0 : ℕ) (Q : ℚ) (La w : ℕ → ℕ → ℚ) (om e0 : ℚ) (Em : ℕ → ℚ → ℚ) (mu al : ℚ)
    (mq : ℕ → ℕ) (sp : ℕ → ℚ) : ℚ :=
  e0 + (pairS κ t0 La w om Em / mu ^ 2 + splS2 q n κ a t0 Q Em mq sp / al)

open Classical in
lemma many2 {β : Type} (S U : Finset β) (P : β → Prop) {c : ℕ} (h0 : 0 < c) (h : c ≤ U.card)
    (hP : ∀ T ∈ U, T ∈ S ∧ P T) : (1 : ℚ) ≤ ∑ T ∈ S, if P T then 1 / (c : ℚ) else 0 := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one_div, le_div_iff₀ (by positivity), one_mul]
  exact_mod_cast h.trans (card_le_card fun T h => mem_filter.2 (hP T h))

variable {F ι R J K : Type} [Field F] [Fintype F] [Fintype ι] [DecidableEq ι] [Fintype R] [Fintype J]
  [Field K] [Algebra F K] (x : ι → F) (v : ι → R → F) (κ a t0 : ℕ)
  {Ω : Type} [Fintype Ω] (ξ : Ω → J → K) (φ : Ω → J → R → K)

lemma Pr_OneU {A G : Type} [AddCommGroup A] [Module F A] [Finite A] [AddCommGroup G] [Module F G]
    [Fintype G] (W : ι → A) (S : Finset ι) (u : ℕ) :
    Pr (fun γ : A →ₗ[F] G => ∃ U : Finset ι, u ≤ U.card ∧ U.card < t0 ∧ KR x κ W (S ∪ U) U.card γ) ≤
      wt (Fintype.card ι) (Fintype.card G) t0 0 u := by
  refine (union ((Ico u t0).sigma fun u => powersetCard u (univ : Finset ι))
    (fun j => KR x κ W (S ∪ j.2) j.1) _ (fun j _ => Pr_KR x κ W _ _) _ ?_).trans (le_of_eq ?_)
  · rintro γ ⟨U, h1, h2, h3⟩
    exact ⟨⟨U.card, U⟩, by simp [h1, h2], h3⟩
  · rw [sum_sigma, wt, Nat.sub_zero]
    refine sum_congr rfl fun u _ => ?_
    simp only [sum_const, card_powersetCard, card_univ, nsmul_eq_mul, zero_add, mul_one_div]

set_option maxHeartbeats 400000 in
/-- **Seeded deep pin.** -/
theorem seeded_deep_pin_u (u1 : ℕ) (G : Type) [AddCommGroup G] [Module F G] [Fintype G] [Finite K]
    {D D' δm : ℕ} (σ0 : ℕ) {e0 mu al om : ℚ} {Em : ℕ → ℚ → ℚ} {La ww : ℕ → ℕ → ℚ}
    (H : SGen F ξ φ D δm e0 Em) (hδ : κ + 2 * t0 ≤ δm + 2) (hD : 2 ≤ D) (hD' : 2 ≤ D')
    (ha : κ + t0 ≤ a) (hLa : ClassBound x v κ a t0 La) (hmu : 0 < mu) (hal : 0 < al)
    (hw : Wts (Fintype.card ι) t0 D (Fintype.card G) mu ww om) (mq : ℕ → ℕ) {sp : ℕ → ℚ} (sp0 : ∀ ρ, 0 ≤ sp ρ)
    (hS : ∀ ρ < t0, SplitAt κ a mq ρ → ∀ T : Finset ι, Tr x T → T.card = κ + mq ρ →
      Pr (fun ω => SpT x v κ T (mq ρ) ρ (ξ ω) (φ ω)) ≤ sp ρ) :
    PinOKu u1 G ξ φ x v κ a D' σ0
      (epsPin2 (Fintype.card F) (Fintype.card ι) κ a t0 (Fintype.card G) La ww om e0 Em mu al mq sp)
      (epsProj (Fintype.card ι) κ a t0 D' σ0 (Fintype.card G) mu al +
        wt (Fintype.card ι) (Fintype.card G) t0 0 (u1 + 1)) := by
  classical
  have hQ : (1 : ℚ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos
  set Cd := Cand x v κ a t0
  have mC : ∀ π, π ∈ Cd ↔ _ := fun π => mem_Cand x v κ a t0 (π := π)
  have om0 : 0 ≤ om := le_trans (by positivity) hw.lo
  have om1 := hw.hi
  have wp := hw.pos
  let w : PG F R → ℚ := fun π => ww (nrm κ π) (uu x v a π)
  have w1 : ∀ π, 0 ≤ w π := fun π => wp _ _
  let JS := ((range t0).filter fun ρ => κ + ρ + 2 ≤ a).sigma fun ρ =>
    powersetCard (sz κ a mq ρ) (univ : Finset ι)
  let Ev : ℕ → Finset ι → Ω → Prop := fun ρ T ω =>
    if SplitAt κ a mq ρ then Tr x T ∧ SpT x v κ T (mq ρ) ρ (ξ ω) (φ ω) else Spl x v κ ξ φ T ω
  refine ⟨fun ω => ¬ Sep F (ξ ω) D ∨
    (mu ^ 2 ≤ ∑ π ∈ Cd, ∑ π' ∈ Cd.erase π, w π * w π' * om ^ miss (ξ ω) (φ ω) (cross π π')) ∨
    (al ≤ ∑ j ∈ JS, if Ev j.1 j.2 ω then
      1 / (cnt κ a mq j.1 : ℚ) * (1 / (Fintype.card G : ℚ) ^ j.1) else 0),
    Pr_or H.sep (Pr_or ?_ ?_), fun ω hω y0 => ?_⟩
  · refine (markovE _ (fun ω => sum_nonneg fun π _ => sum_nonneg fun π' _ =>
      mul_nonneg (mul_nonneg (w1 _) (w1 _)) (by positivity)) (by positivity)).trans ?_
    gcongr
    have La0 : ∀ c ∈ cls t0, 0 ≤ La c.1 c.2 := fun c hc => by
      simpa using hLa _ _ (mem_filter.1 hc).2 ∅ (by simp)
    refine le_trans ?_ (cand_sum x v κ a t0 hLa (fun σ u => ∑ c' ∈ cls t0, La c'.1 c'.2 *
      (ww σ u * ww c'.1 c'.2 * Em (κ + σ + c'.1) om)) fun σ u => sum_nonneg fun c hc =>
        mul_nonneg (La0 c hc) (mul_nonneg (mul_nonneg (wp _ _) (wp _ _)) (H.pos _ _ om0)))
    rw [Ex_sum]
    refine sum_le_sum fun π hπ => ?_
    refine le_trans ?_ (cand_sum x v κ a t0 hLa (fun σ u =>
      w π * ww σ u * Em (κ + nrm κ π + σ) om) fun σ u =>
        mul_nonneg (mul_nonneg (wp _ _) (wp _ _)) (H.pos _ _ om0))
    rw [Ex_sum]
    refine le_trans (sum_le_sum fun π' hπ' => ?_) (sum_le_sum_of_subset_of_nonneg (erase_subset π Cd)
      fun π' _ _ => mul_nonneg (mul_nonneg (wp _ _) (wp _ _)) (H.pos _ _ om0))
    rw [Ex_mul]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (w1 _) (w1 _))
    obtain ⟨e, h'⟩ := mem_erase.1 hπ'
    rw [mC] at hπ h'
    exact H.mom _ (by omega) _ (fun c => e (red_eq hπ.1 h'.1 c).symm) (cross_deg2 κ le_rfl le_rfl) om
      om0 om1
  · refine (markov JS (fun j => 1 / (cnt κ a mq j.1 : ℚ) * (1 / (Fintype.card G : ℚ) ^ j.1))
      (fun _ _ => by positivity)
      (fun j ω => Ev j.1 j.2 ω) hal _ fun ω h => by convert h).trans ?_
    refine div_le_div_of_nonneg_right ?_ hal.le
    rw [sum_sigma, splS2]
    refine sum_le_sum fun ρ hρ => (sum_le_card_nsmul _ _ (1 / (cnt κ a mq ρ : ℚ) *
      (1 / (Fintype.card G : ℚ) ^ ρ) * bd (Fintype.card F) (Fintype.card ι) κ a Em mq sp ρ)
      fun S hS' => mul_le_mul_of_nonneg_left ?_ (by positivity)).trans (le_of_eq ?_)
    · have hρ := mem_range.1 (mem_filter.1 hρ).1
      have hc := (mem_powersetCard.1 hS').2
      simp only [Ev, bd, sz] at hc ⊢
      by_cases hn : SplitAt κ a mq ρ
      · simp only [hn, ite_true] at hc ⊢
        by_cases ht : Tr x S
        · exact (Pr_mono fun _ e => e.2).trans (hS ρ hρ hn S ht hc)
        · rw [Pr_false fun _ e => ht e.1]; exact sp0 ρ
      · simp only [hn, ite_false] at hc ⊢
        exact Pr_Spl x v κ ξ φ H (ρ := ρ) (by omega) hc
    rw [card_powersetCard, card_univ, nsmul_eq_mul]
  rw [not_or, not_or, not_le, not_le, not_not] at hω
  obtain ⟨b1, b2, b3⟩ := hω
  let JJ : PG F R → ℕ := fun π => (univ.filter fun j => ¬ Fit (ξ ω j) (φ ω j) (y0 j) π).card
  have : Nonempty (PG F R) := ⟨(1, 0)⟩
  obtain ⟨π1, h1⟩ := rest_sum Cd (fun π => w π * om ^ JJ π) hmu
    (fun π => mul_nonneg (w1 _) (by positivity)) (lt_of_le_of_lt (sum_le_sum fun π _ => sum_le_sum
      fun π' _ => by
        rw [mul_mul_mul_comm, ← pow_add]
        refine mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one om0 om1 ?_) (mul_nonneg (w1 _) (w1 _))
        refine le_trans (card_le_card fun j hj => ?_) (card_union_le _ _)
        by_contra hn
        simp only [mem_union, mem_filter, mem_univ, true_and, not_or, not_not] at hn
        exact UniformProbability.mf hj (fit_col hn.1 hn.2)) b2)
  obtain ⟨π0, r0, n0, u0⟩ : ∃ π0 : PG F R, Red π0 ∧ nrm κ π0 ≤ σ0 ∧
      (Red π1 → nrm κ π1 ≤ σ0 → π1 = π0) := by
    by_cases h : Red π1 ∧ nrm κ π1 ≤ σ0
    · exact ⟨π1, h.1, h.2, fun _ _ => rfl⟩
    · exact ⟨(1, 0), ⟨monic_one, 1, 0, by simp⟩, nrm_le'.2 (by simp), fun c1 c2 => absurd ⟨c1, c2⟩ h⟩
  refine ⟨π0, r0, n0, fun B M _ _ _ _ _ _ θ ψ y mk hθ => ?_⟩
  have : Module.Finite F ((J → K) × B) := Module.Finite.of_finite
  have : Module.Finite F M := Module.Finite.of_finite
  set W := Wk x v (ξ ω) (φ ω) y0 θ ψ y mk with hW
  have e1 := (markov (powersetCard (κ + t0) (univ : Finset ι)) (fun _ => 1 / ((a - t0).choose κ : ℚ))
    (fun _ _ => by positivity) (fun T => KR (G := G) x κ W T t0) one_pos _ fun _ h => h).trans
    (show _ ≤ ((Fintype.card ι).choose (κ + t0) : ℚ) / (Fintype.card G : ℚ) ^ t0 / (a - t0).choose κ by
      rw [div_one]
      refine (sum_le_card_nsmul _ _ _ fun S _ => mul_le_mul_of_nonneg_left (Pr_KR x κ W S t0)
        (by positivity)).trans (le_of_eq ?_)
      rw [card_powersetCard, card_univ, nsmul_eq_mul]; ring)
  have e2 := (markov JS (fun j => 1 / (cnt κ a mq j.1 : ℚ)) (fun _ _ => by positivity)
    (fun j γ => Ev j.1 j.2 ω ∧ KR (G := G) x κ W j.2 j.1 γ) one_pos _ fun _ h => h).trans
    (show _ ≤ al by
      rw [div_one]
      refine (sum_le_sum fun j _ => ?_).trans b3.le
      split_ifs with h
      · exact mul_le_mul_of_nonneg_left ((Pr_mono fun _ e => e.2).trans (Pr_KR x κ W _ _))
          (by positivity)
      · rw [Pr_false fun _ e => h e.1, mul_zero])
  have e3 := (union (Cd.erase π1) (fun π => One (G := G) x v κ a t0 W π (D * JJ π))
    (fun π => w π * om ^ JJ π) (fun π hπ => (Pr_One x v κ a t0 W π _).trans (by
      have k := (single_le_sum (f := fun π => w π * om ^ JJ π)
        (fun π _ => mul_nonneg (w1 _) (by positivity)) hπ).trans_lt h1
      generalize JJ π = j at k ⊢
      rw [pow_mul, ← mul_one_div, ← one_div_pow]
      rcases j with _ | j
      · rw [pow_zero, mul_one] at k
        simpa using (hw.zero _ _).resolve_right (not_le.2 k)
      · rw [pow_succ', pow_succ', ← mul_assoc, ← mul_assoc]
        exact mul_le_mul (hw.one _ _) (pow_le_pow_left₀ (by positivity) hw.lo _) (by positivity)
          (mul_nonneg (w1 _) om0))) _ fun _ h => h).trans h1.le
  have e4 := (Pr_One (G := G) x v κ a t0 W π1 (min (σ0 + 1) D' - nrm κ π1)).trans
    (wt_shift _ hQ _ _ _ _)
  refine le_trans (Pr_mono ?_) (Pr_or (Pr_or e1 (Pr_or e2 (Pr_or e3 e4)))
    (Pr_OneU x κ t0 W (Ag x v π1) (u1 + 1)))
  rintro γ ⟨z, E, hE, rfl, chk, hn⟩
  refine or_iff_not_imp_right.2 fun h5 => ?_
  have kl := chk_kill chk
  have kr : ∀ ρ, ∀ T ⊆ E, ρ ≤ finrank F (I x κ W T) → KR x κ W T ρ γ := fun ρ T h1 h2 =>
    ⟨h2, fun b hb => kl b (I_mono' x κ W h1 hb)⟩
  by_cases hf : t0 ≤ finrank F (I x κ W E)
  · left
    convert many x κ W hE ha hf (fun T => KR x κ W T t0 γ) fun T a _ c => kr _ T a c
  right
  set ρ := finrank F (I x κ W E) with hρ
  have U1 : ∀ j c, IsUnit (algebraMap F K c - ξ ω j) := fun j c => Ne.isUnit fun e => by
    have := b1 (X - C c) (X_sub_C_ne_zero c)
    rw [natDegree_X_sub_C] at this
    have := (Nat.mul_le_mul hD (card_pos.2 ⟨j, mem_filter.2 ⟨mem_univ _, by
      simp [← sub_eq_zero.1 e]⟩⟩)).trans this
    omega
  have U2 := hθ.unit hD'
  have a1 : ∀ (f : F[X]) j, (aeval (ξ ω, θ) f).1 j = aeval (ξ ω j) f := fun f j =>
    (aeval_algHom_apply ((Pi.evalAlgHom F (fun _ => K) j).comp (AlgHom.fst F (J → K) B)) (ξ ω, θ) f).symm
  have a2 : ∀ f : F[X], (aeval (ξ ω, θ) f).2 = aeval θ f := fun f =>
    (aeval_algHom_apply (AlgHom.snd F (J → K) B) (ξ ω, θ) f).symm
  have hWm : ∀ s, (W s).1 * (algebraMap F ((J → K) × B) (x s) - (ξ ω, θ)) =
      ∑ i, v s i • ((fun j => φ ω j i, ψ i) : (J → K) × B) - (y0, y) := fun s => by
    ext j
    · simpa [hW, Wk, Prod.fst_sum] using quo_mul (U1 j (x s)) (v s)
    · simpa [hW, Wk, Prod.snd_sum] using quo_mul (U2 (x s)) (v s)
  have hU : ∀ c, IsUnit (algebraMap F ((J → K) × B) c - (ξ ω, θ)) := fun c =>
    Prod.isUnit_iff.2 ⟨Pi.isUnit_iff.2 fun j => U1 j c, U2 c⟩
  have sw := fun S0 => split_or_whole2 (S0 := S0) hWm hU mk W (fun s => rfl) hE hρ (by omega)
  by_cases hs : ¬ ∃ π : PG F R, ∃ U ⊆ E, ∃ h : F[X], h ≠ 0 ∧ Red π ∧ E \ U ⊆ Ag x v π ∧
      aeval ((ξ ω, θ) : (J → K) × B) h * Dl (ξ ω, θ) (fun i => (fun j => φ ω j i, ψ i)) (y0, y) π = 0 ∧
      Ker x v κ W E π ∧ I x κ W (Ag x v π ∪ U) = I x κ W E ∧ nrm κ π + U.card + h.natDegree ≤ ρ
  · left
    obtain ⟨S, g1, g2⟩ := exists_subset_card_eq (s := E) (n := κ) (by omega)
    obtain ⟨S0, s1, -, s3, s4⟩ := greedy (W := W) hE g1 g2 ρ le_rfl
    obtain ⟨s, hs1, s', hs2, kk, ne, -⟩ := (sw S0 s1 s3 s4).resolve_right hs
    have two := one_lt_card.2 ⟨s, hs1, s', hs2, ne⟩
    rw [card_sdiff_of_subset s1] at two
    have kE := kk.mono (insert_subset (mem_sdiff.1 hs1).1 (insert_subset (mem_sdiff.1 hs2).1 s1))
    rw [sum_sigma]
    refine le_trans ?_ (single_le_sum (a := ρ) (fun _ _ => sum_nonneg fun _ _ => by
      split_ifs <;> positivity) (mem_filter.2 ⟨mem_range.2 (by omega), by omega⟩))
    by_cases hn : SplitAt κ E.card mq ρ
    · have := hn.1; have := hn.2
      simp only [cnt, sz, Ev, hn, ite_true]
      convert many2 (powersetCard (κ + mq ρ) univ) _
        (fun T => (Tr x T ∧ SpT x v κ T (mq ρ) ρ (ξ ω) (φ ω)) ∧ KR x κ W T ρ γ) (Nat.choose_pos (by omega))
        (good_count hWm hU mk W (fun s => rfl) hE hρ hn.1 hn.2 kE) (fun T h => by
          obtain ⟨a, b, b'⟩ := mem_filter.1 h
          obtain ⟨c, d⟩ := mem_powersetCard.1 a
          refine ⟨mem_powersetCard.2 ⟨subset_univ _, d⟩, ⟨hE.mono c, b'.spT (y := y0)
            (hE.mono c) d (Submodule.finrank_mono (I_mono c)) fun l l1 l2 j => ?_⟩, kr _ T c b⟩
          have e := congrArg Prod.fst l2
          simp only [Prod.fst_sum, Prod.smul_fst, Prod.fst_zero] at e
          have e' := Dl_pg (S := T) hWm l1.1
          rw [e, mul_zero] at e'
          refine sub_eq_zero.1 ?_
          simpa [Dl, Prod.fst_sum, a1] using congrFun (congrArg Prod.fst e') j)
    · simp only [cnt, sz, Ev, hn, ite_false]
      convert many x κ W hE (by omega) le_rfl (fun T => Spl x v κ ξ φ T ω ∧ KR x κ W T ρ γ)
        fun T a b c => ⟨?_, kr _ T a c⟩
      obtain ⟨s, -, s', -, -, c1, π, c2, π', c3, c4, c5⟩ := (sw T a b c).resolve_right hs
      refine ⟨s, mem_univ _, s', mem_univ _, c1, π, c2, π', c3, c4, miss_zero.2 fun j => ?_⟩
      simpa [Prod.fst_sum, a1] using congrFun (congrArg Prod.fst c5) j
  right
  obtain ⟨π, U, c1, h, h0, c2, c3, c4, c5, c6, c7⟩ := not_not.1 hs
  have hu : uu x v E.card π ≤ U.card := by
    have k1 := card_le_card (image_subset_image (f := x) c3)
    rw [card_image_of_injOn (Set.InjOn.mono (coe_subset.2 sdiff_subset) hE),
      card_sdiff_of_subset c1] at k1
    unfold uu
    omega
  have hC : π ∈ Cd := (mC _).2 ⟨c2, by omega⟩
  have hJ : D * JJ π ≤ h.natDegree := le_trans (Nat.mul_le_mul_left _ (card_le_card fun j hj => by
    have e : aeval (ξ ω j) h * Dl (ξ ω j) (φ ω j) (y0 j) π = 0 := by
      simpa [Dl, Prod.fst_sum, a1] using congrFun (congrArg Prod.fst c4) j
    exact mem_filter.2 ⟨mem_univ _, (mul_eq_zero.1 e).resolve_right fun e' =>
      UniformProbability.mf hj (sub_eq_zero.1 e')⟩)) (b1 h h0)
  have one : ∀ d ≤ h.natDegree, One x v κ E.card t0 W π d γ := fun d hd =>
    ⟨U, hu, by omega, by rw [c6]; omega, by rw [c6]; exact kl⟩
  by_cases e : π = π1
  swap
  · exact .inl ⟨π, mem_erase.2 ⟨e, hC⟩, one _ hJ⟩
  subst e
  refine .inr (one _ ?_)
  by_contra hlt
  obtain rfl := u0 c2 (by omega)
  refine hn ⟨?_, ?_, c5⟩
  · have e : aeval θ h * Dl θ ψ y π = 0 := by
      simpa [Dl, Prod.snd_sum, a2] using congrArg Prod.snd c4
    exact sub_eq_zero.1 ((hθ h h0 (by omega)).mul_right_eq_zero.1 e)
  · have : E \ Ag x v π ⊆ U := fun s hs => by_contra fun n =>
      (mem_sdiff.1 hs).2 (c3 (mem_sdiff.2 ⟨(mem_sdiff.1 hs).1, n⟩))
    refine (card_le_card this).trans (by_contra fun n => h5 ⟨U, by omega, by omega, ?_, ?_⟩) <;> rw [c6]
    exacts [by omega, kl]

theorem seeded_deep_pin_sharp (G : Type) [AddCommGroup G] [Module F G] [Fintype G] [Finite K]
    {D D' δm : ℕ} (σ0 : ℕ) {e0 mu al om : ℚ} {Em : ℕ → ℚ → ℚ} {La ww : ℕ → ℕ → ℚ}
    (H : SGen F ξ φ D δm e0 Em) (hδ : κ + 2 * t0 ≤ δm + 2) (hD : 2 ≤ D) (hD' : 2 ≤ D')
    (ha : κ + t0 ≤ a) (hLa : ClassBound x v κ a t0 La) (hmu : 0 < mu) (hal : 0 < al)
    (hw : Wts (Fintype.card ι) t0 D (Fintype.card G) mu ww om) (mq : ℕ → ℕ) {sp : ℕ → ℚ} (sp0 : ∀ ρ, 0 ≤ sp ρ)
    (hS : ∀ ρ < t0, SplitAt κ a mq ρ → ∀ T : Finset ι, Tr x T → T.card = κ + mq ρ →
      Pr (fun ω => SpT x v κ T (mq ρ) ρ (ξ ω) (φ ω)) ≤ sp ρ) :
    PinOK G ξ φ x v κ a D' σ0
      (epsPin2 (Fintype.card F) (Fintype.card ι) κ a t0 (Fintype.card G) La ww om e0 Em mu al mq sp)
      (epsProj (Fintype.card ι) κ a t0 D' σ0 (Fintype.card G) mu al) := by
  have := seeded_deep_pin_u x v κ a t0 ξ φ a G σ0 H hδ hD hD' ha hLa hmu hal hw mq sp0 hS
  rwa [show wt _ _ t0 0 (a + 1) = 0 by rw [wt, Ico_eq_empty (by omega), sum_empty], add_zero] at this
end SampledLists
#print axioms SampledLists.seeded_deep_pin_u
#print axioms SampledLists.seeded_deep_pin_sharp
