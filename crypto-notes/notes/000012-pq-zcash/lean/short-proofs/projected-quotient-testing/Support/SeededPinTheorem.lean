import Support.SplitOrWhole
import Support.SeededPinCounting
import Support.DeepPinWeights

/-! The seeded deep pin theorem. -/
open Polynomial Finset Module
namespace SampledLists
open PinProtocolCounts
open UniformProbability (Pr Pr_mono Pr_false Pr_nonneg)

/-- pair term -/
def pairS (κ t0 : ℕ) (La w : ℕ → ℕ → ℚ) (om : ℚ) (Em : ℕ → ℚ → ℚ) : ℚ :=
  ∑ c ∈ cls t0, La c.1 c.2 * ∑ c' ∈ cls t0, La c'.1 c'.2 *
    (w c.1 c.2 * w c'.1 c'.2 * Em (κ + c.1 + c'.1) om)
/-- split term -/
def splS (q n κ a t0 : ℕ) (Q : ℚ) (Em : ℕ → ℚ → ℚ) : ℚ :=
  ∑ ρ ∈ range t0, (n.choose (κ + ρ) : ℚ) *
    (1 / ((a - ρ).choose κ : ℚ) * (1 / Q ^ ρ) * (n.choose 2 * ((q : ℚ) ^ (2 * ρ) * Em ρ 0)))
def epsPin (q n κ a t0 : ℕ) (Q : ℚ) (La w : ℕ → ℕ → ℚ) (om e0 : ℚ) (Em : ℕ → ℚ → ℚ) (mu al : ℚ) : ℚ :=
  e0 + (pairS κ t0 La w om Em / mu ^ 2 + splS q n κ a t0 Q Em / al)
def epsProj (n κ a t0 D' σ0 : ℕ) (Q mu al : ℚ) : ℚ :=
  (n.choose (κ + t0) : ℚ) / Q ^ t0 / (a - t0).choose κ +
    (al + (mu + wt n Q t0 0 0 / Q ^ min (σ0 + 1) D'))

/-- admissible weights w and factor om (w = wt, om = Q^-D; or capped at some τ ≥ mu) -/
structure Wts (n t0 D : ℕ) (Q mu : ℚ) (w : ℕ → ℕ → ℚ) (om : ℚ) : Prop where
  pos : ∀ σ u, 0 ≤ w σ u
  lo : 1 / Q ^ D ≤ om
  hi : om ≤ 1
  one : ∀ σ u, wt n Q t0 σ u * (1 / Q ^ D) ≤ w σ u * om
  zero : ∀ σ u, wt n Q t0 σ u ≤ w σ u ∨ mu ≤ w σ u

section Prob
variable {Ω β : Type*} [Fintype Ω]
lemma markovE (f : Ω → ℚ) (hf : ∀ ω, 0 ≤ f ω) {c : ℚ} (hc : 0 < c) :
    Pr (fun ω => c ≤ f ω) ≤ Ex f / c := by
  classical
  rw [le_div_iff₀ hc]
  unfold Pr Ex
  rw [div_mul_eq_mul_div]
  gcongr
  rw [← nsmul_eq_mul]
  refine (card_nsmul_le_sum _ f _ fun ω h => by simpa using h).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => hf _)
lemma Ex_sum (S : Finset β) (f : β → Ω → ℚ) : Ex (fun ω => ∑ j ∈ S, f j ω) = ∑ j ∈ S, Ex (f j) := by
  unfold Ex; rw [sum_comm, sum_div]
lemma Ex_mul (c : ℚ) (f : Ω → ℚ) : Ex (fun ω => c * f ω) = c * Ex f := by
  unfold Ex; rw [← mul_sum, mul_div_assoc]

lemma rest_sum [DecidableEq β] [Nonempty β] (S : Finset β) (w : β → ℚ) {mu : ℚ} (h0 : 0 < mu)
    (hw : ∀ j, 0 ≤ w j) (hY : ∑ i ∈ S, ∑ j ∈ S.erase i, w i * w j < mu ^ 2) :
    ∃ j0, ∑ j ∈ S.erase j0, w j < mu := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact ⟨Classical.arbitrary _, by simpa using h0⟩
  obtain ⟨j0, h1, h2⟩ := exists_max_image S w hS
  refine ⟨j0, lt_of_pow_lt_pow_left₀ 2 h0.le (lt_of_le_of_lt ?_ hY)⟩
  rw [sq, sum_mul]
  refine le_trans (sum_le_sum fun i hi => ?_) (sum_le_sum_of_subset_of_nonneg (erase_subset j0 S)
    fun i _ _ => sum_nonneg fun j _ => mul_nonneg (hw _) (hw _))
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (hw i)
  have a := add_sum_erase S w h1
  have b := add_sum_erase S w (mem_of_mem_erase hi)
  have c := h2 i (mem_of_mem_erase hi)
  linarith
end Prob

lemma wt_shift (n : ℕ) {Q : ℚ} (hQ : 1 ≤ Q) (t0 σ u m : ℕ) :
    wt n Q t0 σ u / Q ^ (m - σ) ≤ wt n Q t0 0 0 / Q ^ m := by
  unfold wt
  rw [sum_div, sum_div]
  refine (sum_le_sum (g := fun u => (n.choose u : ℚ) / Q ^ (0 + u) / Q ^ m) fun i _ => ?_).trans
    (sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico (by omega) (by omega)) fun _ _ _ => by positivity)
  rw [div_div, div_div, ← pow_add, ← pow_add]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ hQ (by omega))

variable {F ι R J K : Type} [Field F] [Fintype F] [Fintype ι] [DecidableEq ι] [Fintype R] [Fintype J]
  [Field K] [Algebra F K] (x : ι → F) (v : ι → R → F) (κ a t0 : ℕ)

lemma cand_sum {La : ℕ → ℕ → ℚ} (hLa : ClassBound x v κ a t0 La) (f : ℕ → ℕ → ℚ) (hf : ∀ σ u, 0 ≤ f σ u) :
    ∑ π ∈ Cand x v κ a t0, f (nrm κ π) (uu x v a π) ≤ ∑ c ∈ cls t0, La c.1 c.2 * f c.1 c.2 := by
  rw [← sum_fiberwise_of_maps_to (t := cls t0) (g := fun π => (nrm κ π, uu x v a π)) (fun π h => by
    have := ((mem_Cand x v κ a t0).1 h).2
    simp only [cls, mem_filter, mem_product, mem_range]; omega)]
  refine sum_le_sum fun c hc => ?_
  rw [sum_congr rfl (g := fun _ => f c.1 c.2) fun π h => by rw [← (mem_filter.1 h).2], sum_const,
    nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right (hLa _ _ (mem_filter.1 hc).2 _ fun π h => ?_) (hf _ _)
  obtain ⟨h1, rfl⟩ := mem_filter.1 h
  exact ⟨((mem_Cand x v κ a t0).1 h1).1, le_rfl, le_rfl⟩

lemma cross_deg2 {N N' : ℕ} {π π' : PG F R} (h : nrm κ π ≤ N) (h' : nrm κ π' ≤ N') (i : R) :
    (cross π π' i).natDegree ≤ κ + N + N' := by
  obtain ⟨a, b⟩ := nrm_le'.1 h
  obtain ⟨c, d⟩ := nrm_le'.1 h'
  have := b i; have := d i
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_) <;>
    exact natDegree_mul_le.trans (by omega)

lemma miss_zero {ξ : J → K} {φ : J → R → K} {b : R → F[X]} :
    miss ξ φ b = 0 ↔ ∀ j, ∑ i, φ j i * aeval (ξ j) (b i) = 0 := by
  simp [miss]

lemma beta_swap (S : Finset ι) (π π' : PG F R) (i : R) : beta x S π' π i = - beta x S π π' i := by
  simp only [beta]
  rw [cross_swap, ← neg_one_smul F, smul_divByMonic, neg_one_smul]

variable {Ω : Type} [Fintype Ω] (ξ : Ω → J → K) (φ : Ω → J → R → K)

def Spl (S0 : Finset ι) (ω : Ω) : Prop := ∃ s ∈ (univ : Finset ι), ∃ s' ∈ (univ : Finset ι), s ≠ s' ∧
  ∃ π ∈ Fam x v κ S0 s, ∃ π' ∈ Fam x v κ S0 s',
    beta x S0 π π' ≠ 0 ∧ miss (ξ ω) (φ ω) (beta x S0 π π') = 0

lemma Pr_Spl {D δm : ℕ} {e0 : ℚ} {Em} (H : SGen F ξ φ D δm e0 Em) {ρ : ℕ} (hρ : ρ ≤ δm)
    {S0 : Finset ι} (hS : S0.card = κ + ρ) : Pr (Spl x v κ ξ φ S0) ≤
      ((Fintype.card ι).choose 2 : ℚ) * ((Fintype.card F : ℚ) ^ (2 * ρ) * Em ρ 0) := by
  have hps : 0 ≤ Em ρ 0 := H.pos _ _ le_rfl
  refine pair_union_pairs univ _ ?_ fun s _ s' _ _ => ?_
  · rintro s s' ω ⟨π, h, π', h', e, e'⟩
    refine ⟨π', h', π, h, fun z => e (funext fun i => ?_), miss_zero.2 fun j => ?_⟩
    · rw [beta_swap, z]; simp
    · simp only [beta_swap x S0 π π', map_neg, mul_neg, sum_neg_distrib, miss_zero.1 e' j, neg_zero]
  refine (union ((fam_fin x v κ S0 s).toFinset ×ˢ (fam_fin x v κ S0 s').toFinset)
    (fun j ω => beta x S0 j.1 j.2 ≠ 0 ∧ miss (ξ ω) (φ ω) (beta x S0 j.1 j.2) = 0) (fun _ => Em ρ 0)
    (fun j hj => ?_) _ ?_).trans ?_
  · simp only [mem_product, Set.Finite.mem_toFinset] at hj
    have h1 := hj.1.2.2.1
    have h2 := hj.2.2.2.1
    by_cases hb : beta x S0 j.1 j.2 = 0
    · rw [Pr_false fun _ e => e.1 hb]; exact hps
    refine (Pr_mono fun ω e => ?_).trans ((markovE (fun ω => (0 : ℚ) ^ miss (ξ ω) (φ ω)
      (beta x S0 j.1 j.2)) (fun _ => by positivity) one_pos).trans ?_)
    · simp [e.2]
    · rw [div_one]
      refine H.mom ρ hρ _ hb (fun i => ?_) 0 le_rfl zero_le_one
      have := cross_deg (κ := κ) (N := ρ) (π := j.1) (π' := j.2) (by omega) (by omega) i
      rw [beta, natDegree_divByMonic _ Z_monic, Z_deg]; omega
  · rintro ω ⟨π, h, π', h', e⟩
    exact ⟨(π, π'), by simp [h, h'], e⟩
  · rw [sum_const, card_product, nsmul_eq_mul, two_mul, pow_add]
    gcongr
    exact_mod_cast Nat.mul_le_mul (fam_card x v hS s) (fam_card x v hS s')

open Classical in
lemma many {A : Type} [AddCommGroup A] [Module F A] [FiniteDimensional F A] (W : ι → A)
    {E : Finset ι} (hE : Tr x E) {ρ : ℕ} (h1 : κ + ρ ≤ E.card) (h2 : ρ ≤ finrank F (I x κ W E))
    (P : Finset ι → Prop) (hP : ∀ T ⊆ E, T.card = κ + ρ → ρ ≤ finrank F (I x κ W T) → P T) :
    (1 : ℚ) ≤ ∑ T ∈ powersetCard (κ + ρ) univ, if P T then 1 / ((E.card - ρ).choose κ : ℚ) else 0 := by
  have p : (0 : ℚ) < (E.card - ρ).choose κ := by exact_mod_cast Nat.choose_pos (by omega)
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one_div, le_div_iff₀ p, one_mul]
  exact_mod_cast (bases_count W hE h1 h2).trans (card_le_card fun T h => by
    obtain ⟨a, b⟩ := mem_filter.1 h
    obtain ⟨c, d⟩ := mem_powersetCard.1 a
    exact mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, d⟩, hP T c d b⟩)

/-- **Seeded deep pin.** -/
theorem seeded_deep_pin (G : Type) [AddCommGroup G] [Module F G] [Fintype G] [Finite K]
    {D D' δm : ℕ} (σ0 : ℕ) {e0 mu al om : ℚ} {Em : ℕ → ℚ → ℚ} {La ww : ℕ → ℕ → ℚ}
    (H : SGen F ξ φ D δm e0 Em) (hδ : κ + 2 * t0 ≤ δm + 2) (hD : 2 ≤ D) (hD' : 2 ≤ D')
    (ha : κ + t0 ≤ a) (hLa : ClassBound x v κ a t0 La) (hmu : 0 < mu) (hal : 0 < al)
    (hw : Wts (Fintype.card ι) t0 D (Fintype.card G) mu ww om) :
    PinOK G ξ φ x v κ a D' σ0
      (epsPin (Fintype.card F) (Fintype.card ι) κ a t0 (Fintype.card G) La ww om e0 Em mu al)
      (epsProj (Fintype.card ι) κ a t0 D' σ0 (Fintype.card G) mu al) := by
  classical
  have hQ : (1 : ℚ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos
  set Cd := Cand x v κ a t0
  have mC : ∀ π, π ∈ Cd ↔ _ := fun π => mem_Cand x v κ a t0 (π := π)
  have om0 : 0 ≤ om := le_trans (by positivity) hw.lo
  have om1 := hw.hi
  have wp := hw.pos
  let w : PG F R → ℚ := fun π => ww (nrm κ π) (uu x v a π)
  have w1 : ∀ π, 0 ≤ w π := fun π => wp _ _
  let JS := (range t0).sigma fun ρ => powersetCard (κ + ρ) (univ : Finset ι)
  refine ⟨fun ω => ¬ Sep F (ξ ω) D ∨
    (mu ^ 2 ≤ ∑ π ∈ Cd, ∑ π' ∈ Cd.erase π, w π * w π' * om ^ miss (ξ ω) (φ ω) (cross π π')) ∨
    (al ≤ ∑ j ∈ JS, if Spl x v κ ξ φ j.2 ω then
      1 / ((a - j.1).choose κ : ℚ) * (1 / (Fintype.card G : ℚ) ^ j.1) else 0),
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
  · refine (markov JS (fun j => 1 / ((a - j.1).choose κ : ℚ) * (1 / (Fintype.card G : ℚ) ^ j.1))
      (fun _ _ => by positivity)
      (fun j ω => Spl x v κ ξ φ j.2 ω) hal _ fun ω h => by convert h).trans ?_
    refine div_le_div_of_nonneg_right ?_ hal.le
    rw [sum_sigma, splS]
    refine sum_le_sum fun ρ hρ => (sum_le_card_nsmul _ _ (1 / ((a - ρ).choose κ : ℚ) *
      (1 / (Fintype.card G : ℚ) ^ ρ) * ((Fintype.card ι).choose 2 * ((Fintype.card F : ℚ) ^ (2 * ρ) *
      Em ρ 0))) fun S hS => mul_le_mul_of_nonneg_left
      (Pr_Spl x v κ ξ φ H (ρ := ρ) (by have := mem_range.1 hρ; omega) (mem_powersetCard.1 hS).2)
      (by positivity)).trans (le_of_eq ?_)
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
  have e2 := (markov JS (fun j => 1 / ((a - j.1).choose κ : ℚ)) (fun _ _ => by positivity)
    (fun j γ => Spl x v κ ξ φ j.2 ω ∧ KR (G := G) x κ W j.2 j.1 γ) one_pos _ fun _ h => h).trans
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
  refine le_trans (Pr_mono ?_) (Pr_or e1 (Pr_or e2 (Pr_or e3 e4)))
  rintro γ ⟨z, E, hE, rfl, chk, hn⟩
  have kl := chk_kill chk
  have kr : ∀ ρ, ∀ T ⊆ E, ρ ≤ finrank F (I x κ W T) → KR x κ W T ρ γ := fun ρ T h1 h2 =>
    ⟨h2, fun b hb => kl b (I_mono' x κ W h1 hb)⟩
  by_cases hf : t0 ≤ finrank F (I x κ W E)
  · left
    convert many x κ W hE ha hf (fun T => KR x κ W T t0 γ) fun T a _ c => kr _ T a c
  right
  set ρ := finrank F (I x κ W E) with hρ
  by_cases hs : ∀ T ⊆ E, T.card = κ + ρ → ρ ≤ finrank F (I x κ W T) → Spl x v κ ξ φ T ω
  · left
    rw [sum_sigma]
    refine le_trans ?_ (single_le_sum (a := ρ) (fun _ _ => sum_nonneg fun _ _ => by
      split_ifs <;> positivity) (mem_range.2 (by omega)))
    convert many x κ W hE (by omega) le_rfl (fun T => Spl x v κ ξ φ T ω ∧ KR x κ W T ρ γ)
      fun T a b c => ⟨hs T a b c, kr _ T a c⟩
  right
  push Not at hs
  obtain ⟨S0, s1, s3, s4, ns⟩ := hs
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
  rcases split_or_whole (Θ := (ξ ω, θ)) (Φ := fun i => (fun j => φ ω j i, ψ i)) (Y := (y0, y))
    (W0 := fun s => (W s).1) (fun s => by
      ext j
      · simpa [hW, Wk, Prod.fst_sum] using quo_mul (U1 j (x s)) (v s)
      · simpa [hW, Wk, Prod.snd_sum] using quo_mul (U2 (x s)) (v s))
    (fun c => Prod.isUnit_iff.2 ⟨Pi.isUnit_iff.2 fun j => U1 j c, U2 c⟩) mk W (fun s => rfl) hE hρ
    (by omega) s1 s3 s4 with ⟨s, s', c1, π, c2, π', c3, c4, c5⟩ | ⟨π, U, c1, h, h0, c2, c3, c4, c5, c6, c7⟩
  · refine absurd ⟨s, mem_univ _, s', mem_univ _, c1, π, c2, π', c3, c4, miss_zero.2 fun j => ?_⟩ ns
    simpa [Prod.fst_sum, a1] using congrFun (congrArg Prod.fst c5) j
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
  refine hn ⟨?_, card_le_card sdiff_subset, c5⟩
  · have e : aeval θ h * Dl θ ψ y π = 0 := by
      simpa [Dl, Prod.snd_sum, a2] using congrArg Prod.snd c4
    exact sub_eq_zero.1 ((hθ h h0 (by omega)).mul_right_eq_zero.1 e)
end SampledLists
