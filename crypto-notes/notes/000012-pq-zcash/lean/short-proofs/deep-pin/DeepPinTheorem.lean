import UnitQuotientLemma
import ProbabilityCounting
import ZerocheckDescent

/-! The theorem deep_pin_sound. -/
open Polynomial Finset Module
namespace DeepPin
open ComposedSoundness (Pr Pr_mono Pr_false Pr_nonneg)
set_option linter.unusedSectionVars false

/-- weight of class (σ,u0) -/
def wt (n : ℕ) (Q : ℚ) (t0 σ u0 : ℕ) : ℚ := ∑ u ∈ Ico u0 (t0 - σ), (n.choose u : ℚ) / Q ^ (σ + u)
def cls (t0 : ℕ) : Finset (ℕ × ℕ) := (range t0 ×ˢ range t0).filter fun c => c.1 + c.2 < t0
def sumH (q n κ a t0 : ℕ) (Hv : ℕ → ℕ → Bool) : ℚ :=
  ∑ c ∈ cls t0, Nm q n κ a c.1 c.2 * if Hv c.1 c.2 then 1 else 0
def sumL (q n κ a t0 : ℕ) (Q : ℚ) (Hv : ℕ → ℕ → Bool) : ℚ :=
  ∑ c ∈ cls t0, Nm q n κ a c.1 c.2 * if Hv c.1 c.2 then 0 else wt n Q t0 c.1 c.2
def sumS (q n κ t0 : ℕ) (Q : ℚ) : ℚ :=
  ∑ ρ ∈ range t0, (n.choose (κ + ρ) : ℚ) * ((n : ℚ) ^ 2 / 2 * q ^ (2 * ρ) / Q ^ ρ)
def epsPin (q n κ a t0 : ℕ) (Q : ℚ) (Hv : ℕ → ℕ → Bool) (w0 al pc ps : ℚ) : ℚ :=
  sumH q n κ a t0 Hv ^ 2 / 2 * pc + (sumL q n κ a t0 Q Hv ^ 2 * pc / w0 ^ 2 + sumS q n κ t0 Q * ps / al)
def epsGam (n κ a t0 D' : ℕ) (Q w0 al : ℚ) : ℚ :=
  (n.choose κ : ℚ) * n.choose t0 / Q ^ t0 / a.choose κ + (al + (2 * w0 + wt n Q t0 0 0 / Q ^ D'))

lemma wt_nonneg (n : ℕ) {Q : ℚ} (hQ : 0 ≤ Q) (t0 σ u : ℕ) : 0 ≤ wt n Q t0 σ u :=
  sum_nonneg fun _ _ => by positivity

lemma wt_le (n : ℕ) {Q : ℚ} (hQ : 1 ≤ Q) (t0 σ u : ℕ) : wt n Q t0 σ u ≤ wt n Q t0 0 0 := by
  refine (sum_le_sum (g := fun u => (n.choose u : ℚ) / Q ^ (0 + u)) fun i _ => ?_).trans
    (sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico (by omega) (by omega)) fun _ _ _ => by positivity)
  gcongr
  omega

variable {F ι R : Type} [Field F] [Fintype F] [Fintype ι] [DecidableEq ι] [Fintype R]
  (x : ι → F) (v : ι → R → F) (κ a t0 : ℕ)

open Classical in
/-- the candidates -/
noncomputable def Cand : Finset (PG F R) :=
  (fin_nrm (F := F) (R := R) κ t0).toFinset.filter fun π => Red π ∧ nrm κ π + uu x v a π < t0

lemma mem_Cand {π : PG F R} : π ∈ Cand x v κ a t0 ↔ Red π ∧ nrm κ π + uu x v a π < t0 := by
  simp only [Cand, mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, and_iff_right_iff_imp]
  omega

lemma cand_sum (ha : κ + t0 ≤ a) (f : ℕ → ℕ → ℚ) (hf : ∀ σ u, 0 ≤ f σ u) :
    ∑ π ∈ Cand x v κ a t0, f (nrm κ π) (uu x v a π) ≤
      ∑ c ∈ cls t0, Nm (Fintype.card F) (Fintype.card ι) κ a c.1 c.2 * f c.1 c.2 := by
  rw [← sum_fiberwise_of_maps_to (t := cls t0) (g := fun π => (nrm κ π, uu x v a π)) (fun π h => by
    have := ((mem_Cand x v κ a t0).1 h).2
    simp only [cls, mem_filter, mem_product, mem_range]; omega)]
  refine sum_le_sum fun c hc => ?_
  rw [sum_congr rfl (g := fun _ => f c.1 c.2) fun π h => by rw [← (mem_filter.1 h).2],
    sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right (class_cardm x v (by have := (mem_filter.1 hc).2; omega) _
    fun π h => ?_) (hf _ _)
  obtain ⟨h1, rfl⟩ := mem_filter.1 h
  exact ⟨((mem_Cand x v κ a t0).1 h1).1, le_rfl, le_rfl⟩

section Gam
variable {A G : Type} [AddCommGroup A] [Module F A] [Finite A] [AddCommGroup G] [Module F G]
  [Fintype G] (W : ι → A)

def KR (S : Finset ι) (ρ : ℕ) (γ : A →ₗ[F] G) : Prop :=
  ρ ≤ finrank F (I x κ W S) ∧ ∀ b ∈ I x κ W S, γ b = 0

lemma Pr_KR (S : Finset ι) (ρ : ℕ) : Pr (KR (G := G) x κ W S ρ) ≤ 1 / (Fintype.card G : ℚ) ^ ρ := by
  by_cases h : ρ ≤ finrank F (I x κ W S)
  · exact (Pr_mono fun _ h => h.2).trans (Pr_kill _ h)
  · rw [Pr_false fun _ e => h e.1]; positivity

def candKilled (π : PG F R) (d : ℕ) (γ : A →ₗ[F] G) : Prop :=
  ∃ U : Finset ι, uu x v a π ≤ U.card ∧ nrm κ π + U.card < t0 ∧
    KR x κ W (Ag x v π ∪ U) (nrm κ π + U.card + d) γ

lemma Pr_candKilled (π : PG F R) (d : ℕ) : Pr (candKilled (G := G) x v κ a t0 W π d) ≤
    wt (Fintype.card ι) (Fintype.card G) t0 (nrm κ π) (uu x v a π) / (Fintype.card G : ℚ) ^ d := by
  refine (union ((Ico (uu x v a π) (t0 - nrm κ π)).sigma fun u => powersetCard u (univ : Finset ι))
    (fun j => KR x κ W (Ag x v π ∪ j.2) (nrm κ π + j.1 + d)) _ (fun j _ => Pr_KR x κ W _ _) _ ?_).trans
    (le_of_eq ?_)
  · rintro γ ⟨U, h1, h2, h3⟩
    exact ⟨⟨U.card, U⟩, by simp [h1]; omega, h3⟩
  · rw [sum_sigma, wt, sum_div]
    refine sum_congr rfl fun u _ => ?_
    simp only [sum_const, card_powersetCard, card_univ, nsmul_eq_mul]
    rw [pow_add _ _ d, div_div, mul_one_div]

lemma Pr_full (ha : κ ≤ a) : Pr (fun γ : A →ₗ[F] G => ∃ E : Finset ι, E.card = a ∧
      ∀ S ⊆ E, S.card = κ → ∃ T : Finset ι, T.card = t0 ∧ KR x κ W (S ∪ T) t0 γ) ≤
    ((Fintype.card ι).choose κ : ℚ) * (Fintype.card ι).choose t0 / (Fintype.card G : ℚ) ^ t0 /
      a.choose κ := by
  classical
  refine (markov (powersetCard κ (univ : Finset ι)) (fun _ => 1) (by simp)
    (fun S γ => ∃ T : Finset ι, T.card = t0 ∧ KR x κ W (S ∪ T) t0 γ) (c := a.choose κ)
    (by exact_mod_cast Nat.choose_pos ha) _ ?_).trans ?_
  · rintro γ ⟨E, rfl, h⟩
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (powersetCard_mono (subset_univ E))
      fun i _ _ => by split_ifs <;> norm_num)
    refine le_trans (by simp) (card_nsmul_le_sum _ _ (1 : ℚ) fun S hS => ?_)
    rw [ite_eq_left (h S (mem_powersetCard.1 hS).1 (mem_powersetCard.1 hS).2)]
  · gcongr
    refine (sum_le_card_nsmul _ _ (((Fintype.card ι).choose t0 : ℚ) / (Fintype.card G : ℚ) ^ t0)
      fun S _ => ?_).trans (by simp [mul_div_assoc])
    rw [one_mul]
    refine (union (powersetCard t0 (univ : Finset ι)) (fun T => KR x κ W (S ∪ T) t0) _
      (fun T _ => Pr_KR x κ W _ _) _ ?_).trans (by simp [div_eq_mul_inv])
    rintro γ ⟨T, h1, h2⟩
    exact ⟨T, by simp [h1], h2⟩
end Gam

section Fixed
variable {K0 Ω : Type} [Field K0] [Algebra F K0] [Fintype Ω] (ξ : Ω → K0) (φ : Ω → R → K0)

def Col (b : R → F[X]) (ω : Ω) : Prop := ∑ i, φ ω i * aeval (ξ ω) (b i) = 0
def Col' (b : R → F[X]) (ω : Ω) : Prop := (∃ i, aeval (ξ ω) (b i) ≠ 0) ∧ Col ξ φ b ω

/-- a pin generator: only these two-point events are used -/
structure PinGen (F : Type) [Field F] [Algebra F K0] (ξ : Ω → K0) (φ : Ω → R → K0) (t d : ℕ)
    (pc ps : ℚ) : Prop where
  gen : ∀ ω, Gen F (ξ ω) t
  pc0 : 0 ≤ pc
  hpc : ∀ b : R → F[X], b ≠ 0 → (∀ i, (b i).natDegree ≤ d) →
    Pr (fun ω => ∑ i, φ ω i * aeval (ξ ω) (b i) = 0) ≤ pc
  hps : ∀ b : R → F[X], (∀ i, (b i).natDegree ≤ d) →
    Pr (fun ω => (∃ i, aeval (ξ ω) (b i) ≠ 0) ∧ ∑ i, φ ω i * aeval (ξ ω) (b i) = 0) ≤ ps

lemma col_swap {π π' : PG F R} {ω : Ω} (h : Col ξ φ (cross π π') ω) : Col ξ φ (cross π' π) ω := by
  unfold Col at h ⊢
  simp only [cross_swap π π', map_neg, mul_neg, sum_neg_distrib, h, neg_zero]

def Spl (S0 : Finset ι) (ω : Ω) : Prop := ∃ s ∈ (univ : Finset ι), ∃ s' ∈ (univ : Finset ι), s ≠ s' ∧
  ∃ π ∈ Fam x v κ S0 s, ∃ π' ∈ Fam x v κ S0 s', Col' ξ φ (cross π π') ω

lemma Pr_Spl {t : ℕ} {pc ps : ℚ} (H : PinGen F ξ φ t (κ + 2 * (t0 - 1)) pc ps) {ρ : ℕ} (hρ : ρ < t0)
    {S0 : Finset ι} (hS : S0.card = κ + ρ) : Pr (Spl x v κ ξ φ S0) ≤
      (Fintype.card ι : ℚ) ^ 2 / 2 * ((Fintype.card F : ℚ) ^ (2 * ρ) * ps) := by
  have hps : 0 ≤ ps := (Pr_nonneg _).trans (H.hps 0 (by simp))
  refine pair_union univ _ ?_ (by positivity) fun s _ s' _ _ => ?_
  · rintro s s' ω ⟨π, h, π', h', ⟨i, e⟩, e'⟩
    exact ⟨π', h', π, h, ⟨i, by rw [cross_swap]; simpa using e⟩, col_swap ξ φ e'⟩
  refine (union ((fam_fin x v κ S0 s).toFinset ×ˢ (fam_fin x v κ S0 s').toFinset)
    (fun j => Col' ξ φ (cross j.1 j.2)) (fun _ => ps) (fun j hj => H.hps _ ?_) _ ?_).trans ?_
  · simp only [mem_product, Set.Finite.mem_toFinset] at hj
    have h1 := hj.1.2.2.1
    have h2 := hj.2.2.2.1
    exact cross_deg (by omega) (by omega)
  · rintro ω ⟨π, h, π', h', e⟩
    exact ⟨(π, π'), by simp [h, h'], e⟩
  · rw [sum_const, card_product, nsmul_eq_mul, two_mul, pow_add]
    gcongr
    exact_mod_cast Nat.mul_le_mul (fam_card x v hS s) (fam_card x v hS s')

lemma light_sum {β : Type*} [DecidableEq β] (S : Finset β) (w : β → ℚ) {w0 : ℚ} (h0 : 0 < w0)
    (hw : ∀ j ∈ S, 0 ≤ w j ∧ w j ≤ w0)
    (hY : ∑ j ∈ S ×ˢ S, (if j.1 ≠ j.2 then w j.1 * w j.2 else 0) ≤ w0 ^ 2) :
    ∑ j ∈ S, w j ≤ 2 * w0 := by
  have : (∑ j ∈ S, w j) * (∑ j ∈ S, w j) ≤ (∑ j ∈ S, w j) * w0 + w0 ^ 2 := by
    refine le_trans ?_ (add_le_add le_rfl hY)
    rw [sum_product, sum_mul, sum_mul, ← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    rw [mul_sum, ← add_sum_erase _ _ hi, ← add_sum_erase _ _ hi]
    simp only [ne_eq, not_true, ite_false, zero_add]
    refine add_le_add (mul_le_mul_of_nonneg_left (hw i hi).2 (hw i hi).1) (le_of_eq ?_)
    exact sum_congr rfl fun j hj => (ite_eq_left (ne_of_mem_erase hj).symm).symm
  nlinarith

theorem deep_pin_sound (G : Type) [AddCommGroup G] [Module F G] [Fintype G] [Finite K0]
    {t D' σ0 : ℕ} {pc ps w0 al : ℚ} (H : PinGen F ξ φ t (κ + 2 * (t0 - 1)) pc ps) (ht : 2 ≤ t) (hD : 2 ≤ D')
    (ht0 : t0 ≤ t) (ha : κ + t0 ≤ a) (Hv : ℕ → ℕ → Bool) (hw0 : 0 < w0) (hal : 0 < al)
    (hH : ∀ σ u, σ + u < t0 → Hv σ u → σ ≤ σ0)
    (hL : ∀ σ u, σ + u < t0 → ¬ Hv σ u → wt (Fintype.card ι) (Fintype.card G) t0 σ u ≤ w0) :
    PinOK G ξ φ x v κ a D' σ0
      (epsPin (Fintype.card F) (Fintype.card ι) κ a t0 (Fintype.card G) Hv w0 al pc ps)
      (epsGam (Fintype.card ι) κ a t0 D' (Fintype.card G) w0 al) := by
  classical
  have hQ : (1 : ℚ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hpc := H.pc0
  set Cd := Cand x v κ a t0
  have mC : ∀ π, π ∈ Cd ↔ _ := fun π => mem_Cand x v κ a t0 (π := π)
  let hv : PG F R → Prop := fun π => Hv (nrm κ π) (uu x v a π)
  let w : PG F R → ℚ := fun π =>
    if hv π then 0 else wt (Fintype.card ι) (Fintype.card G) t0 (nrm κ π) (uu x v a π)
  have w1 : ∀ π, 0 ≤ w π := fun π => by
    simp only [w]; split_ifs; exacts [le_rfl, wt_nonneg _ (by positivity) _ _ _]
  have col : ∀ π ∈ Cd, ∀ π' ∈ Cd, π ≠ π' → Pr (Col ξ φ (cross π π')) ≤ pc := fun π h π' h' e => by
    rw [mC] at h h'
    exact H.hpc _ (fun c => e (red_eq h.1 h'.1 c)) (cross_deg (by omega) (by omega))
  let JS := (range t0).sigma fun ρ => powersetCard (κ + ρ) (univ : Finset ι)
  refine ⟨fun ω => (∃ π ∈ Cd.filter hv, ∃ π' ∈ Cd.filter hv, π ≠ π' ∧ Col ξ φ (cross π π') ω) ∨
    (w0 ^ 2 ≤ ∑ j ∈ Cd ×ˢ Cd, if j.1 ≠ j.2 ∧ Col ξ φ (cross j.1 j.2) ω then w j.1 * w j.2 else 0) ∨
    (al ≤ ∑ j ∈ JS, if Spl x v κ ξ φ j.2 ω then 1 / (Fintype.card G : ℚ) ^ j.1 else 0),
    Pr_or ?_ (Pr_or ?_ ?_), fun ω hω y0 => ?_⟩
  · refine (pair_union (Cd.filter hv) (fun π π' => Col ξ φ (cross π π')) (fun _ _ _ => col_swap ξ φ) hpc fun π h π' h' =>
      col π (mem_filter.1 h).1 π' (mem_filter.1 h').1).trans ?_
    gcongr
    refine le_trans ?_ (cand_sum x v κ a t0 ha (fun σ u => if Hv σ u then 1 else 0)
      fun _ _ => by split_ifs <;> norm_num)
    rw [sum_boole]
  · refine (markov (Cd ×ˢ Cd) (fun j => w j.1 * w j.2) (fun _ _ => mul_nonneg (w1 _) (w1 _))
      (fun j ω => j.1 ≠ j.2 ∧ Col ξ φ (cross j.1 j.2) ω) (c := w0 ^ 2) (by positivity) _
      fun ω h => by convert h).trans ?_
    gcongr
    refine (sum_le_sum (g := fun j => w j.1 * w j.2 * pc) fun j hj => ?_).trans ?_
    · refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (w1 _) (w1 _))
      by_cases h : j.1 = j.2
      · rw [Pr_false fun ω e => e.1 h]; exact hpc
      · exact (Pr_mono fun ω e => e.2).trans (col _ (mem_product.1 hj).1 _ (mem_product.1 hj).2 h)
    · rw [← sum_mul, sum_product' (f := fun a b => w a * w b), ← sum_mul_sum, ← sq]
      have := sum_nonneg (s := Cd) fun π _ => w1 π
      gcongr
      exact cand_sum x v κ a t0 ha (fun σ u => if Hv σ u then 0 else wt _ _ t0 σ u) fun _ _ => by
        split_ifs; exacts [le_rfl, wt_nonneg _ (by positivity) _ _ _]
  · refine (markov JS (fun j => 1 / (Fintype.card G : ℚ) ^ j.1) (fun _ _ => by positivity)
      (fun j ω => Spl x v κ ξ φ j.2 ω) hal _ fun ω h => by convert h).trans ?_
    refine div_le_div_of_nonneg_right ?_ hal.le
    rw [sum_sigma, sumS, sum_mul]
    refine sum_le_sum fun ρ hρ => (sum_le_card_nsmul _ _ (1 / (Fintype.card G : ℚ) ^ ρ *
      ((Fintype.card ι : ℚ) ^ 2 / 2 * ((Fintype.card F : ℚ) ^ (2 * ρ) * ps))) fun S hS => mul_le_mul_of_nonneg_left
      (Pr_Spl x v κ t0 ξ φ H (mem_range.1 hρ) (mem_powersetCard.1 hS).2) (by positivity)).trans
      (le_of_eq ?_)
    rw [card_powersetCard, card_univ, nsmul_eq_mul]; ring
  rw [not_or, not_or, not_le, not_le] at hω
  obtain ⟨b1, b2, b3⟩ := hω
  obtain ⟨π0, r0, n0, u0⟩ : ∃ π0 : PG F R, Red π0 ∧ nrm κ π0 ≤ σ0 ∧
      ∀ π ∈ Cd, hv π → Fit (ξ ω) (φ ω) y0 π → π = π0 := by
    by_cases h : ∃ π ∈ Cd, hv π ∧ Fit (ξ ω) (φ ω) y0 π
    · obtain ⟨π0, a1, a2, a3⟩ := h
      refine ⟨π0, ((mC _).1 a1).1, hH _ _ ((mC _).1 a1).2 a2, fun π c1 c2 c3 => by_contra fun e =>
        b1 ⟨π, mem_filter.2 ⟨c1, c2⟩, π0, mem_filter.2 ⟨a1, a2⟩, e, fit_col c3 a3⟩⟩
    · exact ⟨(1, 0), ⟨monic_one, 1, 0, by simp⟩, nrm_le'.2 (by simp),
        fun π c1 c2 c3 => absurd ⟨π, c1, c2, c3⟩ h⟩
  refine ⟨π0, r0, n0, fun B _ _ _ θ ψ y hθ => ?_⟩
  have : Module.Finite F K0 := Module.Finite.of_finite
  have : Module.Finite F B := Module.Finite.of_finite
  set W := Wd x v (ξ ω) (φ ω) y0 θ ψ y with hW
  let Ls := Cd.filter fun π => ¬ hv π ∧ Fit (ξ ω) (φ ω) y0 π
  have e2 : Pr (fun γ : (K0 × B) →ₗ[F] G => ∃ j ∈ JS, Spl x v κ ξ φ j.2 ω ∧ KR x κ W j.2 j.1 γ) ≤ al := by
    refine (union JS _ _ (fun j _ => ?_) _ fun _ h => h).trans b3.le
    split_ifs with h
    · exact (Pr_mono fun _ e => e.2).trans (Pr_KR x κ W _ _)
    · rw [Pr_false fun _ e => h e.1]
  have e3 : Pr (fun γ : (K0 × B) →ₗ[F] G => ∃ π ∈ Ls, candKilled x v κ a t0 W π 0 γ) ≤ 2 * w0 := by
    refine (union Ls _ w (fun π h => ?_) _ fun _ h => h).trans (light_sum Ls w hw0 (fun π h => ⟨w1 π, ?_⟩)
      (le_trans ?_ b2.le))
    · simpa [w, (mem_filter.1 h).2.1] using Pr_candKilled (G := G) x v κ a t0 W π 0
    · obtain ⟨h1, h2, -⟩ := mem_filter.1 h
      simpa [w, h2] using hL _ _ ((mC _).1 h1).2 h2
    · refine le_trans (le_of_eq (sum_congr rfl fun j hj => ?_)) (sum_le_sum_of_subset_of_nonneg
        (product_subset_product (filter_subset _ _) (filter_subset _ _) : Ls ×ˢ Ls ⊆ _) fun j _ _ => ?_)
      · have : Col ξ φ (cross j.1 j.2) ω := fit_col (mem_filter.1 (mem_product.1 hj).1).2.2
          (mem_filter.1 (mem_product.1 hj).2).2.2
        simp only [this, and_true]
      · split_ifs; exacts [mul_nonneg (w1 _) (w1 _), le_rfl]
  have e4 := (Pr_candKilled (G := G) x v κ a t0 W π0 D').trans
    (div_le_div_of_nonneg_right (wt_le _ hQ _ _ _) (by positivity))
  refine le_trans (Pr_mono ?_) (Pr_or (Pr_full x κ a t0 W (by omega)) (Pr_or e2 (Pr_or e3 e4)))
  rintro γ ⟨z, E, hE, hc, chk, hn⟩
  have kl := chk_kill chk
  rcases pinBound x v κ t t0 D' (ξ ω) (φ ω) y0 θ ψ y (H.gen ω) ht hθ hD ht0 E hE (by omega) W hW with
    h | ⟨ρ, h1, S0, h2, h3, h4, s, s', h5, h6⟩ | ⟨π, U, c1, c2, c3, c4, c5, c6, c7, c8, c9⟩
  · refine .inl ⟨E, hc, fun S hS hk => ?_⟩
    obtain ⟨T, a1, a2, a3⟩ := h S hS hk
    exact ⟨T, a2, a3, fun b hb => kl b (I_mono' x κ W (union_subset hS a1) hb)⟩
  · exact .inr (.inl ⟨⟨ρ, S0⟩, by simp [JS, h1, h3], ⟨s, mem_univ _, s', mem_univ _, h5, h6⟩, h4,
      fun b hb => kl b (I_mono' x κ W h2 hb)⟩)
  have hu : uu x v a π ≤ U.card := by
    have k1 := card_le_card (image_subset_image (f := x) c3)
    rw [card_image_of_injOn (Set.InjOn.mono (coe_subset.2 sdiff_subset) hE),
      card_sdiff_of_subset c1] at k1
    unfold uu
    omega
  have hC : π ∈ Cd := (mC _).2 ⟨c2, by omega⟩
  by_cases h : hv π
  · obtain rfl := u0 π hC h c4
    refine .inr (.inr (.inr ⟨U, hu, by omega, ?_, by rw [c6]; exact kl⟩))
    rw [c6]; exact c9 fun f => hn ⟨f, c4, c5⟩
  · exact .inr (.inr (.inl ⟨π, mem_filter.2 ⟨hC, h, c4⟩, U, hu, by omega, by rw [c6]; omega,
      by rw [c6]; exact kl⟩))
end Fixed

section Inst
variable {K0 : Type} [Field K0] [Algebra F K0] [Fintype K0] (Ξ : Finset K0) {t : ℕ}

lemma gen_of_minpoly {ξ : K0} (h : t ≤ (minpoly F ξ).natDegree) : Gen F ξ t := fun p h0 hp =>
  isUnit_iff_ne_zero.2 fun e => by
    have := natDegree_le_of_dvd (minpoly.dvd F ξ e) h0
    omega

lemma Pr_root {p : F[X]} (hp : p ≠ 0) {d : ℕ} (hd : p.natDegree ≤ d) :
    Pr (fun ξ : Ξ => aeval ξ.1 p = 0) ≤ d / (Ξ.card : ℚ) := by
  classical
  unfold Pr
  rw [Fintype.card_coe]
  gcongr
  refine (card_le_card_of_injOn (t := (p.aroots K0).toFinset) (fun ξ => ξ.1) (fun ξ h => ?_)
    Subtype.val_injective.injOn).trans ((Multiset.toFinset_card_le _).trans
      ((card_roots' _).trans (natDegree_map_le.trans hd)))
  have := ComposedSoundness.mf (mem_coe.1 h)
  simp [hp, this]

/-- ξ uniform in Ξ (degree ≥ t), φ uniform -/
theorem pin_uniform [DecidableEq R] (h : ∀ ξ ∈ Ξ, t ≤ (minpoly F ξ).natDegree) (d : ℕ) :
    PinGen F (fun ω : Ξ × (R → K0) => ω.1.1) (fun ω => ω.2) t d
      (d / (Ξ.card : ℚ) + 1 / Fintype.card K0) (1 / Fintype.card K0) := by
  have key : ∀ (b : R → F[X]) (ξ : K0), (∃ i, aeval ξ (b i) ≠ 0) →
      Pr (fun φ : R → K0 => ∑ i, φ i * aeval ξ (b i) = 0) ≤ 1 / Fintype.card K0 := fun b ξ ⟨i, hi⟩ => by
    have := ZerocheckDescent.batch_sound (w := fun i => aeval ξ (b i)) (y := 0) fun e => hi (congrFun e i)
    simp only [Pi.zero_apply, mul_zero, sum_const_zero] at this
    unfold ZerocheckDescent.Pr at this; unfold Pr; convert this
  refine ⟨fun ω => gen_of_minpoly (h _ ω.1.2), by positivity, fun b hb hd => ?_, fun b hd => ?_⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hb
    exact ComposedSoundness.Pr_step _ _ (by positivity) (Pr_root Ξ hi (hd i)) fun ξ e => key b ξ ⟨i, e⟩
  · rw [← zero_add (1 / _)]
    refine ComposedSoundness.Pr_step (fun _ => False) _ (by positivity) (Pr_false (by simp)).le fun ξ _ => ?_
    by_cases e : ∃ i, aeval ξ.1 (b i) ≠ 0
    · exact (Pr_mono fun _ h => h.2).trans (key b ξ e)
    · rw [Pr_false fun _ h => e h.1]; positivity

/-- φ_i = ξ^(m i), m = d+1 -/
theorem pin_powers (r : ℕ) (h : ∀ ξ ∈ Ξ, t ≤ (minpoly F ξ).natDegree) (d : ℕ) :
    PinGen F (fun ω : Ξ => ω.1) (fun ω (i : Fin r) => ω.1 ^ ((d + 1) * i)) t d
      ((r * (d + 1) : ℕ) / (Ξ.card : ℚ)) ((r * (d + 1) : ℕ) / (Ξ.card : ℚ)) := by
  have key : ∀ b : Fin r → F[X], b ≠ 0 → (∀ i, (b i).natDegree ≤ d) →
      Pr (fun ω : Ξ => ∑ i : Fin r, ω.1 ^ ((d + 1) * i) * aeval ω.1 (b i) = 0) ≤
        (r * (d + 1) : ℕ) / (Ξ.card : ℚ) := fun b hb hd => by
    refine le_trans (Pr_mono fun ω e => ?_)
      (Pr_root Ξ (p := ∑ i : Fin r, X ^ ((d + 1) * i) * b i) (fun e => hb ?_) ?_)
    · simpa [map_sum] using e
    · ext i j
      by_cases hj : d < j
      · exact coeff_eq_zero_of_natDegree_lt ((hd i).trans_lt hj)
      have := congrArg (coeff · ((d + 1) * i + j)) e
      simp only [finsetSum_coeff, coeff_X_pow_mul', coeff_zero] at this
      rw [sum_eq_single i (fun l _ hl => ?_) (by simp)] at this
      · simpa using this
      · split_ifs with c
        · refine coeff_eq_zero_of_natDegree_lt ((hd l).trans_lt ?_)
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hl) with g | g
          · have := Nat.mul_le_mul_left (d + 1) (Nat.succ_le_of_lt g)
            rw [Nat.mul_succ] at this; omega
          · have := Nat.mul_le_mul_left (d + 1) (Nat.succ_le_of_lt g)
            rw [Nat.mul_succ] at this; omega
        · rfl
    · refine natDegree_sum_le_of_forall_le _ _ fun i _ => natDegree_mul_le.trans ?_
      have := Nat.mul_le_mul_left (d + 1) (Nat.succ_le_of_lt i.2)
      have := hd i
      rw [natDegree_X_pow, mul_comm r]; rw [Nat.mul_succ] at *; omega
  refine ⟨fun ω => gen_of_minpoly (h _ ω.2), by positivity, key, fun b hd => ?_⟩
  by_cases hb : b = 0
  · rw [Pr_false fun _ ⟨⟨i, e⟩, _⟩ => e (by simp [hb])]; positivity
  · exact (Pr_mono fun _ h => h.2).trans (key b hb hd)

/-- the elements of degree t -/
noncomputable def Xi (F K0 : Type) [Field F] [Field K0] [Algebra F K0] [Fintype K0] (t : ℕ) : Finset K0 :=
  univ.filter fun ξ => t ≤ (minpoly F ξ).natDegree

def xiB (q t : ℕ) : ℕ := q ^ t - t / 2 * ∑ d ∈ range (t / 2 + 1), q ^ d

lemma xi_card (ht : finrank F K0 = t) : xiB (Fintype.card F) t ≤ (Xi F K0 t).card := by
  classical
  have : Module.Finite F K0 := Module.Finite.of_finite
  have c := card_filter_add_card_filter_not (s := (univ : Finset K0)) fun ξ => t ≤ (minpoly F ξ).natDegree
  rw [card_univ, Module.card_eq_pow_finrank (K := F), ht] at c
  set N := univ.filter fun ξ : K0 => ¬ t ≤ (minpoly F ξ).natDegree
  have hN : ∀ p ∈ N.image (minpoly F), p.Monic ∧ p.natDegree ≤ t / 2 := fun p hp => by
    obtain ⟨ξ, h, rfl⟩ := mem_image.1 hp
    have hi : IsIntegral F ξ := Algebra.IsIntegral.isIntegral ξ
    refine ⟨minpoly.monic hi, ?_⟩
    obtain ⟨e, he⟩ := minpoly.degree_dvd hi
    have h1 := (mem_filter.1 h).2
    rw [ht] at he
    have : 2 ≤ e := by
      rcases e with _ | _ | e <;> omega
    have := Nat.mul_le_mul_left (minpoly F ξ).natDegree this
    omega
  have k := card_le_mul_card_image (f := minpoly F) N (t / 2) fun p hp => by
    refine (card_le_card (t := (p.aroots K0).toFinset) fun ξ h => ?_).trans
      ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans (natDegree_map_le.trans (hN p hp).2)))
    have e := (mem_filter.1 h).2
    have := minpoly.aeval F ξ
    rw [e] at this
    simp [(hN p hp).1.ne_zero, this]
  have := k.trans (Nat.mul_le_mul_left _ (monic_card _ _ hN))
  unfold xiB Xi
  omega
end Inst
end DeepPin
#print axioms DeepPin.deep_pin_sound
#print axioms DeepPin.pin_uniform
#print axioms DeepPin.pin_powers
#print axioms DeepPin.xi_card
