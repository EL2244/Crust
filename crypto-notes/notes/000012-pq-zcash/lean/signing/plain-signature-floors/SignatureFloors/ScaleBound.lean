-- Part of the proof of the query bounds (definitions in ExperimentDefs).
import SignatureFloors.ExpectationTools
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors
namespace WindowBounds

lemma pi_prod {ι Z : Type} [Fintype ι] [Fintype Z] (μ : ι → Law Z) (g : ι → Z → ℝ) :
    ((Law.pi μ).E fun c => ∏ i, g i (c i)) = ∏ i, (μ i).E (g i) := by
  simp only [Law.E, Law.pi, ← prod_mul_distrib]
  rw [← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => univ) fun x y => (μ x).p y * g x y]

lemma ind_all {ι : Type} [Fintype ι] (p : ι → Prop) : ind (∀ i, p i) = ∏ i, ind (p i) := by
  by_cases h : ∀ i, p i
  · rw [ind_pos h, prod_eq_one fun i _ => ind_pos (h i)]
  · rw [ind_neg h]; push Not at h
    obtain ⟨i, hi⟩ := h
    exact (prod_eq_zero (mem_univ i) (ind_neg hi)).symm

lemma sum_mem {ι : Type} [Fintype ι] (A : Finset ι) : ∑ x, ind (x ∈ A) = A.card := by
  rw [card_eq_sum_ones, Nat.cast_sum, ← sum_subset (subset_univ A) fun x _ hx => ind_neg hx]
  exact sum_congr rfl fun x hx => by rw [ind_pos hx]; simp

lemma bern {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) (t : ℕ) : (1 + t * a) * (1 - a) ^ t ≤ 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hp : 0 ≤ (1 - a) ^ t := pow_nonneg (by linarith) _
    have : (1 + (t + 1) * a) * (1 - a) ≤ 1 + t * a := by
      have : (0 : ℝ) ≤ t := by positivity
      nlinarith [mul_nonneg this (mul_nonneg h0 h0)]
    rw [pow_succ]; push_cast; nlinarith

lemma a_pow {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) (t : ℕ) : a * (1 - a) ^ t ≤ 1 / (t + 1) := by
  have hp : 0 ≤ (1 - a) ^ t := pow_nonneg (by linarith) _
  rw [le_div_iff₀ (by positivity)]
  nlinarith [bern h0 h1 t]

lemma window {b c : ℝ} (hb : 0 < b) (hbc : b ≤ c) (hc : c ≤ 1) (s : Finset ℕ) :
    ∑ t ∈ s, 1 / (t : ℝ) * ((1 - b) ^ t - (1 - c) ^ t) ≤ Real.log (c / b) := by
  have h1 := Real.hasSum_pow_div_log_of_abs_lt_one (x := 1 - b) (abs_lt.2 ⟨by linarith, by linarith⟩)
  have h2 := Real.hasSum_pow_div_log_of_abs_lt_one (x := 1 - c) (abs_lt.2 ⟨by linarith, by linarith⟩)
  have h3 : HasSum (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) * ((1 - b) ^ (n + 1) - (1 - c) ^ (n + 1)))
      (Real.log (c / b)) := by
    convert h1.sub h2 using 1
    · funext n; push_cast; ring
    · rw [Real.log_div (by linarith) hb.ne']; simp; ring
  have h4 := (hasSum_nat_add_iff (f := fun t : ℕ => 1 / (t : ℝ) * ((1 - b) ^ t - (1 - c) ^ t)) 1).1 h3
  simp only [range_one, sum_singleton, pow_zero, sub_self, mul_zero, add_zero] at h4
  exact sum_le_hasSum s (fun t _ => mul_nonneg (by positivity)
    (sub_nonneg.2 (pow_le_pow_left₀ (by linarith) (by linarith) t))) h4

lemma harm {t0 : ℕ} (h0 : 1 ≤ t0) (n : ℕ) :
    Real.log ((t0 + n + 1) / t0) ≤ ∑ t ∈ Icc t0 (t0 + n), 1 / (t : ℝ) := by
  have step : ∀ x : ℝ, 0 < x → Real.log (x + 1) - Real.log x ≤ 1 / x := fun x hx => by
    rw [← Real.log_div (by positivity) hx.ne']
    have := Real.log_le_sub_one_of_pos (x := (x + 1) / x) (by positivity)
    have e : (x + 1) / x - 1 = 1 / x := by field_simp; ring
    linarith
  have ht : (0 : ℝ) < t0 := by exact_mod_cast h0
  rw [Real.log_div (by positivity) ht.ne']
  induction n with
  | zero => simpa using step t0 ht
  | succ n ih =>
    rw [← add_assoc, sum_Icc_succ_top (by omega)]
    have := step (t0 + n + 1) (by positivity)
    push_cast
    rw [← add_assoc]; linarith

lemma logsum {ι : Type} [Fintype ι] (b c : ι → ℝ) {v q : ℝ} (hv : 0 < v) (hq : 0 ≤ q)
    (h0 : ∀ x, 0 ≤ b x) (h1 : ∀ x, b x ≤ c x) (hB : ∑ x, b x ≤ v) (hC : ∑ x, c x ≤ q) :
    ∑ x, b x * Real.log (c x / b x) ≤ v * Real.log (1 + q / v) := by
  set l := 1 + q / v with hl
  have l0 : 0 < l := by positivity
  have k0 : 0 ≤ Real.log l - 1 + 1 / l := by
    have := Real.log_le_sub_one_of_pos (x := 1 / l) (by positivity)
    rw [one_div, Real.log_inv] at this; rw [one_div]; linarith
  have key : ∀ x, b x * Real.log (c x / b x) ≤ (Real.log l - 1 + 1 / l) * b x + 1 / l * c x := by
    intro x
    have hc0 := (h0 x).trans (h1 x)
    rcases (h0 x).eq_or_lt with h | h
    · rw [← h]; simp only [zero_mul, mul_zero, zero_add]; positivity
    · have hc : 0 < c x := h.trans_le (h1 x)
      have := Real.log_le_sub_one_of_pos (x := c x / b x / l) (by positivity)
      rw [Real.log_div (by positivity) l0.ne'] at this
      have e : b x * (c x / b x / l) = 1 / l * c x := by field_simp
      have p : 0 ≤ 1 / l * b x := by positivity
      nlinarith
  refine (sum_le_sum fun x _ => key x).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  have e : 1 / l * v + 1 / l * q = v := by rw [hl]; field_simp
  have := mul_le_mul_of_nonneg_left hB k0
  have := mul_le_mul_of_nonneg_left hC (show 0 ≤ 1 / l by positivity)
  nlinarith
end WindowBounds

variable {X Y M R0 R SK PK S : Type}
variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]
namespace Scheme
variable (sc : Scheme X Y M R0 R SK PK S)

def scQ (r : R0) (f : X → Y) (ρ : M × R) : Finset X :=
  ((sc.Sign (sc.sk r f) ρ.1 ρ.2).calls f).toFinset ∪ sc.V r f ρ f
def scb (r : R0) (f : X → Y) (x : X) : ℝ := sc.rho.E fun ρ => ind (x ∈ sc.V r f ρ f)
def scc (r : R0) (f : X → Y) (x : X) : ℝ := sc.rho.E fun ρ => ind (x ∈ sc.scQ r f ρ)
/-- bound on E[|W| given the world] at time t ≥ Q0 -/
def sce (t : ℕ) (r : R0) (f : X → Y) : ℝ :=
  1 + ∑ x, sc.scb r f x * ((1 - sc.scb r f x) ^ t - (1 - sc.scc r f x) ^ t)

lemma scb_nonneg (r f x) : 0 ≤ sc.scb r f x := Law.E_nonneg _ fun _ => ind_nonneg _
lemma scb_le (r f x) : sc.scb r f x ≤ sc.scc r f x :=
  Law.E_mono _ fun _ => ind_mono fun h => mem_union_right _ h
lemma scc_le (r f x) : sc.scc r f x ≤ 1 := Law.E_le _ fun _ => ind_le_one _

lemma sc_miss (pa : Par) (B : M × R → Prop) :
    ((Law.pi fun _ : pa.Idx => sc.cellLaw pa.k).E fun c => ind (∀ i, ¬ B (c (.inl i)).1))
      = (1 - sc.rho.E fun ρ => ind (B ρ)) ^ pa.t := by
  let g : pa.Idx → Cell X M R pa.k → ℝ := fun i c => match i with
    | .inl _ => ind (¬ B c.1)
    | .inr _ => 1
  have := WindowBounds.pi_prod (fun _ : pa.Idx => sc.cellLaw pa.k) g
  simp only [Fintype.prod_sum_type, g, prod_const_one, mul_one, Law.E_const] at this
  simp only [WindowBounds.ind_all]
  rw [this]
  simp only [prod_const, card_univ, Fintype.card_fin, cell_E, Law.E_const,
    ind_not, Law.E_sub]

/-- per world: E|W| ≤ sce -/
lemma sc_W {Q0 qS v : ℕ} (hb : sc.Bounds Q0 qS v) (pa : Par) (ht : Q0 ≤ pa.t) (r : R0) (f : X → Y) :
    ((Law.pi fun _ : pa.Idx => sc.cellLaw pa.k).E fun c => sc.rho.E fun ρ =>
      ((sc.W (pa := pa) (r, f, c) ρ).card : ℝ)) ≤ sc.sce pa.t r f := by
  set G := ((sc.Gen r).calls f).toFinset with hG
  have hGc : (G.card : ℝ) ≤ pa.t := by
    exact_mod_cast ((List.toFinset_card_le _).trans ((hb.gen r).len f)).trans ht
  calc _ ≤ (Law.pi fun _ : pa.Idx => sc.cellLaw pa.k).E fun c => ∑ x, sc.scb r f x *
          ((ind (x ∈ G) * ind (∀ i, ¬ x ∈ sc.V r f (c (.inl i)).1 f)
            + ind (∀ i, ¬ x ∈ sc.V r f (c (.inl i)).1 f))
            - ind (∀ i, ¬ x ∈ sc.scQ r f (c (.inl i)).1)) := by
        refine Law.E_mono _ fun c => ?_
        simp only [scb, ← Law.E_mul', ← Law.E_sum, ← WindowBounds.sum_mem]
        refine Law.E_mono _ fun ρ => sum_le_sum fun x _ => ?_
        have m1 : ind (∀ i, ¬ x ∈ sc.scQ r f (c (.inl i)).1)
            ≤ ind (∀ i, ¬ x ∈ sc.V r f (c (.inl i)).1 f) :=
          ind_mono fun h i hx => h i (mem_union_right _ hx)
        by_cases hx : x ∈ sc.W (pa := pa) (r, f, c) ρ
        · obtain ⟨h1, h2⟩ := mem_inter.1 hx
          obtain ⟨h2, h3⟩ := mem_sdiff.1 h2
          have h4 : ∀ i, ¬ x ∈ sc.V r f (c (.inl i)).1 f :=
            fun i hi => h3 (mem_biUnion.2 ⟨i, mem_univ _, hi⟩)
          have h1' : x ∈ sc.V r f ρ f := h1
          rw [ind_pos hx, ind_pos h1', ind_pos h4]
          rcases mem_union.1 h2 with h | h
          · have h' : x ∈ G := h
            rw [ind_pos h']
            linarith [ind_le_one (∀ i, ¬ x ∈ sc.scQ r f (c (.inl i)).1)]
          · obtain ⟨a, ha, hxa⟩ := mem_biUnion.1 h
            have ha := (mem_filter.1 ha).2
            rcases a with i | a
            · rw [ind_neg (p := ∀ i, ¬ x ∈ sc.scQ r f (c (.inl i)).1) fun H => H i hxa]
              linarith [ind_nonneg (x ∈ G)]
            · simp [Par.early] at ha
        · rw [ind_neg hx]
          refine mul_nonneg (ind_nonneg _) ?_
          linarith [mul_nonneg (ind_nonneg (x ∈ G)) (ind_nonneg (∀ i, ¬ x ∈ sc.V r f (c (.inl i)).1 f))]
    _ = ∑ x, (ind (x ∈ G) * (sc.scb r f x * (1 - sc.scb r f x) ^ pa.t)
          + sc.scb r f x * ((1 - sc.scb r f x) ^ pa.t - (1 - sc.scc r f x) ^ pa.t)) := by
        rw [Law.E_sum]
        refine sum_congr rfl fun x _ => ?_
        rw [Law.E_mul, Law.E_sub, Law.E_add, Law.E_mul, sc.sc_miss pa fun ρ => x ∈ sc.V r f ρ f,
          sc.sc_miss pa fun ρ => x ∈ sc.scQ r f ρ]
        simp only [scb, scc]; ring
    _ ≤ _ := by
        rw [sum_add_distrib, sce]
        refine add_le_add_left ?_ _
        refine (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (WindowBounds.a_pow (sc.scb_nonneg r f x)
          ((sc.scb_le r f x).trans (sc.scc_le r f x)) _) (ind_nonneg _)).trans ?_
        rw [← sum_mul, WindowBounds.sum_mem, mul_one_div, div_le_one (by positivity)]; linarith

/-- per world: Pr[|W| > k] ≤ sce / k -/
lemma sc_big {Q0 qS v : ℕ} (hb : sc.Bounds Q0 qS v) (pa : Par) (ht : Q0 ≤ pa.t) (hk : 1 ≤ pa.k)
    (r : R0) (f : X → Y) :
    ((Law.pi fun _ : pa.Idx => sc.cellLaw pa.k).E fun c => sc.rho.E fun ρ =>
      ind (pa.k < (sc.W (pa := pa) (r, f, c) ρ).card)) ≤ sc.sce pa.t r f / pa.k := by
  have hk' : (0 : ℝ) < pa.k := by exact_mod_cast hk
  rw [le_div_iff₀ hk', ← Law.E_mul']
  refine le_trans (Law.E_mono _ fun c => ?_) (sc.sc_W hb pa ht r f)
  rw [← Law.E_mul']
  refine Law.E_mono _ fun ρ => ?_
  by_cases h : pa.k < (sc.W (pa := pa) (r, f, c) ρ).card
  · rw [ind_pos h, one_mul]; exact_mod_cast h.le
  · rw [ind_neg h, zero_mul]; positivity

lemma sc_Z {t0 : ℕ} (h0 : 1 ≤ t0) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    Λ ≤ ∑ t ∈ Icc t0 ⌈t0 * Real.exp Λ⌉₊, 1 / (t : ℝ) := by
  have ht : (0 : ℝ) < t0 := by exact_mod_cast h0
  have h1 := Nat.le_ceil (t0 * Real.exp Λ)
  have h2 : t0 ≤ ⌈t0 * Real.exp Λ⌉₊ := by
    have : (t0 : ℝ) ≤ t0 * Real.exp Λ := le_mul_of_one_le_right ht.le (Real.one_le_exp hΛ)
    exact_mod_cast this.trans h1
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le h2
  rw [hn] at h1 ⊢
  refine le_trans ?_ (WindowBounds.harm h0 n)
  rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ ht]
  push_cast at h1; linarith

/-- per world: the 1/t-average of sce / k is at most η/4 -/
lemma sc_avg {Q0 qS v q : ℕ} (hb : sc.Bounds Q0 qS v) (hv : 1 ≤ v) (hq : qS + v ≤ q) {η Λ : ℝ}
    (hη : 0 < η) (hΛ : 0 < Λ) (s : Finset ℕ) (hs : Λ ≤ ∑ t ∈ s, 1 / (t : ℝ)) (r : R0) (f : X → Y) :
    ∑ t ∈ s, 1 / (t : ℝ) * (sc.sce t r f / kP q v η Λ) ≤ η / 4 * ∑ t ∈ s, 1 / (t : ℝ) := by
  set Z := ∑ t ∈ s, 1 / (t : ℝ) with hZ
  have hv' : (0 : ℝ) < v := by exact_mod_cast hv
  set u := v * Real.log (1 + q / v) with hu
  have u0 : 0 ≤ u := mul_nonneg hv'.le (Real.log_nonneg (by
    have : (0 : ℝ) ≤ q / v := by positivity
    linarith))
  have hk : 4 / η * (u / Λ + 1) ≤ kP q v η Λ := Nat.le_ceil _
  have hk0 : (0 : ℝ) < kP q v η Λ := lt_of_lt_of_le (by positivity) hk
  have h1 : ∑ t ∈ s, 1 / (t : ℝ) * sc.sce t r f ≤ Z + u := by
    simp only [sce, mul_add, mul_one, sum_add_distrib, mul_sum]
    refine add_le_add_right ?_ _
    rw [sum_comm]
    refine le_trans (sum_le_sum fun x _ => ?_) (WindowBounds.logsum (sc.scb r f) (sc.scc r f) hv'
      (by positivity) (sc.scb_nonneg r f) (sc.scb_le r f) ?_ ?_)
    · rcases (sc.scb_nonneg r f x).eq_or_lt with h | h
      · simp [← h]
      · simp only [mul_left_comm _ (sc.scb r f x), ← mul_sum]
        exact mul_le_mul_of_nonneg_left (WindowBounds.window h (sc.scb_le r f x) (sc.scc_le r f x) s) h.le
    · simp only [scb, ← Law.E_sum, WindowBounds.sum_mem]
      exact Law.E_le _ fun ρ => by exact_mod_cast sc.V_card hb ..
    · simp only [scc, ← Law.E_sum, WindowBounds.sum_mem]
      refine Law.E_le _ fun ρ => ?_
      exact_mod_cast (card_union_le _ _).trans (le_trans (add_le_add ((List.toFinset_card_le _).trans
        ((hb.sign _ _ _).len _)) (sc.V_card hb ..)) hq)
  simp only [← mul_div_assoc]
  rw [← sum_div, div_le_iff₀ hk0]
  have h2 : u ≤ u / Λ * Z := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hΛ]; exact mul_le_mul_of_nonneg_left hs u0
  have h3 := mul_le_mul_of_nonneg_left hk (show 0 ≤ η / 4 * Z by
    have : 0 ≤ Z := hΛ.le.trans hs
    positivity)
  have e : η / 4 * Z * (4 / η * (u / Λ + 1)) = u / Λ * Z + Z := by field_simp
  linarith

theorem scale {Q0 qS v q : ℕ} (hb : sc.Bounds Q0 qS v) (hv : 1 ≤ v) (hq : qS + v ≤ q) {η δ Λ : ℝ}
    (hη : 0 < η) (hΛ : 0 < Λ) (hδ : δ ≤ sc.prGoodWorld η) {t0 : ℕ} (h0 : 1 ≤ t0)
    (hQ : Q0 ≤ t0) (hk : 1 ≤ kP q v η Λ) :
    ∃ t ∈ Icc t0 ⌈t0 * Real.exp Λ⌉₊, ∀ pa : Par, pa.t = t → pa.k = kP q v η Λ →
      η * δ / 2 ≤ sc.gam pa := by
  have hs := sc_Z h0 hΛ.le
  set s := Icc t0 ⌈t0 * Real.exp Λ⌉₊
  set Z := ∑ t ∈ s, 1 / (t : ℝ) with hZ
  let I : R0 → (X → Y) → ℝ := fun r f => ind (η ≤ sc.rho.E fun ρ => ind (sc.Acc r f ρ f))
  let g : ℕ → ℝ := fun t => sc.EW fun r f => I r f * (η - sc.sce t r f / kP q v η Λ)
  have hne : s.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.1 h] at hZ
    simp only [sum_empty] at hZ; linarith
  have hsum : ∑ t ∈ s, 1 / (t : ℝ) * (η * δ / 2) ≤ ∑ t ∈ s, 1 / (t : ℝ) * g t := by
    have Z0 : 0 ≤ Z := hΛ.le.trans hs
    rw [← sum_mul]
    calc Z * (η * δ / 2) ≤ (η / 2 * Z) * sc.prGoodWorld η := by
          have := mul_le_mul_of_nonneg_left hδ (show 0 ≤ η / 2 * Z by positivity); linarith
      _ ≤ _ := by
          simp only [g, prGoodWorld, EW, ← Law.E_mul, ← Law.E_sum]
          refine Law.E_mono _ fun r => Law.E_mono _ fun f => ?_
          have h1 := sc.sc_avg hb hv hq hη hΛ s hs r f
          simp only [mul_left_comm _ (I r f), ← mul_sum, mul_sub (1 / (_ : ℝ)), sum_sub_distrib,
            ← sum_mul]
          rw [mul_comm]
          refine mul_le_mul_of_nonneg_left ?_ (ind_nonneg _)
          rw [← hZ] at h1 ⊢
          nlinarith [mul_nonneg hη.le Z0]
  obtain ⟨t, ht, hg⟩ := exists_le_of_sum_le hne hsum
  have ht0 := (mem_Icc.1 ht).1
  have htp : (0 : ℝ) < 1 / t := by
    have : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
    positivity
  refine ⟨t, ht, fun pa e1 e2 => (le_of_mul_le_mul_left hg htp).trans ?_⟩
  rw [gam, Ef, PO_E]
  refine Law.E_mono _ fun r => Law.E_mono _ fun f => ?_
  by_cases hI : η ≤ sc.rho.E fun ρ => ind (sc.Acc r f ρ f)
  · have h2 := sc.sc_big hb pa (by omega) (by omega) r f
    have h3 : sc.sce pa.t r f / pa.k = sc.sce t r f / kP q v η Λ := by rw [e1, e2]
    simp only [I, ind_pos hI, one_mul]
    refine le_trans (b := (Law.pi fun _ : pa.Idx => sc.cellLaw pa.k).E fun c => sc.rho.E fun ρ =>
      ind (sc.Acc r f ρ f) - ind (pa.k < (sc.W (pa := pa) (r, f, c) ρ).card)) ?_
      (Law.E_mono _ fun c => Law.E_mono _ fun ρ => ?_)
    · simp only [Law.E_sub, Law.E_const]; linarith
    · by_cases hb : pa.k < (sc.W (pa := pa) (r, f, c) ρ).card
      · rw [ind_pos hb]; linarith [ind_le_one (sc.Acc r f ρ f), ind_nonneg (sc.good (pa := pa) (r, f, c) ρ)]
      · rw [ind_neg hb, sub_zero]; exact ind_mono fun h => ⟨h, not_lt.1 hb⟩
  · simp only [I, ind_neg hI, zero_mul]
    exact Law.E_nonneg _ fun _ => Law.E_nonneg _ fun _ => ind_nonneg _
end Scheme
end PlainSigFloors
