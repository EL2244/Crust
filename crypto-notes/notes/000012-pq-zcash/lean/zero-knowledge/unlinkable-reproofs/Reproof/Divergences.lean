import Reproof.Expectations
/-! KL in variational form (DV), chain rule, Pinsker, the adaptive game. -/
open Finset Classical
noncomputable section
namespace Reproofs
open Law
variable {α β γ : Type}

theorem log_lower {x : ℝ} (hx : 0 < x) :
    (5 * x ^ 2 - 4 * x - 1) / (2 * x ^ 2 + 4 * x) ≤ Real.log x := by
  set g : ℝ → ℝ := fun y => Real.log y - (5 * y ^ 2 - 4 * y - 1) / (2 * y ^ 2 + 4 * y) with hg
  have hd : ∀ y : ℝ, 0 < y → HasDerivAt g ((y - 1) ^ 3 / (y ^ 2 * (y + 2) ^ 2)) y := by
    intro y hy
    have h1 : HasDerivAt (fun y : ℝ => 5 * y ^ 2 - 4 * y - 1) (10 * y - 4) y := by
      have := (((hasDerivAt_pow 2 y).const_mul 5).sub ((hasDerivAt_id y).const_mul 4)).sub_const 1
      convert this using 1
      · ext; simp
      · simp; ring
    have h2 : HasDerivAt (fun y : ℝ => 2 * y ^ 2 + 4 * y) (4 * y + 4) y := by
      have := (((hasDerivAt_pow 2 y).const_mul 2).add ((hasDerivAt_id y).const_mul 4))
      convert this using 1
      · ext; simp
      · simp; ring
    have hne : 2 * y ^ 2 + 4 * y ≠ 0 := by positivity
    have := (Real.hasDerivAt_log hy.ne').sub (h1.div h2 hne)
    convert this using 1
    have h3 : y + 2 ≠ 0 := by positivity
    have h4 : 2 * y ^ 2 + 4 * y = 2 * y * (y + 2) := by ring
    rw [h4]
    field_simp
    ring
  have g1 : g 1 = 0 := by simp [hg]; norm_num
  suffices 0 ≤ g x by simpa [hg] using this
  rcases lt_trichotomy x 1 with h | h | h
  · obtain ⟨c, hc, hs⟩ := exists_hasDerivAt_eq_slope g _ h
      (fun y hy => (hd y (lt_of_lt_of_le hx hy.1)).continuousAt.continuousWithinAt)
      (fun y hy => hd y (lt_trans hx hy.1))
    have hc0 : 0 < c := lt_trans hx hc.1
    have : (c - 1) ^ 3 / (c ^ 2 * (c + 2) ^ 2) ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
      have : c - 1 ≤ 0 := by linarith [hc.2]
      nlinarith [sq_nonneg (c - 1)]
    rw [hs, g1, div_nonpos_iff] at this
    rcases this with h' | h' <;> linarith [h'.1, h'.2]
  · rw [h, g1]
  · obtain ⟨c, hc, hs⟩ := exists_hasDerivAt_eq_slope g _ h
      (fun y hy => (hd y (lt_of_lt_of_le one_pos hy.1)).continuousAt.continuousWithinAt)
      (fun y hy => hd y (lt_trans one_pos hy.1))
    have hc0 : 0 < c - 1 := by linarith [hc.1]
    have : 0 ≤ (c - 1) ^ 3 / (c ^ 2 * (c + 2) ^ 2) := by positivity
    rw [hs, g1, div_nonneg_iff] at this
    rcases this with h' | h' <;> linarith [h'.1, h'.2]

theorem pinsker_pt {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hac : q = 0 → p = 0) :
    (p - q) ^ 2 ≤ ((2 * p + 4 * q) / 3) * (p * Real.log (p / q) - p + q) ∧
      0 ≤ p * Real.log (p / q) - p + q := by
  rcases hp.eq_or_lt with rfl | hp'
  · simp; constructor <;> nlinarith [sq_nonneg q]
  have hq' : 0 < q := lt_of_le_of_ne hq (fun h => hp'.ne' (hac h.symm))
  have h := log_lower (div_pos hp' hq')
  have e : (5 * (p / q) ^ 2 - 4 * (p / q) - 1) / (2 * (p / q) ^ 2 + 4 * (p / q))
      = (5 * p ^ 2 - 4 * p * q - q ^ 2) / (p * (2 * p + 4 * q)) := by
    field_simp
  rw [e, div_le_iff₀ (by positivity)] at h
  have h1 : (p - q) ^ 2 ≤ ((2 * p + 4 * q) / 3) * (p * Real.log (p / q) - p + q) := by nlinarith
  refine ⟨h1, ?_⟩
  have hpos : 0 < (2 * p + 4 * q) / 3 := by positivity
  exact nonneg_of_mul_nonneg_right (le_trans (sq_nonneg _) h1) hpos

/-- Donsker-Varadhan form of KL(p ‖ q) ≤ δ -/
def DV (p q : Law α) (δ : ℝ) : Prop := ∀ ψ, p.E ψ ≤ δ + Real.log (q.E fun a => Real.exp (ψ a))

theorem jensen_exp (μ : Law α) (ψ : α → ℝ) : μ.E ψ ≤ Real.log (μ.E fun a => Real.exp (ψ a)) := by
  rw [Real.le_log_iff_exp_le (μ.E_pos fun a => Real.exp_pos _)]
  have h := μ.E_mono (f := fun a => Real.exp (μ.E ψ) * (ψ a - μ.E ψ + 1))
    (g := fun a => Real.exp (ψ a)) fun a => by
      have e : Real.exp (ψ a) = Real.exp (μ.E ψ) * Real.exp (ψ a - μ.E ψ) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [e]; exact mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le
  rw [E_mul, E_add, E_sub] at h; simpa using h

theorem supp_sub {p q : Law α} (h : ∀ a, q.w a = 0 → p.w a = 0) : p.w.support ⊆ q.w.support :=
  fun a ha => Finsupp.mem_support_iff.mpr fun e => Finsupp.mem_support_iff.mp ha (h a e)

theorem KLle.dv {p q : Law α} {δ : ℝ} (h : KLle p q δ) : DV p q δ := by
  intro ψ
  have j := jensen_exp p fun a => ψ a - Real.log (p.w a / q.w a)
  have b : (p.E fun a => Real.exp (ψ a - Real.log (p.w a / q.w a)))
      ≤ q.E fun a => Real.exp (ψ a) := by
    rw [p.E_sup _ (supp_sub h.1)]
    refine sum_le_sum fun a ha => ?_
    have hq := q.w_pos (Finsupp.mem_support_iff.mp ha)
    rcases (p.nonneg a).eq_or_lt with e | hp
    · rw [← e, zero_mul]; positivity
    · rw [Real.exp_sub, Real.exp_log (div_pos hp hq)]; apply le_of_eq; field_simp
  have c := Real.log_le_log (p.E_pos fun a => Real.exp_pos _) b
  rw [E_sub] at j
  linarith [h.2]

theorem DV.kl {p q : Law α} {δ : ℝ} (h : DV p q δ) : KLle p q δ := by
  have ac : ∀ a, q.w a = 0 → p.w a = 0 := by
    intro a ha
    by_contra hp
    have := h fun b => if b = a then (δ + 1) / p.w a else 0
    rw [E_ind p a fun _ => (δ + 1) / p.w a, mul_div_cancel₀ _ hp,
      q.E_congr' (g := fun _ => 1) (fun b hb => by
        have : b ≠ a := fun e => hb (e ▸ ha)
        simp [this])] at this
    simp at this; linarith
  refine ⟨ac, le_of_forall_pos_le_add fun ε hε => ?_⟩
  have := h fun a => if p.w a = 0 then Real.log ε else Real.log (p.w a / q.w a)
  rw [p.E_congr' (g := fun a => Real.log (p.w a / q.w a)) (fun a ha => by simp [ha])] at this
  have b : (q.E fun a => Real.exp (if p.w a = 0 then Real.log ε else Real.log (p.w a / q.w a)))
      ≤ 1 + ε := by
    have e : (q.E fun a => p.w a / q.w a) = 1 := by
      rw [← p.E_const 1, p.E_sup _ (supp_sub ac)]
      exact sum_congr rfl fun a ha => by
        have := Finsupp.mem_support_iff.mp ha; field_simp
    rw [← e, ← q.E_const ε, ← E_add, E_const]
    refine q.E_mono' fun a ha => ?_
    by_cases hp : p.w a = 0
    · simp [hp, Real.exp_log hε]
    · simp only [hp, ite_false]; rw [Real.exp_log (div_pos (p.w_pos hp) (q.w_pos ha))]; linarith
  have c := Real.log_le_sub_one_of_pos (q.E_pos fun a => Real.exp_pos
    (if p.w a = 0 then Real.log ε else Real.log (p.w a / q.w a)))
  linarith

theorem DV.refl (p : Law α) : DV p p 0 := fun ψ => by simpa using jensen_exp p ψ
theorem DV.mono {p q : Law α} {a b : ℝ} (h : DV p q a) (hab : a ≤ b) : DV p q b :=
  fun ψ => (h ψ).trans (by linarith)
theorem DV.nonneg {p q : Law α} {a : ℝ} (h : DV p q a) : 0 ≤ a := by simpa using h fun _ => 0

/-- chain rule with convexity: the second kernel may read only g of the first draw -/
theorem DV.chain {μ : Law α} {g : α → β} {ν : Law β} {a : ℝ} (h : DV (μ.map g) ν a)
    {f : α → Law γ} {f' : β → Law γ} {e : α → ℝ} (hf : ∀ x, μ.w x ≠ 0 → DV (f x) (f' (g x)) (e x)) :
    DV (μ.bind f) (ν.bind f') (a + μ.E e) := by
  intro ψ
  have h1 := μ.E_mono' fun x hx => hf x hx ψ
  have h2 := h fun y => Real.log ((f' y).E fun c => Real.exp (ψ c))
  simp only [fun y => Real.exp_log ((f' y).E_pos fun c => Real.exp_pos (ψ c)), E_map] at h2
  rw [E_add] at h1
  simp only [E_bind]; linarith

theorem map_id' (μ : Law α) : μ.map (fun a => a) = μ := ext_E fun f => by simp
theorem DV.bind {μ ν : Law α} {a : ℝ} (h : DV μ ν a) {f f' : α → Law γ} {e : α → ℝ}
    (hf : ∀ x, μ.w x ≠ 0 → DV (f x) (f' x) (e x)) : DV (μ.bind f) (ν.bind f') (a + μ.E e) :=
  DV.chain (g := fun a => a) (by rwa [map_id']) hf
theorem DV.bindR (μ : Law α) {f f' : α → Law γ} {e : α → ℝ}
    (hf : ∀ x, μ.w x ≠ 0 → DV (f x) (f' x) (e x)) : DV (μ.bind f) (μ.bind f') (μ.E e) := by
  simpa using (DV.refl μ).bind hf
theorem DV.bindL {μ ν : Law α} {a : ℝ} (h : DV μ ν a) (f : α → Law γ) :
    DV (μ.bind f) (ν.bind f) a := by simpa using h.bind fun x _ => DV.refl (f x)
theorem DV.map {μ ν : Law α} {a : ℝ} (h : DV μ ν a) (g : α → γ) : DV (μ.map g) (ν.map g) a :=
  h.bindL _
theorem bind_const (μ : Law α) (ν : Law γ) : (μ.bind fun _ => ν) = ν := ext_E fun f => by simp
theorem DV.mix (μ : Law α) {f : α → Law γ} {ν : Law γ} {e : α → ℝ}
    (hf : ∀ x, μ.w x ≠ 0 → DV (f x) ν (e x)) : DV (μ.bind f) ν (μ.E e) := by
  have := DV.bindR μ (f' := fun _ => ν) hf; rwa [bind_const] at this

theorem DV.pi {ι : Type} [Fintype ι] {A : ι → Type} {p q : ∀ i, Law (A i)} {e : ι → ℝ}
    (h : ∀ i, DV (p i) (q i) (e i)) : DV (Law.pi p) (Law.pi q) (∑ i, e i) := by
  refine KLle.dv ⟨fun x hx => ?_, ?_⟩
  · obtain ⟨i, -, hi⟩ := prod_eq_zero_iff.mp hx
    exact prod_eq_zero (mem_univ i) ((h i).kl.1 _ hi)
  · rw [E_congr' _ (g := fun x => ∑ i, Real.log ((p i).w (x i) / (q i).w (x i))), E_sum]
    · refine sum_le_sum fun i _ => ?_
      rw [E_pi_coord p i fun a => Real.log ((p i).w a / (q i).w a)]; exact (h i).kl.2
    · intro x hx
      have hp := fun i => prod_ne_zero_iff.mp hx i (mem_univ i)
      rw [w_pi, w_pi, ← prod_div_distrib, Real.log_prod]
      exact fun i _ => div_ne_zero (hp i) fun e => hp i ((h i).kl.1 _ e)

theorem DV.of_chi2 {p q : Law α} (ac : ∀ a, q.w a = 0 → p.w a = 0) : DV p q (chi2 p q) := by
  refine KLle.dv ⟨ac, ?_⟩
  have e : chi2 p q = ∑ a ∈ q.w.support, ((p.w a - q.w a) ^ 2 / q.w a + (p.w a * 1 - q.w a)) := by
    rw [sum_add_distrib, sum_sub_distrib, ← p.E_sup _ (supp_sub ac), q.sum_w]; simp [chi2]
  rw [e, p.E_sup _ (supp_sub ac)]
  refine sum_le_sum fun a ha => ?_
  have hq := q.w_pos (Finsupp.mem_support_iff.mp ha)
  rcases (p.nonneg a).eq_or_lt with h1 | h1
  · rw [← h1]; apply le_of_eq; field_simp; simp
  calc _ ≤ p.w a * (p.w a / q.w a - 1) :=
        mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos h1 hq)) h1.le
    _ = _ := by field_simp; ring

theorem DV.pinsker {p q : Law α} {δ : ℝ} (h : DV p q δ) (ψ : α → ℝ) (h0 : ∀ a, 0 ≤ ψ a)
    (h1 : ∀ a, ψ a ≤ 1) : |p.E ψ - q.E ψ| ≤ Real.sqrt (δ / 2) := by
  obtain ⟨ac, kl⟩ := h.kl
  have cs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul q.w.support
    (r := fun x => p.w x * (2 * ψ x - 1) - q.w x * (2 * ψ x - 1))
    (f := fun x => p.w x * (2 / 3) + q.w x * (4 / 3))
    (g := fun x => p.w x * (Real.log (p.w x / q.w x) - 1) + q.w x)
    (fun x _ => by have := p.nonneg x; have := q.nonneg x; positivity)
    (fun x _ => by have := (pinsker_pt (p.nonneg x) (q.nonneg x) (ac x)).2; linarith)
    (fun x _ => by
      have := (pinsker_pt (p.nonneg x) (q.nonneg x) (ac x)).1
      have h2 : (2 * ψ x - 1) ^ 2 ≤ 1 := by nlinarith [h0 x, h1 x]
      have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (p.w x - q.w x))
      nlinarith)
  simp only [sum_add_distrib, sum_sub_distrib, ← p.E_sup _ (supp_sub ac),
    ← q.E_sup _ subset_rfl, q.sum_w, E_sub, E_mul, E_const] at cs
  apply Real.abs_le_sqrt
  nlinarith

theorem SD_le {p q : Law α} {ε : ℝ}
    (h : ∀ ψ : α → ℝ, (∀ a, 0 ≤ ψ a) → (∀ a, ψ a ≤ 1) → q.E ψ - p.E ψ ≤ ε) : SD p q ≤ ε := by
  have := h (fun a => if p.w a ≤ q.w a then 1 else 0) (fun a => by split_ifs <;> norm_num)
    (fun a => by split_ifs <;> norm_num)
  have e : ∀ a, |p.w a - q.w a| = q.w a * (2 * (if p.w a ≤ q.w a then 1 else 0) - 1)
      - p.w a * (2 * (if p.w a ≤ q.w a then 1 else 0) - 1) := fun a => by
    split_ifs with c
    · rw [abs_of_nonpos (by linarith)]; ring
    · rw [abs_of_nonneg (by linarith)]; ring
  simp only [SD, e, sum_sub_distrib, ← p.E_sup _ subset_union_left,
    ← q.E_sup _ subset_union_right, E_sub, E_mul, E_const]
  linarith

theorem le_SD (p q : Law α) (ψ : α → ℝ) (h0 : ∀ a, 0 ≤ ψ a) (h1 : ∀ a, ψ a ≤ 1) :
    |p.E ψ - q.E ψ| ≤ SD p q := by
  have e : p.E ψ - q.E ψ = (∑ a ∈ p.w.support ∪ q.w.support,
      (p.w a * (2 * ψ a - 1) - q.w a * (2 * ψ a - 1))) / 2 := by
    simp only [sum_sub_distrib, ← p.E_sup _ subset_union_left,
      ← q.E_sup _ subset_union_right, E_sub, E_mul, E_const]; ring
  rw [e, abs_div, abs_two, SD]
  refine div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_))
    (by norm_num)
  rw [← sub_mul, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨by linarith [h0 a], by linarith [h1 a]⟩)

theorem DV.adv {p q : Law Bool} {δ : ℝ} (h : DV p q δ) : adv p q ≤ Real.sqrt (δ / 2) := by
  unfold Reproofs.adv; rw [w_eq, w_eq]
  exact h.pinsker _ (fun a => by split_ifs <;> norm_num) (fun a => by split_ifs <;> norm_num)

theorem adv_tri (p q r : Law Bool) : adv p r ≤ adv p q + adv r q := by
  unfold adv; rw [abs_sub_comm (r.w true)]; exact abs_sub_le _ _ _

theorem two_sqrt (δ : ℝ) : Real.sqrt (δ / 2) + Real.sqrt (δ / 2) = Real.sqrt (2 * δ) := by
  rw [show 2 * δ = 2 ^ 2 * (δ / 2) by ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  ring

theorem adv_two {p q r : Law Bool} {δ : ℝ} (h : DV p r δ) (h' : DV q r δ) :
    adv p q ≤ Real.sqrt (2 * δ) := by
  rw [← two_sqrt]; exact (adv_tri p r q).trans (add_le_add h.adv h'.adv)

theorem play_dv {Req Ans : Type} (A : Adversary Req Ans) {O O' : Req → Law Ans} {ε : ℝ}
    (hε : 0 ≤ ε) (h : ∀ rq, DV (O rq) (O' rq) ε) (Q : ℕ) :
    ∀ hist, DV (A.play O Q hist) (A.play O' Q hist) (Q * ε) := by
  induction Q with
  | zero => intro hist; simpa [Adversary.play] using DV.refl _
  | succ Q ih =>
    intro hist
    simp only [Adversary.play]
    refine (DV.bindR _ (e := fun _ => ((Q + 1 : ℕ) : ℝ) * ε) fun o _ => ?_).mono (by simp)
    cases o with
    | none => simp only [Option.elim_none]; exact (DV.refl _).mono (by positivity)
    | some rq =>
      simp only [Option.elim_some]
      exact ((h rq).bind (e := fun _ => Q * ε) fun a _ => ih _).mono (by simp; linarith)
end Reproofs
