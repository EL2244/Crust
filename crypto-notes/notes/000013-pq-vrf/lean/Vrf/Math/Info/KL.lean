import LowerBounds.Common.Entropy
/-! # Kullback-Leibler divergence on finite types

Distributions are real weights (`LowerBounds.Entropy.IsProb`), and everything is in nats. The root is the
Donsker-Varadhan inequality `dv`; the rest follows from it. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Vrf.Math.Info
open Finset Real LowerBounds.Entropy
open scoped Classical

variable {α β γ : Type*} [Fintype α] [Fintype β] {p q : α → ℝ}

/-- The divergence of `p` from `q` in nats. It is meant for `AC p q`. -/
def kl (p q : α → ℝ) : ℝ := ∑ a, p a * log (p a / q a)
/-- What `p` can draw, `q` can draw. -/
def AC (p q : α → ℝ) : Prop := ∀ a, 0 < p a → 0 < q a
/-- The weight of an event. -/
def prob (p : α → ℝ) (E : α → Prop) : ℝ := ∑ a, if E a then p a else 0
/-- Draw `a` from `p`, then `b` from `K a`, and keep both. -/
def joint (p : α → ℝ) (K : α → β → ℝ) : α × β → ℝ := fun x => p x.1 * K x.1 x.2
/-- Draw `a` from `p`, then `b` from `K a`, and keep `b`. -/
def thru (p : α → ℝ) (K : α → β → ℝ) : β → ℝ := fun b => ∑ a, p a * K a b

theorem prob_eq (p : α → ℝ) (E : α → Prop) [DecidablePred E] : prob p E = ∑ a, if E a then p a else 0 := by
  unfold prob; convert rfl
theorem le_prob (hp : ∀ a, 0 ≤ p a) {E : α → Prop} {a : α} (h : E a) : p a ≤ prob p E := by
  have := single_le_sum (f := fun a => if E a then p a else 0) (fun a _ => by split_ifs <;> simp [hp a]) (mem_univ a)
  rwa [if_pos h] at this
theorem prob_nonneg (hp : ∀ a, 0 ≤ p a) (E : α → Prop) : 0 ≤ prob p E :=
  sum_nonneg fun a _ => by split_ifs <;> simp [hp a]
theorem prob_add_not (hp : IsProb p) (E : α → Prop) : prob p E + prob p (fun a => ¬E a) = 1 := by
  rw [← hp.sum_one, prob, prob, ← sum_add_distrib]
  exact sum_congr rfl fun a _ => by by_cases h : E a <;> simp [h]
theorem prob_le_one (hp : IsProb p) (E : α → Prop) : prob p E ≤ 1 := by
  linarith [prob_add_not hp E, prob_nonneg hp.nonneg fun a => ¬E a]
theorem prob_mono (hp : ∀ a, 0 ≤ p a) {E F : α → Prop} (h : ∀ a, 0 < p a → E a → F a) : prob p E ≤ prob p F :=
  sum_le_sum fun a _ => by
    rcases (hp a).eq_or_lt with h0 | h0
    · simp [← h0]
    · by_cases hE : E a
      · simp [hE, h a h0 hE]
      · simp only [hE, if_false]; split_ifs <;> simp [hp a]
theorem prob_or_le (hp : ∀ a, 0 ≤ p a) (E F : α → Prop) : prob p (fun a => E a ∨ F a) ≤ prob p E + prob p F := by
  rw [prob, prob, prob, ← sum_add_distrib]
  exact sum_le_sum fun a _ => by by_cases h : E a <;> by_cases h' : F a <;> simp [h, h', hp a]
theorem prob_exists_le {ι : Type*} (hp : ∀ a, 0 ≤ p a) (s : Finset ι) (E : ι → α → Prop) :
    prob p (fun a => ∃ i ∈ s, E i a) ≤ ∑ i ∈ s, prob p (E i) := by
  simp only [prob]; rw [sum_comm]
  refine sum_le_sum fun a _ => ?_
  have h0 : ∀ i ∈ s, 0 ≤ if E i a then p a else 0 := fun i _ => by split_ifs <;> simp [hp a]
  split_ifs with h
  · obtain ⟨i, hi, hE⟩ := h
    simpa [hE] using single_le_sum h0 hi
  · exact sum_nonneg h0
theorem prob_eq_mass (p : α → ℝ) (X : α → γ) (c : γ) : prob p (fun a => X a = c) = mass p X c := by
  simp [prob, mass, sum_filter]
theorem sum_mul_comp (p : α → ℝ) (X : α → β) (f : β → ℝ) : ∑ a, p a * f (X a) = ∑ b, mass p X b * f b := by
  simp only [mass, sum_mul, sum_filter]; rw [sum_comm]
  exact sum_congr rfl fun a _ => by simp [ite_mul]
theorem isProb_mass (hp : IsProb p) (X : α → β) : IsProb (mass p X) :=
  ⟨mass_nonneg hp X, by simpa [hp.sum_one] using (sum_mul_comp p X fun _ => 1).symm⟩
theorem isProb_joint {K : α → β → ℝ} (hp : IsProb p) (hK : ∀ a, IsProb (K a)) : IsProb (joint p K) :=
  ⟨fun x => mul_nonneg (hp.nonneg _) ((hK _).nonneg _), by
    simp [joint, Fintype.sum_prod_type, ← mul_sum, (hK _).sum_one, hp.sum_one]⟩
theorem thru_eq_mass (p : α → ℝ) (K : α → β → ℝ) : thru p K = mass (joint p K) Prod.snd := by
  funext b; simp [thru, mass, joint, sum_filter, Fintype.sum_prod_type]
theorem isProb_thru {K : α → β → ℝ} (hp : IsProb p) (hK : ∀ a, IsProb (K a)) : IsProb (thru p K) :=
  thru_eq_mass p K ▸ isProb_mass (isProb_joint hp hK) _
theorem AC.refl : AC p p := fun _ h => h
theorem AC.mass (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a) (h : AC p q) (X : α → β) : AC (mass p X) (mass q X) := by
  intro b hb
  obtain ⟨a, ha, h0⟩ := exists_lt_of_sum_lt (f := fun _ => (0 : ℝ)) (g := p) (s := univ.filter fun a => X a = b)
    (by simpa [LowerBounds.Entropy.mass] using hb)
  exact lt_of_lt_of_le (h a h0) (single_le_sum (fun a _ => hq a) ha)
theorem AC.joint {K L : α → β → ℝ} (hp : ∀ a, 0 ≤ p a) (hK : ∀ a b, 0 ≤ K a b) (h : AC p q)
    (hKL : ∀ a, 0 < p a → AC (K a) (L a)) : AC (joint p K) (joint q L) := by
  intro x hx
  have h1 : 0 < p x.1 := (hp _).lt_of_ne fun e => by simp [Info.joint, ← e] at hx
  have h2 : 0 < K x.1 x.2 := (hK _ _).lt_of_ne fun e => by simp [Info.joint, ← e] at hx
  exact mul_pos (h _ h1) (hKL _ h1 _ h2)

/-- **Gibbs' inequality**, linear form: `kl p q ≥ 1 - ∑ q`. -/
theorem one_sub_le_kl (hp : IsProb p) (hq : ∀ a, 0 ≤ q a) (h : AC p q) : 1 - ∑ a, q a ≤ kl p q := by
  rw [← hp.sum_one, ← sum_sub_distrib]
  refine sum_le_sum fun a _ => ?_
  rcases (hp.nonneg a).eq_or_lt with h0 | h0
  · simp [← h0, hq a]
  · have hl := one_sub_inv_le_log_of_pos (div_pos h0 (h a h0))
    have : p a * (1 - (p a / q a)⁻¹) = p a - q a := by have := (h a h0).ne'; field_simp
    rw [← this]; exact mul_le_mul_of_nonneg_left hl h0.le
theorem kl_nonneg (hp : IsProb p) (hq : ∀ a, 0 ≤ q a) (hq1 : ∑ a, q a ≤ 1) (h : AC p q) : 0 ≤ kl p q := by
  linarith [one_sub_le_kl hp hq h]
theorem kl_self : kl p p = 0 := sum_eq_zero fun a _ => by by_cases h : p a = 0 <;> simp [h]

/-- **Donsker-Varadhan.** -/
theorem dv (hp : IsProb p) (hq : ∀ a, 0 ≤ q a) (h : AC p q) (f : α → ℝ) :
    ∑ a, p a * f a ≤ kl p q + log (∑ a, q a * exp (f a)) := by
  set Z := ∑ a, q a * exp (f a) with hZ
  have hZ0 : 0 < Z := by
    obtain ⟨a, -, h0⟩ := exists_lt_of_sum_lt (f := fun _ => (0 : ℝ)) (g := p) (s := univ) (by simp [hp.sum_one])
    exact lt_of_lt_of_le (mul_pos (h a h0) (exp_pos _))
      (single_le_sum (f := fun a => q a * exp (f a)) (fun a _ => mul_nonneg (hq a) (exp_pos _).le) (mem_univ a))
  have k := kl_nonneg hp (q := fun a => q a * exp (f a) / Z) (fun a => by have := hq a; positivity)
    (by rw [← sum_div, div_self hZ0.ne']) (fun a h0 => by have := h a h0; positivity)
  have : kl p (fun a => q a * exp (f a) / Z) = kl p q - ∑ a, p a * f a + ∑ a, p a * log Z := by
    simp only [kl]; rw [← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    rcases (hp.nonneg a).eq_or_lt with h0 | h0
    · simp [← h0]
    · have := h a h0
      rw [show p a / (q a * exp (f a) / Z) = p a / q a / exp (f a) * Z by field_simp,
        log_mul (by positivity) hZ0.ne', log_div (by positivity) (exp_pos _).ne', log_exp]; ring
  rw [← sum_mul, hp.sum_one] at this; linarith
/-- Gibbs' inequality: `kl p q ≥ - log ∑ q`. -/
theorem neg_log_le_kl (hp : IsProb p) (hq : ∀ a, 0 ≤ q a) (h : AC p q) : -log (∑ a, q a) ≤ kl p q := by
  have := dv hp hq h fun _ => 0; simp at this; linarith
/-- Donsker-Varadhan for a variable in `[0, 1]`, in the form `2 ^ y ≤ 1 + y`: with the divergence in bits,
mean under p ≤ divergence + (mean under q) / ln 2. -/
theorem dv_unit (hp : IsProb p) (hq : IsProb q) (h : AC p q) (f : α → ℝ) (h0 : ∀ a, 0 ≤ f a) (h1 : ∀ a, f a ≤ 1) :
    ∑ a, p a * f a ≤ kl p q / log 2 + (∑ a, q a * f a) / log 2 := by
  have l2 : 0 < log 2 := log_pos one_lt_two
  have k := dv hp hq.nonneg h fun a => log 2 * f a
  have e : ∑ a, q a * exp (log 2 * f a) ≤ 1 + ∑ a, q a * f a := by
    rw [← hq.sum_one, ← sum_add_distrib]
    refine sum_le_sum fun a _ => ?_
    have := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (log 2)) (sub_nonneg.2 (h1 a)) (h0 a) (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, exp_log two_pos] at this
    rw [mul_comm (log 2)]; nlinarith [hq.nonneg a]
  have pos : 0 < ∑ a, q a * exp (log 2 * f a) := by
    obtain ⟨a, -, ha⟩ := exists_lt_of_sum_lt (f := fun _ => (0 : ℝ)) (g := q) (s := univ) (by simp [hq.sum_one])
    exact lt_of_lt_of_le (mul_pos ha (exp_pos _)) (single_le_sum (f := fun a => q a * exp (log 2 * f a))
      (fun a _ => mul_nonneg (hq.nonneg a) (exp_pos _).le) (mem_univ a))
  have := log_le_sub_one_of_pos pos
  have e2 : ∑ a, p a * (log 2 * f a) = (∑ a, p a * f a) * log 2 := by rw [sum_mul]; exact sum_congr rfl fun a _ => by ring
  rw [← add_div, le_div_iff₀ l2]; linarith

/-- **Data processing**, for a function. -/
theorem kl_mass_le (hp : IsProb p) (hq : ∀ a, 0 ≤ q a) (h : AC p q) (X : α → β) :
    kl (mass p X) (mass q X) ≤ kl p q := by
  have hm := AC.mass hp.nonneg hq h X
  have q0 : ∀ b, 0 ≤ mass q X b := fun b => sum_nonneg fun a _ => hq a
  have k := dv hp hq h fun a => log (mass p X (X a) / mass q X (X a))
  rw [sum_mul_comp p X fun b => log (mass p X b / mass q X b)] at k
  have k2 := kl_nonneg hp (q := fun a => q a * (mass p X (X a) / mass q X (X a)))
    (fun a => mul_nonneg (hq a) (div_nonneg (mass_nonneg hp _ _) (q0 _))) (by
      rw [sum_mul_comp q X fun b => mass p X b / mass q X b, ← (isProb_mass hp X).sum_one]
      refine sum_le_sum fun b _ => ?_
      by_cases e : mass q X b = 0
      · simp [e, mass_nonneg hp]
      · rw [mul_div_cancel₀ _ e])
    (fun a h0 => mul_pos (h a h0) (div_pos (pa_pos hp X h0) (hm _ (pa_pos hp X h0))))
  have : kl p (fun a => q a * (mass p X (X a) / mass q X (X a))) = kl p q - kl (mass p X) (mass q X) := by
    rw [kl, kl, kl, ← sum_mul_comp p X fun b => log (mass p X b / mass q X b), ← sum_sub_distrib]
    refine sum_congr rfl fun a _ => ?_
    rcases (hp.nonneg a).eq_or_lt with h0 | h0
    · simp [← h0]
    · have h1 := h a h0
      have h2 : 0 < mass p X (X a) := pa_pos hp X h0
      have h3 := hm _ h2
      rw [← div_div, log_div (by positivity) (by positivity)]; ring
  linarith

/-- **Chain rule.** -/
theorem kl_joint {K L : α → β → ℝ} (hp : ∀ a, 0 ≤ p a) (hK : ∀ a, IsProb (K a)) (h : AC p q)
    (hKL : ∀ a, 0 < p a → AC (K a) (L a)) :
    kl (joint p K) (joint q L) = kl p q + ∑ a, p a * kl (K a) (L a) := by
  simp only [kl, joint, Fintype.sum_prod_type]; rw [← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rcases (hp a).eq_or_lt with h0 | h0
  · simp [← h0]
  have : p a * log (p a / q a) = ∑ b, p a * K a b * log (p a / q a) := by
    rw [← sum_mul, ← mul_sum, (hK a).sum_one, mul_one]
  rw [this, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  rcases ((hK a).nonneg b).eq_or_lt with h1 | h1
  · simp [← h1]
  · have := h a h0
    have := hKL a h0 b h1
    rw [mul_div_mul_comm, log_mul (by positivity) (by positivity)]; ring

/-- **Data processing**, for a random map. -/
theorem kl_thru_le {K : α → β → ℝ} (hp : IsProb p) (hq : ∀ a, 0 ≤ q a) (h : AC p q) (hK : ∀ a, IsProb (K a)) :
    kl (thru p K) (thru q K) ≤ kl p q := by
  rw [thru_eq_mass, thru_eq_mass]
  refine (kl_mass_le (q := joint q K) (isProb_joint hp hK) (fun x => mul_nonneg (hq _) ((hK _).nonneg _))
    (AC.joint hp.nonneg (fun a => (hK a).nonneg) h fun _ _ => AC.refl) _).trans (le_of_eq ?_)
  rw [kl_joint hp.nonneg hK h fun _ _ => AC.refl]; simp [kl_self]
/-- Convexity: a common first draw that is then forgotten. -/
theorem kl_thru_le_mean {K L : α → β → ℝ} (hp : IsProb p) (hK : ∀ a, IsProb (K a)) (hL : ∀ a b, 0 ≤ L a b)
    (hKL : ∀ a, 0 < p a → AC (K a) (L a)) : kl (thru p K) (thru p L) ≤ ∑ a, p a * kl (K a) (L a) := by
  rw [thru_eq_mass, thru_eq_mass]
  refine (kl_mass_le (q := joint p L) (isProb_joint hp hK) (fun x => mul_nonneg (hp.nonneg _) (hL _ _))
    (AC.joint hp.nonneg (fun a => (hK a).nonneg) AC.refl hKL) _).trans (le_of_eq ?_)
  rw [kl_joint hp.nonneg hK AC.refl hKL, kl_self, zero_add]

/-- **An event.** If it has chance at most `u` under q, then `kl p q ≥ p(E) log(1/u) - h(p(E))`. -/
theorem kl_event (hp : IsProb p) (hq : IsProb q) (h : AC p q) (E : α → Prop) {u : ℝ} (hu : prob q E ≤ u) :
    prob p E * log u⁻¹ - binEntropy (prob p E) ≤ kl p q := by
  let X : α → Bool := fun a => decide (E a)
  have e1 : ∀ r : α → ℝ, mass r X true = prob r E := fun r => by simp [X, mass, prob, sum_filter]
  have e0 : ∀ r : α → ℝ, IsProb r → mass r X false = 1 - prob r E := fun r hr => by
    have := (isProb_mass hr X).sum_one; rw [Fintype.sum_bool, e1] at this; linarith
  have hm := AC.mass hp.nonneg hq.nonneg h X
  refine le_trans ?_ (kl_mass_le hp hq.nonneg h X)
  have a1 := hm true
  have a0 := hm false
  rw [kl, Fintype.sum_bool]; rw [e1, e1] at *; rw [e0 p hp, e0 q hq] at *
  set x := prob p E
  set y := prob q E
  have x0 : 0 ≤ x := prob_nonneg hp.nonneg E
  have x1 : x ≤ 1 := prob_le_one hp E
  have y0 : 0 ≤ y := prob_nonneg hq.nonneg E
  have t1 : x * log u⁻¹ + x * log x ≤ x * log (x / y) := by
    rcases x0.eq_or_lt with e | e
    · simp [← e]
    · have := a1 e
      rw [log_div e.ne' this.ne', log_inv]
      nlinarith [log_le_log this hu]
  have t0 : (1 - x) * log (1 - x) ≤ (1 - x) * log ((1 - x) / (1 - y)) := by
    rcases (sub_nonneg.2 x1).eq_or_lt with e | e
    · simp [← e]
    · have := a0 e
      rw [log_div e.ne' this.ne']
      nlinarith [log_nonpos this.le (by linarith : 1 - y ≤ 1)]
  rw [binEntropy, log_inv, log_inv, log_inv]; rw [log_inv] at t1; linarith

/-- The entropy of a variable with values in a finite type, as a sum over its values. -/
theorem H_eq_sum (w : α → ℝ) (X : α → β) : H w X = ∑ b, negMulLog (mass w X b) := by
  rw [H]; simp only [pa]
  rw [sum_mul_comp w X fun b => -log (mass w X b)]; simp [negMulLog]
/-- **Gibbs' inequality** for entropy: `H(X) ≤ E log(1/v(X)) + log ∑ v`, for weights positive where X can fall. -/
theorem gibbs {w : α → ℝ} (hw : IsProb w) (X : α → β) (v : β → ℝ) (hv : ∀ b, 0 ≤ v b)
    (hpos : ∀ a, 0 < w a → 0 < v (X a)) : H w X ≤ ∑ a, w a * -log (v (X a)) + log (∑ b, v b) := by
  have ac : AC (mass w X) v := fun b hb => by
    obtain ⟨a, ha, h0⟩ := exists_lt_of_sum_lt (f := fun _ => (0 : ℝ)) (g := w) (s := univ.filter fun a => X a = b)
      (by simpa [mass] using hb)
    exact (mem_filter.1 ha).2 ▸ hpos a h0
  have k := neg_log_le_kl (isProb_mass hw X) hv ac
  have : kl (mass w X) v = ∑ a, w a * -log (v (X a)) - H w X := by
    rw [H_eq_sum, sum_mul_comp w X fun b => -log (v b), kl, ← sum_sub_distrib]
    refine sum_congr rfl fun b _ => ?_
    rcases (mass_nonneg hw X b).eq_or_lt with h0 | h0
    · simp [← h0]
    · rw [log_div h0.ne' (ac b h0).ne', negMulLog]; ring
  linarith

end Vrf.Math.Info
