import Proof.Defs
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Algebra.Order.Chebyshev

/-! # Statistical distance, samplers and convolution on a finite abelian group -/
namespace HashToGroup.Proof
open Finset
open scoped Classical

variable {α β Ω : Type*} [Fintype α] [Fintype β] [Fintype Ω] [Nonempty α] [Nonempty β]

theorem sum_fibre (f : α → β) : ∑ y, fibre f y = Fintype.card α := by
  unfold fibre
  rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := f) (t := univ) (by simp)]

private theorem sum_dev (f : α → β) :
    ∑ y, ((fibre f y : ℝ) / Fintype.card α - 1 / Fintype.card β) = 0 := by
  have ha : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hb : (Fintype.card β : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [sum_sub_distrib, ← sum_div, ← Nat.cast_sum, sum_fibre]
  simp [ha, hb]

private theorem half_abs {ι : Type*} [Fintype ι] (d : ι → ℝ) (h : ∑ i, d i = 0) :
    (1 / 2) * ∑ i, |d i| = ∑ i, max (-d i) 0 := by
  have : ∀ i, |d i| = 2 * max (-d i) 0 + d i := fun i => by
    rcases le_total 0 (d i) with h | h
    · rw [abs_of_nonneg h, max_eq_right (by linarith)]; ring
    · rw [abs_of_nonpos h, max_eq_left (by linarith)]; ring
  simp only [this, sum_add_distrib, h, ← mul_sum]; ring

/-- The distance is the mass that is missing. -/
theorem tv_eq_sum_pos (f : α → β) :
    tv f = ∑ y, max (1 / (Fintype.card β : ℝ) - (fibre f y : ℝ) / Fintype.card α) 0 := by
  unfold tv
  rw [half_abs _ (sum_dev f)]
  simp only [neg_sub]

/-- Simulation: draw y uniformly and then a uniform preimage a of y (failing if there is none). The law
of a is at distance tv f from uniform: this is the step from regularity to indifferentiability, and
to representing points by uniform strings. -/
theorem preimage_law (f : α → β) :
    (1 / 2) * (∑ a, |1 / ((Fintype.card β : ℝ) * fibre f (f a)) - 1 / Fintype.card α|
      + (#{y | fibre f y = 0} : ℝ) / Fintype.card β) = tv f := by
  have ha : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hb : (0 : ℝ) < Fintype.card β := by exact_mod_cast Fintype.card_pos
  unfold tv
  congr 1
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := f) (by simp), card_filter, Nat.cast_sum,
    sum_div, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_congr rfl (g := fun _ => |1 / ((Fintype.card β : ℝ) * fibre f y) - 1 / Fintype.card α|)
    (fun a ha => by rw [(mem_filter.1 ha).2]), sum_const, nsmul_eq_mul]
  change (fibre f y : ℝ) * _ + _ = _
  by_cases h : fibre f y = 0
  · simp [h, abs_of_pos hb]
  · have h' : (0 : ℝ) < fibre f y := by exact_mod_cast Nat.pos_of_ne_zero h
    rw [if_neg h, abs_sub_comm, ← abs_of_pos h', ← abs_mul, abs_of_pos h']
    simp only [Nat.cast_zero, zero_div, add_zero]
    congr 1
    field_simp

/-- An exact sampler succeeds on as many coins as there are preimages. -/
theorem ExactOn.card_success {f : α → β} {S : Set α} {y : β} {sample : Ω → Option α}
    (h : ExactOn f S y sample) : #{ω | (sample ω).isSome} = #{a | a ∈ S ∧ f a = y} := by
  refine card_bij (fun ω hω => (sample ω).get (mem_filter.1 hω).2) ?_ ?_ ?_
  · intro ω hω
    simpa using h.1 ω _ (Option.some_get _).symm
  · intro ω hω ω' hω' e
    have e1 := (Option.some_get (mem_filter.1 hω).2).symm
    have e2 := (Option.some_get (mem_filter.1 hω').2).symm
    obtain ⟨h1, h2⟩ := h.1 ω _ e1
    exact (h.2 _ h1 h2).unique e1 (by rw [e]; exact e2)
  · intro a ha
    obtain ⟨h1, h2⟩ := (mem_filter.1 ha).2
    obtain ⟨ω, hω, -⟩ := h.2 a h1 h2
    exact ⟨ω, by simp [hω], by simp [hω]⟩

/-- Parseval's identity for a real function on a finite abelian group. -/
theorem parseval {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] (f : Γ → ℝ) :
    ∑ ψ : AddChar Γ ℂ, ‖∑ x, (f x : ℂ) * ψ x‖ ^ 2 = Fintype.card Γ * ∑ x, f x ^ 2 := by
  have key : ∀ ψ : AddChar Γ ℂ, ((‖∑ x, (f x : ℂ) * ψ x‖ ^ 2 : ℝ) : ℂ)
      = ∑ x, ∑ y, (f x : ℂ) * f y * ψ (x - y) := fun ψ => by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, sum_mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [map_mul, Complex.conj_ofReal, ← AddChar.map_neg_eq_conj, sub_eq_add_neg, AddChar.map_add_eq_mul]
    ring
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp only [key]
  rw [sum_comm]
  push_cast
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  simp only [← mul_sum, AddChar.sum_apply_eq_ite, sub_eq_zero]
  simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, if_true]
  ring

private theorem parseval_erase {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] (b : Γ → ℝ) :
    Fintype.card Γ * ∑ y, b y ^ 2 - (∑ y, b y) ^ 2
      = ∑ ψ ∈ (univ : Finset (AddChar Γ ℂ)).erase 1, ‖∑ x, (b x : ℂ) * ψ x‖ ^ 2 := by
  rw [← parseval b, ← add_sum_erase _ _ (mem_univ (1 : AddChar Γ ℂ))]
  have : ‖∑ x, (b x : ℂ) * (1 : AddChar Γ ℂ) x‖ ^ 2 = (∑ y, b y) ^ 2 := by
    simp only [AddChar.one_apply, mul_one]
    rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [this]; ring

/-- Convolution with a function whose nontrivial Fourier coefficients are small is nearly flat in mean
square. -/
theorem conv_l2_le {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] (a b : Γ → ℝ) (σ : ℝ)
    (h : ∀ ψ : AddChar Γ ℂ, ψ ≠ 1 → ‖∑ x, (a x : ℂ) * ψ x‖ ≤ σ) :
    Fintype.card Γ * ∑ x, (∑ y, a y * b (x - y) - (∑ y, a y) * (∑ y, b y) / Fintype.card Γ) ^ 2
      ≤ σ ^ 2 * (Fintype.card Γ * ∑ y, b y ^ 2 - (∑ y, b y) ^ 2) := by
  have hN : (Fintype.card Γ : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  set d : Γ → ℝ := fun x => ∑ y, a y * b (x - y) - (∑ y, a y) * (∑ y, b y) / Fintype.card Γ with hd
  have hconv : ∀ ψ : AddChar Γ ℂ, ∑ x, (d x : ℂ) * ψ x
      = (∑ x, (a x : ℂ) * ψ x) * (∑ x, (b x : ℂ) * ψ x)
        - (∑ y, (a y : ℂ)) * (∑ y, (b y : ℂ)) / Fintype.card Γ * ∑ x, ψ x := fun ψ => by
    simp only [hd]
    push_cast
    simp only [sub_mul, sum_sub_distrib, ← mul_sum]
    congr 1
    simp only [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_sum, ← Equiv.sum_comp (Equiv.addRight y)]
    refine sum_congr rfl fun x _ => ?_
    simp only [Equiv.coe_addRight, add_sub_cancel_right, AddChar.map_add_eq_mul]
    ring
  change _ * ∑ x, d x ^ 2 ≤ _
  rw [parseval_erase, ← parseval d, ← add_sum_erase _ _ (mem_univ (1 : AddChar Γ ℂ)), hconv 1]
  have h0 : (∑ x, (a x : ℂ) * (1 : AddChar Γ ℂ) x) * (∑ x, (b x : ℂ) * (1 : AddChar Γ ℂ) x)
      - (∑ y, (a y : ℂ)) * (∑ y, (b y : ℂ)) / Fintype.card Γ * ∑ x, (1 : AddChar Γ ℂ) x = 0 := by
    simp only [AddChar.one_apply, mul_one, sum_const, card_univ, nsmul_eq_mul]
    field_simp
    ring
  rw [h0, norm_zero, zero_pow two_ne_zero, zero_add, mul_sum]
  refine sum_le_sum fun ψ hψ => ?_
  have h1 := ne_of_mem_erase hψ
  rw [hconv, AddChar.sum_eq_zero_iff_ne_zero.2 h1, mul_zero, sub_zero, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h ψ h1) 2) (sq_nonneg _)


/-- The same in mean absolute value. -/
theorem conv_l1_le {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] (a b : Γ → ℝ) (σ : ℝ)
    (h : ∀ ψ : AddChar Γ ℂ, ψ ≠ 1 → ‖∑ x, (a x : ℂ) * ψ x‖ ≤ σ) :
    ∑ x, |∑ y, a y * b (x - y) - (∑ y, a y) * (∑ y, b y) / Fintype.card Γ|
      ≤ σ * √(Fintype.card Γ * ∑ y, b y ^ 2 - (∑ y, b y) ^ 2) := by
  have h2 := conv_l2_le a b σ h
  rw [parseval_erase] at h2 ⊢
  set d : Γ → ℝ := fun x => ∑ y, a y * b (x - y) - (∑ y, a y) * (∑ y, b y) / Fintype.card Γ
  set R : ℝ := ∑ ψ ∈ (univ : Finset (AddChar Γ ℂ)).erase 1, ‖∑ x, (b x : ℂ) * ψ x‖ ^ 2
  have hR0 : 0 ≤ R := sum_nonneg fun _ _ => sq_nonneg _
  have hsq : (∑ x, |d x|) ^ 2 ≤ σ ^ 2 * R :=
    sq_sum_le_card_mul_sum_sq.trans (by simpa only [sq_abs, card_univ] using h2)
  have hle : ∑ x, |d x| ≤ |σ| * √R := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, sq_abs, Real.sq_sqrt hR0]; exact hsq
  rcases le_or_gt 0 σ with hσ | hσ
  · rwa [abs_of_nonneg hσ] at hle
  · have : R = 0 := sum_eq_zero fun ψ hψ =>
      absurd ((norm_nonneg _).trans (h ψ (ne_of_mem_erase hψ))) (not_le.2 hσ)
    simpa [this] using hle

end HashToGroup.Proof
