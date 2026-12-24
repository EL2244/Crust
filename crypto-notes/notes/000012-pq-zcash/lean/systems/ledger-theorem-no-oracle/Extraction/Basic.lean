import Mathlib
/-! Finite probability laws, products, and tapes of n independent draws. -/
open Finset BigOperators Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace TapeTheorems

/-- A probability law on a finite type. -/
structure Law (α : Type) [Fintype α] where
  w : α → ℝ
  nonneg : ∀ a, 0 ≤ w a
  total : ∑ a, w a = 1

/-- Indicator of a proposition. -/
noncomputable def ind (p : Prop) : ℝ := if p then 1 else 0

theorem ind_nonneg (p : Prop) : 0 ≤ ind p := by unfold ind; split_ifs <;> norm_num
theorem ind_le_one (p : Prop) : ind p ≤ 1 := by unfold ind; split_ifs <;> norm_num
theorem ind_pos {p : Prop} (h : p) : ind p = 1 := if_pos h
theorem ind_neg {p : Prop} (h : ¬ p) : ind p = 0 := if_neg h
theorem ind_le {p : Prop} {x : ℝ} (h0 : 0 ≤ x) (h1 : p → 1 ≤ x) : ind p ≤ x := by
  unfold ind; split_ifs with h; exacts [h1 h, h0]
theorem ind_mono {p q : Prop} (h : p → q) : ind p ≤ ind q :=
  ind_le (ind_nonneg q) fun hp => (ind_pos (h hp)).ge
theorem ind_or (p q : Prop) : ind (p ∨ q) ≤ ind p + ind q := by
  refine ind_le (add_nonneg (ind_nonneg _) (ind_nonneg _)) ?_
  rintro (h | h)
  · rw [ind_pos h]; linarith [ind_nonneg q]
  · rw [ind_pos h]; linarith [ind_nonneg p]
theorem ind_and (p q : Prop) : ind (p ∧ q) = ind p * ind q := by
  unfold ind; by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
theorem ind_not (p : Prop) : ind (¬ p) = 1 - ind p := by
  unfold ind; by_cases hp : p <;> simp [hp]
theorem ind_exists {ι : Type} (s : Finset ι) (p : ι → Prop) : ind (∃ i ∈ s, p i) ≤ ∑ i ∈ s, ind (p i) := by
  refine ind_le (sum_nonneg fun _ _ => ind_nonneg _) ?_
  rintro ⟨i, hi, h⟩
  have := single_le_sum (f := fun i => ind (p i)) (fun _ _ => ind_nonneg _) hi
  simpa [ind_pos h] using this

theorem sum_ind {ι : Type} (s : Finset ι) (p : ι → Prop) [DecidablePred p] :
    ∑ i ∈ s, ind (p i) = #(s.filter p) := by
  rw [card_filter]; push_cast
  exact sum_congr rfl fun i _ => by by_cases h : p i <;> simp [ind, h]

namespace Law
variable {α β : Type} [Fintype α] [Fintype β]

/-- Expectation. -/
noncomputable def E (μ : Law α) (f : α → ℝ) : ℝ := ∑ a, μ.w a * f a
/-- Probability of an event. -/
noncomputable def P (μ : Law α) (A : α → Prop) : ℝ := μ.E fun a => ind (A a)

/-- Uniform law. -/
noncomputable def uniform (α : Type) [Fintype α] [Nonempty α] : Law α where
  w _ := 1 / Fintype.card α
  nonneg _ := by positivity
  total := by simp
/-- Two independent samples. -/
noncomputable def prod (μ : Law α) (ν : Law β) : Law (α × β) where
  w x := μ.w x.1 * ν.w x.2
  nonneg x := mul_nonneg (μ.nonneg _) (ν.nonneg _)
  total := by rw [Fintype.sum_prod_type]; simp only [← mul_sum, ν.total, mul_one, μ.total]
/-- Independent samples, one for each index. -/
noncomputable def pi {ι : Type} [Fintype ι] [DecidableEq ι] (μ : ι → Law α) : Law (ι → α) where
  w x := ∏ i, (μ i).w (x i)
  nonneg x := prod_nonneg fun i _ => (μ i).nonneg _
  total := by
    have := Finset.prod_univ_sum (fun _ : ι => (univ : Finset α)) (fun i a => (μ i).w a)
    rw [Fintype.piFinset_univ] at this
    rw [← this]; simp [Law.total]
/-- Law of f(a). -/
noncomputable def map (μ : Law α) (f : α → β) : Law β where
  w b := ∑ a, if f a = b then μ.w a else 0
  nonneg b := sum_nonneg fun a _ => by split_ifs <;> simp [μ.nonneg]
  total := by rw [sum_comm]; simp [μ.total]
/-- Expectation of a function of a tape of n independent draws from μ. -/
noncomputable def Ex (μ : Law α) (n : ℕ) (f : List α → ℝ) : ℝ :=
  (pi fun _ : Fin n => μ).E fun v => f (List.ofFn v)

variable (μ : Law α)
theorem E_add (f g : α → ℝ) : μ.E (fun a => f a + g a) = μ.E f + μ.E g := by
  simp only [E, mul_add, sum_add_distrib]
theorem E_sub (f g : α → ℝ) : μ.E (fun a => f a - g a) = μ.E f - μ.E g := by
  simp only [E, mul_sub, sum_sub_distrib]
theorem E_mul (c : ℝ) (f : α → ℝ) : μ.E (fun a => c * f a) = c * μ.E f := by
  simp only [E, mul_sum]; exact sum_congr rfl fun _ _ => by ring
theorem E_mul' (c : ℝ) (f : α → ℝ) : μ.E (fun a => f a * c) = μ.E f * c := by
  simp only [E, sum_mul]; exact sum_congr rfl fun _ _ => by ring
theorem E_div (c : ℝ) (f : α → ℝ) : μ.E (fun a => f a / c) = μ.E f / c := by
  simp only [div_eq_mul_inv, E_mul']
theorem E_const (c : ℝ) : μ.E (fun _ => c) = c := by simp only [E, ← sum_mul, μ.total, one_mul]
theorem E_mono {f g : α → ℝ} (h : ∀ a, f a ≤ g a) : μ.E f ≤ μ.E g :=
  sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (μ.nonneg a)
theorem E_mono' {f g : α → ℝ} (h : ∀ a, μ.w a ≠ 0 → f a ≤ g a) : μ.E f ≤ μ.E g :=
  sum_le_sum fun a _ => by
    by_cases h0 : μ.w a = 0
    · simp [h0]
    · exact mul_le_mul_of_nonneg_left (h a h0) (μ.nonneg a)
theorem E_congr {f g : α → ℝ} (h : ∀ a, f a = g a) : μ.E f = μ.E g := by rw [funext h]
theorem E_nonneg {f : α → ℝ} (h : ∀ a, 0 ≤ f a) : 0 ≤ μ.E f := sum_nonneg fun a _ => mul_nonneg (μ.nonneg a) (h a)
theorem E_le {f : α → ℝ} {c : ℝ} (h : ∀ a, f a ≤ c) : μ.E f ≤ c := (μ.E_mono h).trans (μ.E_const c).le
theorem E_sum {ι : Type} (s : Finset ι) (f : ι → α → ℝ) : μ.E (fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, μ.E (f i) := by
  simp only [E, mul_sum]; rw [sum_comm]
theorem E_comm (ν : Law β) (f : α → β → ℝ) : μ.E (fun a => ν.E (f a)) = ν.E fun b => μ.E fun a => f a b := by
  simp only [E, mul_sum]; rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
theorem E_prod (ν : Law β) (f : α × β → ℝ) : (μ.prod ν).E f = μ.E fun a => ν.E fun b => f (a, b) := by
  simp only [E, prod, Fintype.sum_prod_type, mul_sum, mul_assoc]
theorem E_map (f : α → β) (g : β → ℝ) : (μ.map f).E g = μ.E fun a => g (f a) := by
  simp only [E, map, sum_mul]; rw [sum_comm]; refine sum_congr rfl fun a _ => ?_
  simp [ite_mul]
theorem P_nonneg (A : α → Prop) : 0 ≤ μ.P A := μ.E_nonneg fun _ => ind_nonneg _
theorem P_le_one (A : α → Prop) : μ.P A ≤ 1 := μ.E_le fun _ => ind_le_one _
theorem P_mono {A B : α → Prop} (h : ∀ a, A a → B a) : μ.P A ≤ μ.P B := μ.E_mono fun a => ind_mono (h a)
theorem P_or (A B : α → Prop) : μ.P (fun a => A a ∨ B a) ≤ μ.P A + μ.P B := by
  unfold P; rw [← E_add]; exact μ.E_mono fun _ => ind_or _ _
theorem P_not (A : α → Prop) : μ.P (fun a => ¬ A a) = 1 - μ.P A := by
  unfold P; simp only [ind_not]; rw [E_sub, E_const]
theorem P_false : μ.P (fun _ => False) = 0 := by simp [P, E, ind]
theorem P_exists {ι : Type} (s : Finset ι) (A : ι → α → Prop) :
    μ.P (fun a => ∃ i ∈ s, A i a) ≤ ∑ i ∈ s, μ.P (A i) := by
  unfold P; rw [← E_sum]; exact μ.E_mono fun _ => ind_exists _ _
theorem P_uniform_eq [Nonempty α] (a : α) : (uniform α).P (fun x => x = a) = 1 / Fintype.card α := by
  simp [P, E, uniform, ind]

/-- One coordinate of a product has its own law. -/
theorem E_pi {ι : Type} [Fintype ι] [DecidableEq ι] (μ : ι → Law α) (s : ι) (g : α → ℝ) :
    (pi μ).E (fun x => g (x s)) = (μ s).E g := by
  have := Finset.prod_univ_sum (fun _ : ι => (univ : Finset α))
    (fun i a => (μ i).w a * if i = s then g a else 1)
  rw [Fintype.piFinset_univ] at this
  have e : ∀ x : ι → α, ∏ i, ((μ i).w (x i) * if i = s then g (x i) else 1) = (∏ i, (μ i).w (x i)) * g (x s) := by
    intro x; rw [prod_mul_distrib]; simp
  simp only [e] at this
  have e2 : ∏ i, ∑ a, ((μ i).w a * if i = s then g a else 1) = (μ s).E g := by
    rw [Finset.prod_eq_single s]
    · simp [E]
    · intro i _ hi; simp [hi, (μ i).total]
    · simp
  rw [← e2, this]; rfl

theorem Ex_zero (f : List α → ℝ) : μ.Ex 0 f = f [] := by
  simp only [Ex, List.ofFn_zero, E_const]
theorem Ex_succ (n : ℕ) (f : List α → ℝ) : μ.Ex (n+1) f = μ.E fun a => μ.Ex n fun l => f (a :: l) := by
  simp only [Ex, E, pi, mul_sum]
  rw [← (Fin.consEquiv fun _ : Fin (n+1) => α).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => sum_congr rfl fun v _ => ?_
  simp [Fin.consEquiv, Fin.prod_univ_succ, List.ofFn_succ, mul_assoc]
theorem Ex_add (n : ℕ) (f g : List α → ℝ) : μ.Ex n (fun l => f l + g l) = μ.Ex n f + μ.Ex n g := E_add _ _ _
theorem Ex_sub (n : ℕ) (f g : List α → ℝ) : μ.Ex n (fun l => f l - g l) = μ.Ex n f - μ.Ex n g := E_sub _ _ _
theorem Ex_mul (n : ℕ) (c : ℝ) (f : List α → ℝ) : μ.Ex n (fun l => c * f l) = c * μ.Ex n f := E_mul _ _ _
theorem Ex_const (n : ℕ) (c : ℝ) : μ.Ex n (fun _ => c) = c := E_const _ _
theorem Ex_mono (n : ℕ) {f g : List α → ℝ} (h : ∀ l, l.length = n → f l ≤ g l) : μ.Ex n f ≤ μ.Ex n g :=
  E_mono _ fun _ => h _ (by simp)
theorem Ex_nonneg (n : ℕ) {f : List α → ℝ} (h : ∀ l, 0 ≤ f l) : 0 ≤ μ.Ex n f := E_nonneg _ fun _ => h _
theorem Ex_sum {ι : Type} (n : ℕ) (s : Finset ι) (f : ι → List α → ℝ) :
    μ.Ex n (fun l => ∑ i ∈ s, f i l) = ∑ i ∈ s, μ.Ex n (f i) := E_sum _ s fun i v => f i (List.ofFn v)
end Law
end TapeTheorems
