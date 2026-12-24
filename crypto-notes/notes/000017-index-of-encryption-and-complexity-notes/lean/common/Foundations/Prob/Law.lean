import Mathlib

/-! Laws. A law is defined as its expectation functional; hence equal laws are equal as terms, which allows
rewriting. `bind` and `map` serve to build experiments. -/

noncomputable section

namespace Pke

/-- A law on `α` is a linear functional on real-valued functions that is positive and normalized. -/
@[ext] structure Law (α : Type) : Type where
  /-- The functional that sends a function to its expectation. -/
  ex : (α → ℝ) →ₗ[ℝ] ℝ
  ex_nonneg : ∀ φ, (∀ a, 0 ≤ φ a) → 0 ≤ ex φ
  ex_one : ex (fun _ => 1) = 1

variable {α β γ : Type}

namespace Law
/-- The law concentrated at one point. -/
def pure (a : α) : Law α := ⟨LinearMap.proj a, fun _ h => h a, rfl⟩
/-- Sample `a` from `μ`, then sample from `f a`. -/
def bind (μ : Law α) (f : α → Law β) : Law β where
  ex := μ.ex ∘ₗ LinearMap.pi fun a => (f a).ex
  ex_nonneg φ h := μ.ex_nonneg _ fun a => (f a).ex_nonneg φ h
  ex_one := (congrArg μ.ex (funext fun a => (f a).ex_one)).trans μ.ex_one
/-- The image of a law under a map. -/
def map (μ : Law α) (f : α → β) : Law β := μ.bind fun a => pure (f a)
/-- The law of a pair of independent samples. -/
def prod (μ : Law α) (ν : Law β) : Law (α × β) := μ.bind fun a => ν.map fun b => (a, b)
/-- The probability that the law assigns to an event. -/
noncomputable def pr (μ : Law α) (E : α → Prop) : ℝ := open Classical in μ.ex fun a => if E a then 1 else 0

theorem ext' {μ ν : Law α} (h : ∀ φ, μ.ex φ = ν.ex φ) : μ = ν :=
  Law.ext (LinearMap.ext h)
@[simp] theorem ex_pure (a : α) (φ : α → ℝ) : (pure a).ex φ = φ a := rfl
@[simp] theorem ex_bind (μ : Law α) (f : α → Law β) (φ : β → ℝ) : (μ.bind f).ex φ = μ.ex fun a => (f a).ex φ := rfl
@[simp] theorem ex_map (μ : Law α) (f : α → β) (φ : β → ℝ) : (μ.map f).ex φ = μ.ex fun a => φ (f a) := rfl
@[simp] theorem ex_const (μ : Law α) (c : ℝ) : (μ.ex fun _ => c) = c := by
  have h := μ.ex.map_smul c fun _ => 1
  rw [μ.ex_one, smul_eq_mul, mul_one] at h
  rw [← h]
  exact congrArg μ.ex (funext fun _ => by simp [h])
theorem ex_add (μ : Law α) (φ ψ : α → ℝ) : (μ.ex fun a => φ a + ψ a) = μ.ex φ + μ.ex ψ := μ.ex.map_add φ ψ
theorem ex_sub (μ : Law α) (φ ψ : α → ℝ) : (μ.ex fun a => φ a - ψ a) = μ.ex φ - μ.ex ψ := μ.ex.map_sub φ ψ
theorem ex_neg (μ : Law α) (φ : α → ℝ) : (μ.ex fun a => -φ a) = -μ.ex φ := μ.ex.map_neg φ
theorem ex_const_mul (μ : Law α) (c : ℝ) (φ : α → ℝ) : (μ.ex fun a => c * φ a) = c * μ.ex φ := μ.ex.map_smul c φ
theorem ex_sum {ι : Type} (μ : Law α) (s : Finset ι) (φ : ι → α → ℝ) :
    (μ.ex fun a => ∑ i ∈ s, φ i a) = ∑ i ∈ s, μ.ex (φ i) := by
  rw [← map_sum]
  exact congrArg μ.ex (funext fun a => (Finset.sum_apply a s φ).symm)
/-- Decomposition of an expectation according to the value taken by a statistic `c`. -/
theorem ex_comp_mul [DecidableEq β] (μ : Law α) {c : α → β} {S : Finset β} (hc : ∀ a, c a ∈ S) (h : β → ℝ)
    (σ : α → ℝ) : (μ.ex fun a => h (c a) * σ a) = ∑ k ∈ S, h k * μ.ex fun a => if c a = k then σ a else 0 := by
  simp only [← μ.ex_const_mul, ← μ.ex_sum, mul_ite, mul_zero, Finset.sum_ite_eq, hc, ite_true]
theorem nonempty (μ : Law α) : Nonempty α := by
  by_contra h
  have e : (fun _ : α => (1 : ℝ)) = fun _ => 0 := funext fun a => absurd ⟨a⟩ h
  exact one_ne_zero ((μ.ex_const 1).symm.trans ((congrArg μ.ex e).trans (μ.ex_const 0)))
/-- On a type with at most one element, any two laws are equal. -/
instance [Subsingleton α] : Subsingleton (Law α) := ⟨fun μ ν => ext' fun φ => by
  obtain ⟨a⟩ := μ.nonempty
  rw [show φ = fun _ => φ a from funext fun _ => congrArg φ (Subsingleton.elim _ _), μ.ex_const, ν.ex_const]⟩
theorem ex_mono (μ : Law α) {φ ψ : α → ℝ} (h : ∀ a, φ a ≤ ψ a) : μ.ex φ ≤ μ.ex ψ := by
  have h' := μ.ex_nonneg (ψ - φ) fun a => sub_nonneg.2 (h a)
  rwa [map_sub, sub_nonneg] at h'
theorem ex_le_const (μ : Law α) {φ : α → ℝ} {c : ℝ} (h : ∀ a, φ a ≤ c) : μ.ex φ ≤ c :=
  (μ.ex_mono h).trans_eq (μ.ex_const c)
theorem const_le_ex (μ : Law α) {φ : α → ℝ} {c : ℝ} (h : ∀ a, c ≤ φ a) : c ≤ μ.ex φ :=
  (μ.ex_const c).ge.trans (μ.ex_mono h)
theorem abs_ex_sub_le (μ : Law α) {φ ψ e : α → ℝ} (h : ∀ a, |φ a - ψ a| ≤ e a) : |μ.ex φ - μ.ex ψ| ≤ μ.ex e := by
  rw [← μ.ex_sub, abs_le, ← μ.ex_neg]
  exact ⟨μ.ex_mono fun a => (abs_le.1 (h a)).1, μ.ex_mono fun a => (abs_le.1 (h a)).2⟩
theorem abs_ex_sub_le_const (μ : Law α) {φ ψ : α → ℝ} {c : ℝ} (h : ∀ a, |φ a - ψ a| ≤ c) : |μ.ex φ - μ.ex ψ| ≤ c :=
  μ.ex_const c ▸ μ.abs_ex_sub_le h
theorem abs_ex_sub_const_le (μ : Law α) {φ : α → ℝ} {b c : ℝ} (h : ∀ a, |φ a - b| ≤ c) : |μ.ex φ - b| ≤ c :=
  μ.ex_const b ▸ μ.abs_ex_sub_le_const h

/-- The second moment bounds the squared mean from above. -/
theorem ex_sq_le (μ : Law α) (φ : α → ℝ) : μ.ex φ ^ 2 ≤ μ.ex fun a => φ a ^ 2 := by
  have tangent := μ.ex_mono fun a => show 2 * μ.ex φ * φ a - μ.ex φ ^ 2 ≤ φ a ^ 2 by
    linarith [two_mul_le_add_sq (μ.ex φ) (φ a)]
  rw [ex_sub, ex_const_mul, ex_const] at tangent
  linarith

/-- A variable of absolute value at most 1 has variance at most 1. -/
theorem ex_sub_ex_sq_le (μ : Law α) {u : α → ℝ} (hu : ∀ a, |u a| ≤ 1) :
    (μ.ex fun a => (u a - μ.ex u) ^ 2) ≤ 1 :=
  calc (μ.ex fun a => (u a - μ.ex u) ^ 2) ≤ μ.ex fun a => 1 + μ.ex u ^ 2 - 2 * μ.ex u * u a :=
        μ.ex_mono fun a => by linarith [(sq_le_one_iff_abs_le_one _).2 (hu a)]
    _ = 1 - μ.ex u ^ 2 := by
        rw [ex_sub, ex_const, ex_const_mul]
        ring
    _ ≤ 1 := sub_le_self _ (sq_nonneg _)

@[simp] theorem pure_bind (a : α) (f : α → Law β) : (pure a).bind f = f a := rfl
@[simp] theorem bind_pure (μ : Law α) : μ.bind pure = μ := rfl
@[simp] theorem bind_bind (μ : Law α) (f : α → Law β) (g : β → Law γ) :
    (μ.bind f).bind g = μ.bind fun a => (f a).bind g := rfl
@[simp] theorem map_map (μ : Law α) (f : α → β) (g : β → γ) : (μ.map f).map g = μ.map fun a => g (f a) := rfl
@[simp] theorem map_bind (μ : Law α) (f : α → β) (g : β → Law γ) : (μ.map f).bind g = μ.bind fun a => g (f a) := rfl
@[simp] theorem bind_map (μ : Law α) (f : α → Law β) (g : β → γ) :
    (μ.bind f).map g = μ.bind fun a => (f a).map g := rfl
@[simp] theorem map_id (μ : Law α) : (μ.map fun a => a) = μ := rfl
@[simp] theorem bind_const (μ : Law α) (ν : Law β) : (μ.bind fun _ => ν) = ν :=
  ext' fun _ => μ.ex_const _
@[simp] theorem map_const (μ : Law α) (b : β) : (μ.map fun _ => b) = pure b :=
  μ.bind_const _
theorem pr_eq (μ : Law α) (E : α → Prop) [DecidablePred E] : μ.pr E = μ.ex fun a => if E a then 1 else 0 := by
  unfold pr
  congr!
theorem ex_eq_sum [Fintype α] (μ : Law α) (φ : α → ℝ) : μ.ex φ = ∑ a, μ.pr (· = a) * φ a := by
  classical
  have h : φ = fun x => ∑ a, φ a * if x = a then 1 else 0 := funext fun x => by simp
  conv_lhs => rw [h]
  simp only [ex_sum, ex_const_mul, pr_eq, mul_comm]

theorem sum_pr [Fintype α] (μ : Law α) : ∑ a, μ.pr (· = a) = 1 := by
  simpa using (μ.ex_eq_sum fun _ => 1).symm

theorem ex_sub_ex [Fintype α] (μ ν : Law α) (φ : α → ℝ) :
    μ.ex φ - ν.ex φ = ∑ a, (μ.pr (· = a) - ν.pr (· = a)) * φ a := by
  simp only [μ.ex_eq_sum φ, ν.ex_eq_sum φ, sub_mul, Finset.sum_sub_distrib]
theorem bind_congr (μ : Law α) {f g : α → Law β} (h : ∀ a, f a = g a) : μ.bind f = μ.bind g := funext h ▸ rfl
theorem bind_comm [Finite α] (μ : Law α) (ν : Law β) (f : α → β → Law γ) :
    (μ.bind fun a => ν.bind fun b => f a b) = ν.bind fun b => μ.bind fun a => f a b := by
  have := Fintype.ofFinite α
  refine ext' fun φ => ?_
  simp only [ex_bind, ex_eq_sum μ, ex_sum, ex_const_mul]

theorem ex_comm [Finite α] (μ : Law α) (ν : Law β) (f : α → β → ℝ) :
    (μ.ex fun a => ν.ex fun b => f a b) = ν.ex fun b => μ.ex fun a => f a b :=
  congrArg (·.ex fun x => x) (μ.bind_comm ν fun a b => .pure (f a b))
@[simp] theorem prod_map_fst (μ : Law α) (ν : Law β) : (μ.prod ν).map Prod.fst = μ :=
  (μ.bind_congr fun a => ν.map_const a).trans μ.bind_pure

theorem ex_prod_mul (μ : Law α) (ν : Law β) (f : α → ℝ) (g : β → ℝ) :
    ((μ.prod ν).ex fun w => f w.1 * g w.2) = μ.ex f * ν.ex g := by
  simp only [prod, ex_bind, ex_map, ex_const_mul, mul_comm _ (ν.ex _)]

theorem bind_prod_left (ρ : Law γ) (μ : γ → Law α) (ν : Law β) :
    (ρ.bind fun ξ => (μ ξ).prod ν) = (ρ.bind μ).prod ν := rfl
theorem bind_prod_right [Finite γ] (ρ : Law γ) (μ : Law α) (ν : γ → Law β) :
    (ρ.bind fun ξ => μ.prod (ν ξ)) = μ.prod (ρ.bind ν) := ρ.bind_comm μ _
theorem ext_pr [Finite α] {μ ν : Law α} (h : ∀ a, μ.pr (· = a) = ν.pr (· = a)) : μ = ν := by
  have := Fintype.ofFinite α
  exact ext' fun φ => by simp only [ex_eq_sum, h]
theorem pr_nonneg (μ : Law α) (E : α → Prop) : 0 ≤ μ.pr E :=
  μ.ex_nonneg _ fun a => by split_ifs <;> norm_num
theorem pr_le_one (μ : Law α) (E : α → Prop) : μ.pr E ≤ 1 :=
  μ.ex_le_const fun a => by split_ifs <;> norm_num
theorem pr_mono (μ : Law α) {E E' : α → Prop} (h : ∀ a, E a → E' a) : μ.pr E ≤ μ.pr E' :=
  μ.ex_mono fun a => by
    by_cases hE : E a
    · simp [hE, h a hE]
    · split_ifs <;> norm_num
theorem pr_not (μ : Law α) (E : α → Prop) : (μ.pr fun a => ¬E a) = 1 - μ.pr E := by
  classical
  rw [pr_eq, pr_eq, ← μ.ex_const 1, ← ex_sub]
  exact congrArg μ.ex (funext fun a => by by_cases h : E a <;> simp [h])
theorem pr_or_le (μ : Law α) (E E' : α → Prop) : (μ.pr fun a => E a ∨ E' a) ≤ μ.pr E + μ.pr E' := by
  classical
  rw [pr_eq, pr_eq, pr_eq, ← ex_add]
  exact μ.ex_mono fun a => by by_cases h : E a <;> by_cases h' : E' a <;> simp [h, h']
theorem pr_exists_le {ι : Type} [Fintype ι] (μ : Law α) (E : ι → α → Prop) :
    (μ.pr fun a => ∃ i, E i a) ≤ ∑ i, μ.pr (E i) := by
  classical
  simp only [pr_eq, ← ex_sum]
  refine μ.ex_mono fun a => ?_
  have h0 : ∀ i ∈ Finset.univ, (0 : ℝ) ≤ if E i a then 1 else 0 := fun i _ => by split_ifs <;> norm_num
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    simpa only [ite_eq_left hi] using Finset.single_le_sum h0 (Finset.mem_univ i)
  · exact Finset.sum_nonneg h0
/-- Union bound when every event has probability at most `p`. -/
theorem pr_exists_le_card_mul_const {ι : Type} [Fintype ι] (μ : Law α) {E : ι → α → Prop} {p : ℝ}
    (h : ∀ i, μ.pr (E i) ≤ p) : (μ.pr fun a => ∃ i, E i a) ≤ Fintype.card ι * p :=
  (μ.pr_exists_le E).trans ((Finset.sum_le_card_nsmul _ _ p fun i _ => h i).trans_eq (nsmul_eq_mul _ _))
/-- If the probabilities of some events sum to less than one, there is a point outside all of them. -/
theorem exists_forall_not {ι : Type} [Fintype ι] (μ : Law α) {E : ι → α → Prop} (h : ∑ i, μ.pr (E i) < 1) :
    ∃ ω, ∀ i, ¬E i ω := by
  by_contra! all
  have sure : (μ.pr fun ω => ∃ i, E i ω) = 1 := by simp [pr, all]
  exact ((μ.pr_exists_le E).trans_lt h).ne sure
@[simp] theorem pr_map (μ : Law α) (f : α → β) (E : β → Prop) : (μ.map f).pr E = μ.pr fun a => E (f a) :=
  rfl
@[simp] theorem pr_bind (μ : Law α) (f : α → Law β) (E : β → Prop) : (μ.bind f).pr E = μ.ex fun a => (f a).pr E :=
  rfl
/-- Averaging argument: at some point the value does not exceed the mean. -/
theorem exists_le_ex [Finite α] (μ : Law α) (φ : α → ℝ) : ∃ a, φ a ≤ μ.ex φ := by
  have : Nonempty α := μ.nonempty
  obtain ⟨a, ha⟩ := Finite.exists_min φ
  exact ⟨a, μ.const_le_ex ha⟩
/-- Markov's inequality. -/
theorem pr_ge_le (μ : Law α) {φ : α → ℝ} (h : ∀ a, 0 ≤ φ a) {c : ℝ} (hc : 0 < c) :
    (μ.pr fun a => c ≤ φ a) ≤ μ.ex φ / c := by
  classical
  rw [le_div_iff₀ hc, mul_comm, pr_eq, ← ex_const_mul]
  refine μ.ex_mono fun a => ?_
  split_ifs with hE
  · simpa using hE
  · simpa using h a
end Law

end Pke
