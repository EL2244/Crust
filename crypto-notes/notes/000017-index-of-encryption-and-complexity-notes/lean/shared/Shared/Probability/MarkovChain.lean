import Shared.Probability.Uniform
import Shared.Probability.Duality.Farkas

/-!
# Markov chains

A chain is a map `K : α → Law α`, which gives the law of the next state. A finite chain has a stationary law, and a
spectral gap gives fast mixing.
-/

noncomputable section

variable {α : Type*}

namespace Law

/-! ## Definitions -/

/-- The law after `t` steps of the chain `K`, started from `μ`. -/
def steps (μ : Law α) (K : α → Law α) : ℕ → Law α
  | 0 => μ
  | t + 1 => (μ.steps K t).bind K

/-- A step of `K` preserves the law `π`. -/
def IsStationary (π : Law α) (K : α → Law α) : Prop := π.bind K = π

/-- Detailed balance. -/
def IsReversible (π : Law α) (K : α → Law α) : Prop := ∀ x y, π.mass x * (K x).mass y = π.mass y * (K y).mass x

/-- The Dirichlet form. -/
def dirichlet (π : Law α) (K : α → Law α) (f : α → ℝ) : ℝ := (π.ex fun x => (K x).ex fun y => (f y - f x) ^ 2) / 2

/-- The Poincaré inequality. If the chain is reversible for `π`, and `π` has full support, it says that the second
eigenvalue is at most `1 - γ`. -/
def HasSpectralGap (π : Law α) (K : α → Law α) (γ : ℝ) : Prop := ∀ f, γ * π.variance f ≤ π.dirichlet K f

/-- Averaging over a step multiplies variances by at most `r`. If `π` is stationary and has full support, this
says that the second singular value is at most `√r`. -/
def ContractsVariance (π : Law α) (K : α → Law α) (r : ℝ) : Prop :=
  ∀ f, (π.variance fun x => (K x).ex f) ≤ r * π.variance f

variable {π : Law α} {K : α → Law α} {γ r θ : ℝ}

/-! ## Steps -/

@[simp] theorem steps_zero (μ : Law α) (K : α → Law α) : μ.steps K 0 = μ := rfl

theorem steps_succ (μ : Law α) (K : α → Law α) (t : ℕ) : μ.steps K (t + 1) = (μ.steps K t).bind K := rfl

theorem steps_add (μ : Law α) (K : α → Law α) (s t : ℕ) : μ.steps K (s + t) = (μ.steps K s).steps K t := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg (·.bind K) ih

theorem steps_succ' (μ : Law α) (K : α → Law α) (t : ℕ) : μ.steps K (t + 1) = (μ.bind K).steps K t := by
  rw [add_comm, steps_add, steps_succ, steps_zero]

theorem steps_eq_bind (μ : Law α) (K : α → Law α) (t : ℕ) : μ.steps K t = μ.bind fun x => (Law.pure x).steps K t := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg (·.bind K) ih

/-! ## Stationary laws -/

theorem IsStationary.ex (h : π.IsStationary K) (f : α → ℝ) : (π.ex fun x => (K x).ex f) = π.ex f :=
  congrArg (·.ex f) h

theorem IsStationary.steps (h : π.IsStationary K) (t : ℕ) : π.steps K t = π := by
  induction t with
  | zero => rfl
  | succ t ih => rwa [steps_succ, ih]

theorem IsReversible.isStationary (h : π.IsReversible K) : π.IsStationary K := ext_mass fun y => by
  classical
  rw [mass_bind, π.ex_eq_sum_of_subset (Finset.subset_union_left (s₂ := (K y).support)),
    Finset.sum_congr rfl fun x _ => h x y, ← Finset.mul_sum, sum_mass_of_subset _ Finset.subset_union_right, mul_one]

/-- A walk that applies a random bijection preserves the uniform law. -/
theorem isStationary_unif [Finite α] [Nonempty α] {G : Type*} (ν : Law G) {act : G → α → α}
    (h : ∀ g, Function.Bijective (act g)) : (unif α).IsStationary fun x => ν.map (act · x) :=
  (bind_comm _ _ _).trans ((ν.bind_congr fun g => law_bijective (h g)).trans (ν.bind_const _))

/-- Every finite chain has a stationary law. -/
theorem exists_isStationary [Finite α] [Nonempty α] (K : α → Law α) : ∃ π : Law α, π.IsStationary K := by
  have := Fintype.ofFinite α
  have drift (x : α) : ∃ d : (α → ℝ) →ₗ[ℝ] ℝ, ∀ f, d f = (K x).ex f - f x :=
    ⟨⟨⟨(K x).ex, (K x).ex_add⟩, (K x).ex_const_mul⟩ - LinearMap.proj x, fun _ => rfl⟩
  choose d hd using drift
  -- no function can drift upwards at its maximum
  rcases gordan d with ⟨f, up⟩ | ⟨p, p0, p1, hp⟩
  · obtain ⟨x, top⟩ := Finite.exists_max f
    exact ((up x).not_ge ((hd x f).trans_le (sub_nonpos.2 ((K x).ex_le_const top)))).elim
  · simp only [hd, mul_sub, Finset.sum_sub_distrib, sub_eq_zero] at hp
    exact ⟨ofMass p p0 p1, ext' hp⟩

/-! ## From a spectral gap to mixing -/

theorem IsStationary.dirichlet_eq (h : π.IsStationary K) (f : α → ℝ) :
    π.dirichlet K f = (π.ex fun x => f x ^ 2) - π.ex fun x => f x * (K x).ex f := by
  have expand (x y) : (f y - f x) ^ 2 = f y ^ 2 + f x ^ 2 - 2 * (f x * f y) := by ring
  simp only [dirichlet, expand, ex_sub, ex_add, ex_const, ex_const_mul, h.ex]
  ring

/-- A chain that stays in place with probability at least `θ` turns its spectral gap into a contraction. It need not be
reversible. -/
theorem HasSpectralGap.contractsVariance (gap : π.HasSpectralGap K γ) (h : π.IsStationary K) (nonneg : 0 ≤ θ)
    (stay : ∀ x, θ ≤ (K x).mass x) : π.ContractsVariance K (1 - 2 * θ * γ) := fun f => by
  classical
  have point (x) : θ * ((K x).ex fun y => (f y - f x) ^ 2) ≤ ((K x).ex fun y => f y ^ 2) - (K x).ex f ^ 2 := by
    have cs := (K x).ex_mul_sq_le (fun y => if y = x then 0 else 1) fun y => f y - f x
    have first : ((K x).ex fun y => (if y = x then 0 else 1) * (f y - f x)) = (K x).ex f - f x := by
      rw [ex_congr _ (ψ := fun y => f y - f x) fun y => by by_cases e : y = x <;> simp [e], ex_sub, ex_const]
    have moves : ((K x).ex fun y => (if y = x then 0 else 1 : ℝ) ^ 2) = 1 - (K x).mass x := by
      rw [mass_def, ← pr_not, pr_eq]
      exact ex_congr _ fun y => by by_cases e : y = x <;> simp [e]
    have second : ((K x).ex fun y => (f y - f x) ^ 2) = ((K x).ex fun y => f y ^ 2) - 2 * (K x).ex f * f x + f x ^ 2 := by
      simp only [sub_sq, ex_add, ex_sub, ex_const, ex_mul_const, ex_const_mul]
    rw [first, moves] at cs
    linarith [mul_le_mul_of_nonneg_right (stay x) ((K x).ex_nonneg (fun y => (f y - f x) ^ 2) fun _ => sq_nonneg _)]
  have mean := π.ex_mono point
  rw [ex_const_mul, ex_sub, h.ex] at mean
  have poincare := mul_le_mul_of_nonneg_left (gap f) nonneg
  rw [dirichlet, variance_eq] at poincare
  rw [variance_eq, variance_eq, h.ex]
  linarith

theorem ContractsVariance.steps (h : π.ContractsVariance K r) (nonneg : 0 ≤ r) (t : ℕ) :
    π.ContractsVariance (fun x => (Law.pure x).steps K t) (r ^ t) := by
  induction t with
  | zero => exact fun f => by simp
  | succ t ih =>
    intro f
    rw [pow_succ, mul_assoc]
    exact (ih fun x => (K x).ex f).trans (mul_le_mul_of_nonneg_left (h f) (pow_nonneg nonneg t))

/-- After `t` steps from `x`, every mean is close to its stationary value. -/
theorem ContractsVariance.sq_sub_le (h : π.ContractsVariance K r) (st : π.IsStationary K) (nonneg : 0 ≤ r) (t : ℕ) (x : α)
    (f : α → ℝ) : π.mass x * (((Law.pure x).steps K t).ex f - π.ex f) ^ 2 ≤ r ^ t * π.variance f := by
  refine le_trans ?_ (h.steps nonneg t f)
  have mean : (π.ex fun x => ((Law.pure x).steps K t).ex f) = π.ex f := by rw [← ex_bind, ← steps_eq_bind, st.steps]
  rw [variance, mean]
  exact π.mass_mul_le_ex (φ := fun x => (((Law.pure x).steps K t).ex f - π.ex f) ^ 2) (fun _ => sq_nonneg _) x

/-- The standard bound on the statistical distance after `t` steps from `x`. -/
theorem ContractsVariance.close (h : π.ContractsVariance K r) (st : π.IsStationary K) (nonneg : 0 ≤ r) (t : ℕ) {x : α}
    (hx : 0 < π.mass x) : Close (√(r ^ t / π.mass x) / 2) ((Law.pure x).steps K t) π := fun E => by
  classical
  have var : (π.variance fun a => if E a then 1 else 0) ≤ 1 / 4 := by
    rw [variance_eq, ex_congr _ (ψ := fun a => if E a then 1 else 0) fun a => by by_cases e : E a <;> simp [e]]
    linarith [sq_nonneg ((π.ex fun a => if E a then 1 else 0) - 1 / 2)]
  have le := (h.sq_sub_le st nonneg t x _).trans (mul_le_mul_of_nonneg_left var (pow_nonneg nonneg t))
  rw [← pr_eq, ← pr_eq] at le
  rw [le_div_iff₀ two_pos]
  refine Real.le_sqrt_of_sq_le ?_
  rw [le_div_iff₀ hx, mul_pow, sq_abs]
  linarith

end Law
