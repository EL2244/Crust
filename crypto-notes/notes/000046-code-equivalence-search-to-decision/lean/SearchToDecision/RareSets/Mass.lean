import SearchToDecision.Analysis.Noise

/-!
# The mass of an event under a density

Section 11.2 follows a nonnegative function `ν` on generator matrices as it is smoothed by `T`. The *mass* of an event under
`ν` is the mean of `ν` times the indicator of the event.
-/

noncomputable section
namespace SearchToDecision
namespace RareSets

open Classical in
/-- The indicator of a proposition. -/
def ind (P : Prop) : ℝ := if P then 1 else 0

theorem ind_true {P : Prop} (h : P) : ind P = 1 := ite_eq_left h

theorem ind_false {P : Prop} (h : ¬P) : ind P = 0 := ite_eq_right h

theorem ind_nonneg (P : Prop) : 0 ≤ ind P := by grind [ind]

positivity_lemma ind_nonneg

theorem ind_le_one (P : Prop) : ind P ≤ 1 := by grind [ind]

theorem abs_ind_le (P : Prop) : |ind P| ≤ 1 := by grind [ind]

theorem ind_and (P Q : Prop) : ind (P ∧ Q) = ind P * ind Q := by grind [ind]

theorem ind_or_le (P Q : Prop) : ind (P ∨ Q) ≤ ind P + ind Q := by grind [ind]

theorem ind_le {P : Prop} {c : ℝ} (nonneg : 0 ≤ c) (h : P → 1 ≤ c) : ind P ≤ c := by grind [ind]

theorem mul_ind_le {P : Prop} {a c : ℝ} (nonneg : 0 ≤ c) (h : P → a ≤ c) : a * ind P ≤ c := by
  by_cases P <;> simp_all [ind]

@[gcongr] theorem ind_mono {P Q : Prop} (h : P → Q) : ind P ≤ ind Q := by grind [ind]

theorem pr_eq_ex_ind {α : Type} (μ : Law α) (E : α → Prop) : μ.pr E = μ.ex fun a => ind (E a) := rfl

section
variable {Ω : Type} [Finite Ω] [Nonempty Ω] {ν ν' φ : Ω → ℝ} {P Q R : Ω → Prop}

/-- The mass of the event `P` under `ν`. -/
def massOn (ν : Ω → ℝ) (P : Ω → Prop) : ℝ := 𝔼 x, ν x * ind (P x)

theorem massOn_nonneg (hν : ∀ x, 0 ≤ ν x) (P : Ω → Prop) : 0 ≤ massOn ν P :=
  Law.ex_nonneg _ _ fun x => mul_nonneg (hν x) (ind_nonneg _)

theorem massOn_mono (le : ∀ x, ν x ≤ ν' x) (P : Ω → Prop) : massOn ν P ≤ massOn ν' P :=
  Law.ex_mono _ fun x => by grw [le x]

theorem massOn_add_massOn_not (ν : Ω → ℝ) (P : Ω → Prop) : massOn ν P + massOn ν (fun x => ¬P x) = 𝔼 x, ν x := by
  rw [massOn, massOn, ← Law.ex_add]
  exact Law.ex_congr _ fun x => by grind [ind]

/-- The union bound. -/
theorem massOn_le_add (hν : ∀ x, 0 ≤ ν x) (cover : ∀ x, P x → Q x ∨ R x) : massOn ν P ≤ massOn ν Q + massOn ν R := by
  rw [massOn, massOn, massOn, ← Law.ex_add]
  refine Law.ex_mono _ fun x => ?_
  have := hν x
  grw [ind_mono (cover x), ind_or_le, mul_add]

theorem massOn_exists_le {J : Type} [Fintype J] (hν : ∀ x, 0 ≤ ν x) (P : J → Ω → Prop) :
    massOn ν (fun x => ∃ i, P i x) ≤ ∑ i, massOn ν (P i) := by
  simp only [massOn, ← Law.ex_sum]
  have nonneg (x i) (_ : i ∈ Finset.univ) : 0 ≤ ν x * ind (P i x) := by positivity [hν x]
  refine Law.ex_mono _ fun x => mul_ind_le (Finset.sum_nonneg (nonneg x)) fun ⟨i, hi⟩ => ?_
  simpa only [ind_true hi, mul_one] using Finset.single_le_sum (nonneg x) (Finset.mem_univ i)

/-- If a union of a few sets has much mass, then one of them has a fair share of it. -/
theorem exists_le_massOn {J : Type} [Fintype J] {P : J → Ω → Prop} {c C : ℝ} (hν : ∀ x, 0 ≤ ν x) (pos : 0 < c) (C_pos : 0 < C)
    (mass : C * c ≤ massOn ν fun x => ∃ i, P i x) (few : Fintype.card J ≤ C) : ∃ i, c ≤ massOn ν (P i) := by
  have total := mass.trans (massOn_exists_le hν P)
  have some := Finset.nonempty_of_sum_ne_zero ((mul_pos C_pos pos).trans_le total).ne'
  refine (Finset.exists_le_of_sum_le some ?_).imp fun _ => And.right
  grw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, few, total]

/-- Markov's inequality. -/
theorem mul_massOn_le {c : ℝ} (hν : ∀ x, 0 ≤ ν x) (hφ : ∀ x, 0 ≤ φ x) (large : ∀ x, 0 < ν x → P x → c ≤ φ x) :
    c * massOn ν P ≤ 𝔼 x, ν x * φ x := by
  rw [massOn, ← Law.ex_const_mul]
  refine Law.ex_mono _ fun x => ?_
  rcases (hν x).eq_or_lt with zero | pos
  · simp [← zero]
  · grw [mul_left_comm, mul_ind_le (hφ x) (large x pos)]

end

variable {F ρ ι : Type} [Field F] [Fintype F] [Fintype ρ] [Fintype ι]

theorem T_nonneg (m : ℕ) {f : Matrix ρ ι F → ℝ} (nonneg : ∀ x, 0 ≤ f x) (x : Matrix ρ ι F) : 0 ≤ T m f x := const_le_T m nonneg x

theorem T_ind_nonneg (m : ℕ) (P : Matrix ρ ι F → Prop) (x : Matrix ρ ι F) : 0 ≤ T m (fun z => ind (P z)) x :=
  T_nonneg m (fun _ => ind_nonneg _) x

positivity_lemma T_nonneg T_ind_nonneg

/-- Smoothing the density is the same as taking steps from a point drawn from it. -/
theorem massOn_T (m : ℕ) (ν : Matrix ρ ι F → ℝ) (P : Matrix ρ ι F → Prop) :
    massOn (T m ν) P = 𝔼 x, ν x * T m (fun z => ind (P z)) x :=
  (mean_mul_T m ν fun z => ind (P z)).symm

end RareSets

end SearchToDecision
