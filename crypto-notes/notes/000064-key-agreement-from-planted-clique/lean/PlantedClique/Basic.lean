import CliqueToHypergraph.Signs.Basic

/-!
# A little finite probability

The proof often needs only that a rare event stays rare when one distribution is replaced by another. So it can afford
to multiply probabilities by a factor, as well as to add a small error. This comparison is `Below`.

The file also has rules for exceptional events, the hybrids between two lists of independent samples, and the product of
many signs. As in the companion note 000188, a sign is a `Bool` and `sgn` gives the number ±1 that it stands for.
-/

noncomputable section

namespace PlantedClique

open CliqueToHypergraph Finset

variable {α β Ω : Type*} {c c' δ δ' : ℝ} {μ ν κ : Law α}

/-! ## Exceptional events -/

/-- A union bound for two things that can go wrong. -/
theorem pr_not_and_le {E F : α → Prop} (hE : μ.pr (¬E ·) ≤ δ) (hF : μ.pr (¬F ·) ≤ δ') :
    (μ.pr fun x => ¬(E x ∧ F x)) ≤ δ + δ' := (μ.pr_le_add fun _ => not_and_or.1).trans (add_le_add hE hF)

/-- If `f ≤ g` on good outcomes, and `f` never exceeds `g` by more than `c`, then their means compare. -/
theorem ex_le_add_mul_pr {good : α → Prop} {f g : α → ℝ} (usual : ∀ x ∈ μ.support, good x → f x ≤ g x)
    (always : ∀ x ∈ μ.support, f x - g x ≤ c) : μ.ex f ≤ μ.ex g + c * μ.pr (¬good ·) := by
  classical
  rw [Law.pr_eq, ← Law.ex_const_mul, ← Law.ex_add]
  refine μ.ex_mono_support fun x mem => ?_
  split_ifs with ok
  exacts [by linarith [usual x mem ok], by linarith [always x mem]]

/-! ## Hybrids -/

section

variable {ι : Type} [Fintype ι] [DecidableEq ι] (μ ν : ι → Law α)

/-- Independent samples, from `ν i` for `i ∈ S` and from `μ i` otherwise. -/
def hybrid (S : Finset ι) : Law (ι → α) := Law.pi fun i => if i ∈ S then ν i else μ i

@[simp] theorem hybrid_empty : hybrid μ ν ∅ = Law.pi μ := by simp [hybrid]

@[simp] theorem hybrid_univ : hybrid μ ν univ = Law.pi ν := by simp [hybrid]

/-- Neighboring hybrids differ only in how one more sample is drawn. -/
theorem hybrid_step {S : Finset ι} {i : ι} (fresh : i ∉ S) :
    (hybrid μ ν S = (hybrid μ ν S).bind fun x => (μ i).map (Function.update x i)) ∧
      hybrid μ ν (insert i S) = (hybrid μ ν S).bind fun x => (ν i).map (Function.update x i) := by
  simp only [hybrid, ← Law.pi_update]
  constructor <;> refine congrArg _ (funext fun j => ?_) <;> by_cases same : j = i <;> simp [same, fresh]

end

/-! ## Comparison up to a factor -/

/-- The law `μ` is at most `c` times `ν`, apart from a mass `δ`. For `c = 1` this is statistical distance. -/
def Below (c δ : ℝ) (μ ν : Law α) : Prop :=
  ∀ F : α → ℝ, (∀ x, 0 ≤ F x) → (∀ x, F x ≤ 1) → μ.ex F ≤ c * ν.ex F + δ

namespace Below

theorem refl (μ : Law α) : Below 1 0 μ μ := fun _ _ _ => by simp

theorem of_close (h : Close δ μ ν) : Below 1 δ μ ν := fun F low high => by
  linarith [(abs_le.1 (h.abs_ex_sub_le_mul low high)).2]

/-- It is enough that the likelihood ratio is at most `c` outside a rare event. -/
theorem of_mass_le [Fintype α] {bad : α → Prop} (hc : 0 ≤ c) (rare : μ.pr bad ≤ δ)
    (ratio : ∀ x, ¬bad x → μ.mass x ≤ c * ν.mass x) : Below c δ μ ν := fun F low high => by
  classical
  refine le_trans ?_ (add_le_add le_rfl rare)
  simp only [Law.pr_eq, Law.ex_eq_sum_mass, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  split_ifs with exceptional
  · linarith [mul_nonneg hc (mul_nonneg (ν.mass_nonneg x) (low x)),
      mul_le_mul_of_nonneg_left (high x) (μ.mass_nonneg x)]
  · linarith [mul_le_mul_of_nonneg_right (ratio x exceptional) (low x)]

theorem mono (h : Below c δ μ ν) (hc : c ≤ c') (hδ : δ ≤ δ') : Below c' δ' μ ν := fun F low high =>
  (h F low high).trans (add_le_add (mul_le_mul_of_nonneg_right hc (ν.ex_nonneg F low)) hδ)

theorem trans (h : Below c δ μ ν) (h' : Below c' δ' ν κ) (hc : 0 ≤ c) : Below (c * c') (δ + c * δ') μ κ :=
  fun F low high => by linarith [h F low high, mul_le_mul_of_nonneg_left (h' F low high) hc]

theorem close_trans (h : Close δ μ ν) (h' : Below c δ' ν κ) : Below c (δ + δ') μ κ := by
  simpa using (of_close h).trans h' zero_le_one

theorem pr_le (h : Below c δ μ ν) (E : α → Prop) : μ.pr E ≤ c * ν.pr E + δ :=
  h _ (fun _ => by split_ifs <;> norm_num) fun _ => by split_ifs <;> norm_num

/-- For a function with values up to `M`, the error is `M` times as large. -/
theorem ex_le_of_le (h : Below c δ μ ν) {F : α → ℝ} {M : ℝ} (pos : 0 < M) (low : ∀ x, 0 ≤ F x) (high : ∀ x, F x ≤ M) :
    μ.ex F ≤ c * ν.ex F + M * δ := by
  have scaled := h (fun x => F x / M) (fun x => div_nonneg (low x) pos.le) fun x => div_le_one_of_le₀ (high x) pos.le
  rwa [Law.ex_div_const, Law.ex_div_const, div_le_iff₀ pos, add_mul, mul_assoc, div_mul_cancel₀ _ pos.ne',
    mul_comm δ] at scaled

theorem close (h : Below 1 δ μ ν) : Close δ μ ν := close_of_pr_le fun E => by simpa using h.pr_le E

/-- The same further steps on both sides. -/
theorem bind_left (h : Below c δ μ ν) (f : α → Law β) : Below c δ (μ.bind f) (ν.bind f) := fun F low high =>
  h _ (fun x => (f x).ex_nonneg F low) fun x => (f x).ex_le_const high

theorem map (h : Below c δ μ ν) (f : α → β) : Below c δ (μ.map f) (ν.map f) := h.bind_left _

/-- The same first step on both sides. The comparison need only hold for its good outcomes. -/
theorem bind_of_good (π : Law Ω) {f g : Ω → Law α} (good : Ω → Prop) (hc : 0 ≤ c) (hδ : 0 ≤ δ)
    (h : ∀ ω ∈ π.support, good ω → Below c δ (f ω) (g ω)) :
    Below c (δ + π.pr (¬ good ·)) (π.bind f) (π.bind g) := fun F low high => by
  classical
  calc (π.bind f).ex F ≤ π.ex fun ω => c * (g ω).ex F + (δ + if ¬ good ω then 1 else 0) :=
        π.ex_mono_support fun ω mem => by
          split_ifs with ok
          · simpa using h ω mem ok F low high
          · linarith [(f ω).ex_le_const high, mul_nonneg hc ((g ω).ex_nonneg F low)]
    _ = _ := by simp only [Law.ex_add, Law.ex_const_mul, Law.ex_const, Law.pr_eq, Law.ex_bind]

theorem bind (π : Law Ω) {f g : Ω → Law α} (h : ∀ ω ∈ π.support, Below c δ (f ω) (g ω)) :
    Below c δ (π.bind f) (π.bind g) := fun F low high =>
  (π.ex_mono_support fun ω mem => h ω mem F low high).trans_eq <| by
    simp only [Law.ex_add, Law.ex_const_mul, Law.ex_const, Law.ex_bind]

/-- Independent samples can be replaced one at a time. -/
theorem pi {ι : Type} [Fintype ι] {μ ν : ι → Law α} (hc : 1 ≤ c) (hδ : 0 ≤ δ) (h : ∀ i, Below c δ (μ i) (ν i)) :
    Below (c ^ Fintype.card ι) (Fintype.card ι * c ^ Fintype.card ι * δ) (Law.pi μ) (Law.pi ν) := by
  classical
  have some (S : Finset ι) : Below (c ^ #S) (#S * c ^ #S * δ) (Law.pi μ) (hybrid μ ν S) := by
    induction S using Finset.induction_on with
    | empty => simpa using refl _
    | insert i S fresh ih =>
      have step := bind (hybrid μ ν S) fun x _ => (h i).map (Function.update x i)
      rw [← (hybrid_step μ ν fresh).1, ← (hybrid_step μ ν fresh).2] at step
      rw [card_insert_of_notMem fresh]
      refine (ih.trans step (pow_nonneg (by linarith) _)).mono le_rfl ?_
      rw [← add_mul, ← add_one_mul, Nat.cast_succ]
      grw [pow_le_pow_right₀ hc (#S).le_succ]
  simpa using some univ

end Below

/-! ## The product of many signs -/

/-- The product of the signs `b i`. -/
def signProduct {ι : Type} [Fintype ι] (b : ι → Bool) : Bool := #{i | b i = false} % 2 = 0

theorem sgn_signProduct {ι : Type} [Fintype ι] (b : ι → Bool) : sgn (signProduct b) = ∏ i, sgn (b i) := by
  have each (i) : sgn (b i) = if b i = false then -1 else 1 := by cases b i <;> rfl
  rw [prod_congr rfl fun i _ => each i, ← prod_filter, prod_const, signProduct, neg_one_pow_eq_pow_mod_two]
  rcases Nat.mod_two_eq_zero_or_one #{i | b i = false} with parity | parity <;> simp [parity]

end PlantedClique
