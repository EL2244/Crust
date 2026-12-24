import Shared.Probability.Basic

/-!
# Counting in the reals

Sets are predicates here, and their sizes are real numbers, so that they can be added to probabilities and averaged. A size is
a sum of indicators, and `count_eq_card` says that it is the usual cardinality.
-/

noncomputable section
namespace ShortCollisions

variable {α β γ : Type*}

open Classical in
/-- The indicator of a proposition. -/
def ind (p : Prop) : ℝ := if p then 1 else 0

section
variable {p q r : Prop}

theorem ind_of (h : p) : ind p = 1 := ite_eq_left h
theorem ind_of_not (h : ¬p) : ind p = 0 := ite_eq_right h
@[simp] theorem ind_true : ind True = 1 := ind_of trivial
@[simp] theorem ind_false : ind False = 0 := ind_of_not id
theorem ind_eq_ite (p : Prop) [Decidable p] : ind p = if p then 1 else 0 := by by_cases h : p <;> simp [h]
theorem ind_nonneg (p : Prop) : 0 ≤ ind p := by by_cases h : p <;> simp [h]
theorem ind_le_one (p : Prop) : ind p ≤ 1 := by by_cases h : p <;> simp [h]
theorem ind_congr (h : p ↔ q) : ind p = ind q := by rw [h]
theorem ind_and (p q : Prop) : ind (p ∧ q) = ind p * ind q := by by_cases h : p <;> simp [h]

theorem ind_le {x : ℝ} (h0 : 0 ≤ x) (h1 : p → 1 ≤ x) : ind p ≤ x := by
  by_cases h : p
  · exact (ind_of h).le.trans (h1 h)
  · exact (ind_of_not h).le.trans h0

theorem ind_mono (h : p → q) : ind p ≤ ind q := ind_le (ind_nonneg q) fun hp => (ind_of (h hp)).ge

theorem ind_le_add (h : p → q ∨ r) : ind p ≤ ind q + ind r :=
  ind_le (add_nonneg (ind_nonneg _) (ind_nonneg _)) fun hp => by
    rcases h hp with h | h <;> linarith [ind_of h, ind_nonneg q, ind_nonneg r]

theorem ind_mul_le {x : ℝ} (p : Prop) (h : 0 ≤ x) : ind p * x ≤ x := mul_le_of_le_one_left h (ind_le_one p)

theorem ind_mul_le_ind_mul {x y : ℝ} (h : p → x ≤ y) : ind p * x ≤ ind p * y := by
  by_cases hp : p
  · simpa [hp] using h hp
  · simp [hp]

theorem ind_mul_congr {x y : ℝ} (h : p → x = y) : ind p * x = ind p * y :=
  le_antisymm (ind_mul_le_ind_mul fun hp => (h hp).le) (ind_mul_le_ind_mul fun hp => (h hp).ge)

end

theorem ex_ind (μ : Law α) (E : α → Prop) : (μ.ex fun a => ind (E a)) = μ.pr E := rfl

section
variable [Fintype α] [Fintype β] {p q r : α → Prop}

/-- The number of elements that satisfy `p`. -/
def count (p : α → Prop) : ℝ := ∑ a, ind (p a)

theorem count_eq_card (p : α → Prop) [DecidablePred p] : count p = (Finset.univ.filter p).card := by
  simp [count, ind_eq_ite]

theorem count_mem (s : Finset α) : count (· ∈ s) = s.card := by classical simp [count_eq_card]
@[simp] theorem count_true : (count fun _ : α => True) = Fintype.card α := by simp [count]
@[simp] theorem count_false : (count fun _ : α => False) = 0 := by simp [count]
theorem count_nonneg (p : α → Prop) : 0 ≤ count p := Finset.sum_nonneg fun _ _ => ind_nonneg _
theorem count_mono (h : ∀ a, p a → q a) : count p ≤ count q := Finset.sum_le_sum fun a _ => ind_mono (h a)
theorem count_congr (h : ∀ a, p a ↔ q a) : count p = count q := Finset.sum_congr rfl fun a _ => ind_congr (h a)
theorem count_le_card (p : α → Prop) : count p ≤ Fintype.card α := (count_mono fun _ _ => trivial).trans count_true.le
theorem count_eq_zero (h : ∀ a, ¬p a) : count p = 0 := Finset.sum_eq_zero fun a _ => ind_of_not (h a)

theorem one_le_count {a : α} (h : p a) : 1 ≤ count p :=
  (ind_of h).ge.trans (Finset.single_le_sum (f := fun a => ind (p a)) (fun _ _ => ind_nonneg _) (Finset.mem_univ a))

theorem ind_exists_le (p : α → Prop) : ind (∃ a, p a) ≤ count p := ind_le (count_nonneg p) fun ⟨_, h⟩ => one_le_count h

theorem count_le_add (h : ∀ a, p a → q a ∨ r a) : count p ≤ count q + count r :=
  (Finset.sum_le_sum fun a _ => ind_le_add (h a)).trans Finset.sum_add_distrib.le

theorem count_eq (a : α) : count (· = a) = 1 := by classical simp [count, ind_eq_ite]

theorem count_le_ind {c : Prop} (unique : ∀ a b, p a → p b → a = b) (h : ∀ a, p a → c) : count p ≤ ind c := by
  by_cases hp : ∃ a, p a
  · obtain ⟨a, ha⟩ := hp
    rw [ind_of (h a ha), ← count_eq a]
    exact count_mono fun b hb => unique b a hb ha
  · exact (count_eq_zero fun a ha => hp ⟨a, ha⟩).le.trans (ind_nonneg c)

theorem count_le_one (unique : ∀ a b, p a → p b → a = b) : count p ≤ 1 :=
  (count_le_ind unique fun _ _ => trivial).trans (ind_le_one _)

/-- Double counting. -/
theorem sum_count_comm (r : α → β → Prop) : ∑ a, count (r a) = ∑ b, count (r · b) := Finset.sum_comm

theorem count_prod (p : α × β → Prop) : count p = ∑ a, count fun b => p (a, b) := Fintype.sum_prod_type _

/-- The union bound. -/
theorem count_le_sum {r : β → α → Prop} (h : ∀ a, p a → ∃ b, r b a) : count p ≤ ∑ b, count (r b) := by
  rw [sum_count_comm]
  exact Finset.sum_le_sum fun a _ => (ind_mono (h a)).trans (ind_exists_le _)

/-- A set that is covered by sets of size at most `k`, one for each element of `q`. -/
theorem count_le_mul {q : β → Prop} {r : β → α → Prop} {k : ℝ} (cover : ∀ a, p a → ∃ b, q b ∧ r b a)
    (small : ∀ b, q b → count (r b) ≤ k) : count p ≤ count q * k := by
  refine (count_le_sum cover).trans ((Finset.sum_le_sum fun b _ => ?_).trans (Finset.sum_mul _ _ _).ge)
  by_cases hb : q b
  · simpa [hb] using small b hb
  · simp [hb]

theorem count_le_of_surj {q : β → Prop} (f : β → α) (h : ∀ a, p a → ∃ b, q b ∧ a = f b) : count p ≤ count q :=
  (count_le_mul (r := fun b a => a = f b) h fun b _ => (count_eq (f b)).le).trans (mul_one _).le

theorem count_le_of_inj {q : β → Prop} (f : α → β) (maps : ∀ a, p a → q (f a))
    (inj : ∀ a b, p a → p b → f a = f b → a = b) : count p ≤ count q :=
  (count_le_mul (r := fun b a => p a ∧ f a = b) (fun a ha => ⟨f a, maps a ha, ha, rfl⟩)
    fun _ _ => count_le_one fun a b ha hb => inj a b ha.1 hb.1 (ha.2.trans hb.2.symm)).trans (mul_one _).le

theorem count_le_card_of_surj (f : β → α) (h : ∀ a, p a → ∃ b, a = f b) : count p ≤ Fintype.card β :=
  (count_le_of_surj (q := fun _ => True) f fun a ha => (h a ha).imp fun _ e => ⟨trivial, e⟩).trans count_true.le

theorem ex_count (μ : Law γ) (p : γ → α → Prop) : (μ.ex fun c => count (p c)) = ∑ a, μ.pr (p · a) :=
  μ.ex_sum Finset.univ fun a c => ind (p c a)

theorem pr_unif_eq_count [Nonempty α] (p : α → Prop) : (unif α).pr p = count p / Fintype.card α := ex_unif α _

end

/-! ## Comparing expectations fibre by fibre -/

/-- To compare two expectations, compare their parts on each value of a key. -/
theorem ex_le_of_fibres {μ : Law α} {ν : Law β} (X : α → γ) (Y : β → γ) {f : α → ℝ} {g : β → ℝ} (nonneg : ∀ b, 0 ≤ g b)
    (h : ∀ a₀ ∈ μ.support, (μ.ex fun a => ind (X a = X a₀) * f a) ≤ ν.ex fun b => ind (Y b = X a₀) * g b) :
    μ.ex f ≤ ν.ex g := by
  classical
  have total (x : γ) : ∑ c ∈ μ.support.image X, ind (x = c) = ind (x ∈ μ.support.image X) := by
    simp only [ind_eq_ite, Finset.sum_ite_eq]
  calc μ.ex f = ∑ c ∈ μ.support.image X, μ.ex fun a => ind (X a = c) * f a := by
        rw [← Law.ex_sum]
        exact μ.ex_congr_support fun a ha => by rw [← Finset.sum_mul, total, ind_of (Finset.mem_image_of_mem X ha), one_mul]
    _ ≤ ∑ c ∈ μ.support.image X, ν.ex fun b => ind (Y b = c) * g b := Finset.sum_le_sum fun c hc => by
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hc
        exact h a ha
    _ ≤ ν.ex g := by
        rw [← Law.ex_sum]
        exact ν.ex_mono fun b => by rw [← Finset.sum_mul, total]; exact ind_mul_le _ (nonneg b)

/-- The same for events. This is the H-coefficient technique. -/
theorem pr_le_of_fibres {μ : Law α} {ν : Law β} (X : α → γ) (Y : β → γ) {E : α → Prop} {G : β → Prop} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ a₀ ∈ μ.support, E a₀ → μ.pr (X · = X a₀) ≤ c * ν.pr fun b => Y b = X a₀ ∧ G b) : μ.pr E ≤ c * ν.pr G := by
  rw [← ex_ind, ← ex_ind, ← Law.ex_const_mul]
  refine ex_le_of_fibres X Y (fun b => mul_nonneg hc (ind_nonneg _)) fun a₀ _ => ?_
  simp only [mul_left_comm _ c, Law.ex_const_mul, ← ind_and, ex_ind]
  by_cases some : ∃ a ∈ μ.support, X a = X a₀ ∧ E a
  · obtain ⟨a, ha, same, hE⟩ := some
    exact (μ.pr_mono fun _ h => h.1).trans (same ▸ h a ha hE)
  · rw [Law.pr_eq_zero_iff.2 fun a ha h => some ⟨a, ha, h⟩]
    exact mul_nonneg hc (ν.pr_nonneg _)

theorem classes_eq_iff {r : α → α → Prop} (h : Equivalence r) (a a₀ : α) : r a = r a₀ ↔ r a₀ a :=
  ⟨fun e => e ▸ h.refl a, fun e => funext fun _ => propext ⟨h.trans e, h.trans (h.symm e)⟩⟩

end ShortCollisions
