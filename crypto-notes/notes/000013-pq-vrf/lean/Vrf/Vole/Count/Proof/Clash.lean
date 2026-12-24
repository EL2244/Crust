import Vrf.Vole.Count.Statement.Tree
/-! # Counts at a twig whose leaves are even positions -/
noncomputable section
namespace Vrf.Vole.Count
open Classical Common Finset
open scoped ENNReal
variable {β γ S C : Type}

theorem tsum_ind_le {P : β → Prop} {Q : γ → Prop} (f : β → γ) (h : ∀ i, P i → Q (f i))
    (inj : ∀ i j, P i → P j → f i = f j → i = j) : ∑' i, ind (P i) ≤ ∑' x, ind (Q x) := by
  calc _ = ∑' i : {i | P i}, ind (Q (f i.1)) := by
        refine (tsum_congr fun i => ?_).trans (tsum_subtype {i | P i} fun i => ind (Q (f i))).symm
        by_cases p : P i
        · simp [Set.indicator, p, ind_pos (h i p)]
        · simp [Set.indicator, p]
    _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective (f := fun i : {i | P i} => f i.1)
      (fun i j e => Subtype.ext (inj _ _ i.2 j.2 e)) fun x => ind (Q x)
theorem tsum_ind_card [Fintype β] (P : β → Prop) : ∑' i, ind (P i) = (#{i | P i} : ℕ) := by
  simp [tsum_fintype, ind]
theorem tsum_sub_le [Subsingleton β] (c : ℝ≥0∞) : ∑' _ : β, c ≤ c := by
  cases isEmpty_or_nonempty β with
  | inl _ => simp
  | inr h => exact (tsum_eq_single h.some fun b n => (n (Subsingleton.elim _ _)).elim).le

variable [Fintype S]
theorem mult_card (h : S → C) (s : S) : mult h s = #{s' | h s' = h s} := by
  rw [mult, Nat.card_eq_fintype_card, Fintype.card_subtype]
theorem class_le {h : S → C} {k : ℕ} (m : ∀ s, mult h s ≤ k) (c : C) : #{s | c = h s} ≤ k := by
  by_cases e : ∃ s, c = h s
  · obtain ⟨s, rfl⟩ := e
    simpa only [mult_card, eq_comm] using m s
  · simp [filter_eq_empty_iff.2 fun s _ q => e ⟨s, q⟩]

variable [AddCommGroup S] {h₀ h₁ : S → C} {k : ℕ} {t : ℝ}
/-- At most k² pairs of a seed and an answer give two commitments. -/
theorem pairs_fit_le (m₀ : ∀ s, mult h₀ s ≤ k) (m₁ : ∀ s, mult h₁ s ≤ k) (c₀ c₁ : C) :
    #{x : S × S | c₀ = h₀ x.2 ∧ c₁ = h₁ (x.2 + x.1)} ≤ k ^ 2 := by
  refine (card_le_card_of_injOn (t := ({s | c₀ = h₀ s} : Finset S) ×ˢ ({s | c₁ = h₁ s} : Finset S)) (fun x => (x.2, x.2 + x.1))
    (fun x hx => by simpa using hx) fun x _ y _ e => ?_).trans ?_
  · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    exact Prod.ext (by simpa [show x.2 = y.2 from e₁] using e₂) e₁
  · rw [card_product, sq]; exact Nat.mul_le_mul (class_le m₀ _) (class_le m₁ _)
/-- The answers a at s, other seeds s' and answers a' at them that give equal commitments. -/
theorem clash_le (e₀ : Even k t h₀) (e₁ : Even k t h₁) (s : S) :
    (#{x : S × S × S | s ≠ x.2.1 ∧ h₀ x.1 = h₀ x.2.2 ∧ h₁ (x.1 + s) = h₁ (x.2.2 + x.2.1)} : ℝ) ≤ t * Fintype.card S := by
  have one : ∀ a, #{y : S × S | s ≠ y.1 ∧ h₀ a = h₀ y.2 ∧ h₁ (a + s) = h₁ (y.2 + y.1)} + 1 ≤ mult h₀ a * mult h₁ (a + s) := by
    intro a
    rw [mult_card, mult_card, ← card_product, ← card_insert_of_notMem (a := (s, a)) (by simp)]
    refine card_le_card_of_injOn (fun y => (y.2, y.2 + y.1)) (fun y hy => ?_) fun x _ y _ e => ?_
    · rcases mem_insert.1 hy with rfl | hy
      · simp
      · simp only [mem_filter, mem_univ, true_and] at hy
        simp [hy.2.1, hy.2.2]
    · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
      exact Prod.ext (by simpa [show x.2 = y.2 from e₁] using e₂) e₁
  have split : #{x : S × S × S | s ≠ x.2.1 ∧ h₀ x.1 = h₀ x.2.2 ∧ h₁ (x.1 + s) = h₁ (x.2.2 + x.2.1)} =
      ∑ a, #{y : S × S | s ≠ y.1 ∧ h₀ a = h₀ y.2 ∧ h₁ (a + s) = h₁ (y.2 + y.1)} := by
    simp only [card_filter, Fintype.sum_prod_type (f := fun x : S × S × S => _)]
  have shift : ∑ a, (mult h₁ (a + s) : ℝ) ^ 2 = ∑ a, (mult h₁ a : ℝ) ^ 2 :=
    Equiv.sum_comp (Equiv.addRight s) fun a => (mult h₁ a : ℝ) ^ 2
  have : ∑ a, ((#{y : S × S | s ≠ y.1 ∧ h₀ a = h₀ y.2 ∧ h₁ (a + s) = h₁ (y.2 + y.1)} : ℝ) + 1) ≤
      ∑ a, ((mult h₀ a : ℝ) ^ 2 + (mult h₁ (a + s) : ℝ) ^ 2) / 2 := sum_le_sum fun a _ => by
    have := (Nat.cast_le (α := ℝ)).2 (one a)
    push_cast at this
    nlinarith [sq_nonneg ((mult h₀ a : ℝ) - mult h₁ (a + s))]
  rw [sum_add_distrib, ← sum_div, sum_add_distrib, shift] at this
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at this
  rw [split]; push_cast
  linarith [e₀.2, e₁.2]
end Vrf.Vole.Count
