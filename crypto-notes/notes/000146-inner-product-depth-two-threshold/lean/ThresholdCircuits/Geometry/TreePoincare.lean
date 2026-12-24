import ThresholdCircuits.Geometry.EightPoint
import ThresholdCircuits.Geometry.Statements

/-!
# A Poincaré inequality for the line holds for trees

Cut the tree at the level at which no branch holds more than half of the points. The Poincaré inequality, applied to the
height within each branch, shows that the points are close to that level. More than half of them are then close to one
point, and one more application shows that all of them are.
-/

noncomputable section

namespace ThresholdCircuits.Geometry

open Finset

variable {Γ Gen : Type} {ρ : Γ → Γ → ℝ}

/-- The four-point condition, which characterizes tree metrics. -/
def FourPoint (ρ : Γ → Γ → ℝ) : Prop := ∀ a b c d, ρ a c + ρ b d ≤ ρ a b + ρ c d ∨ ρ a c + ρ b d ≤ ρ a d + ρ b c

variable [Fintype Γ] [Fintype Gen] {step : Gen → Γ → Γ} {C₀ : ℕ}

/-- Each point has a branch and a height in it. -/
theorem FourPoint.exists_branches [DecidableEq Γ] (four : FourPoint ρ) (metric : IsPseudometric ρ) (o : Γ) :
    ∃ (branch : Γ → Finset Γ) (h : Γ → ℝ), (∀ a, 0 ≤ h a) ∧ (∀ a b, |h a - h b| ≤ ρ a b) ∧
      (∀ a b, branch a ≠ branch b → h a + h b ≤ ρ a b) ∧
      (∀ a, 0 < h a → 2 * #{b | branch a = branch b} ≤ Fintype.card Γ) ∧
      ∃ Z : Finset Γ, Fintype.card Γ < 2 * #Z ∧ ∀ a ∈ Z, ∀ b ∈ Z, ρ a b ≤ h a + h b := by
  -- `K a b` is the distance from `o` at which the paths to `a` and to `b` part.
  obtain ⟨K, hK⟩ : ∃ K : Γ → Γ → ℝ, ∀ a b, K a b = (ρ o a + ρ o b - ρ a b) / 2 := ⟨_, fun _ _ => rfl⟩
  have symm (a b : Γ) : K a b = K b a := by linarith [hK a b, hK b a, metric.symm a b]
  have ultra (a b c : Γ) : K b a ≤ K a c ∨ K b c ≤ K a c :=
    (four a b c o).imp (fun _ => by linarith [hK a b, hK a c, symm a b, metric.symm b o, metric.symm c o])
      fun _ => by linarith [hK b c, hK a c, metric.symm b o, metric.symm a o]
  have least (a : Γ) (s : Finset Γ) (large : Fintype.card Γ < 2 * #s) :
      ∃ b ∈ s, (a, b) ∈ univ.filter fun p : Γ × Γ => Fintype.card Γ < 2 * #{c | K p.1 p.2 ≤ K p.1 c} := by
    obtain ⟨b, hb, least⟩ := exists_min_image s (K a) (card_pos.1 (by omega))
    exact ⟨b, hb, mem_filter.2 ⟨mem_univ _, large.trans_le
      (Nat.mul_le_mul_left 2 (card_le_card fun c hc => mem_filter.2 ⟨mem_univ c, least c hc⟩))⟩⟩
  obtain ⟨b, -, hb⟩ := least o univ (by have := Fintype.card_pos_iff.2 ⟨o⟩; rw [card_univ]; omega)
  obtain ⟨⟨z, z'⟩, large, greatest⟩ := exists_max_image _ (fun p : Γ × Γ => K p.1 p.2) ⟨_, hb⟩
  replace large := (mem_filter.1 large).2
  dsimp only at large greatest
  generalize K z z' = θ at large greatest
  refine ⟨fun a => {c | θ < K a c}, fun a => max (ρ o a - θ) 0, fun a => le_max_right .., fun a b => ?_,
    fun a b ne => ?_, fun a pos => ?_, _, large, fun a ha b hb => ?_⟩
  · refine (abs_max_sub_max_le_abs ..).trans ?_
    rw [sub_sub_sub_cancel_right, abs_sub_comm]
    exact metric.abs_sub_le o a b
  · have apart : K a b ≤ θ := le_of_not_gt fun gt => ne <| filter_congr fun c _ =>
      ⟨fun lt => (ultra b a c).elim gt.trans_le lt.trans_le, fun lt =>
        (ultra a b c).elim (symm a b ▸ gt).trans_le lt.trans_le⟩
    dsimp only
    rcases max_choice (ρ o a - θ) 0 with ea | ea <;> rcases max_choice (ρ o b - θ) 0 with eb | eb <;>
      linarith [hK a b, metric.triangle o a b, metric.triangle o b a, metric.symm a b]
  · refine le_of_not_gt fun gt => ?_
    obtain ⟨b, same, hb⟩ := least a _ gt
    have mem := Finset.ext_iff.1 (mem_filter.1 same).2 a
    simp only [mem_filter, mem_univ, true_and] at mem
    have above := (lt_max_iff.1 pos).resolve_right (lt_irrefl 0)
    exact not_le.2 (symm b a ▸ mem.1 (by linarith [hK a a, metric.self a])) (greatest _ hb)
  · rcases ultra a z b with le | le <;>
      linarith [(mem_filter.1 ha).2, (mem_filter.1 hb).2, hK a b, le_max_left (ρ o a - θ) 0, le_max_left (ρ o b - θ) 0]

/-- The inequality for the line holds for vectors, coordinate by coordinate. -/
theorem _root_.ThresholdCircuits.Poincare.vectors {ι : Type} [Fintype ι] (poincare : Poincare step C₀) (f : ι → Γ → ℝ)
    (lipschitz : ∀ a b, ∑ i, (f i a - f i b) ^ 2 ≤ ρ a b ^ 2) :
    ∑ a, ∑ b, ∑ i, (f i a - f i b) ^ 2 ≤ C₀ * Fintype.card Γ * ∑ g, ∑ a, ρ a (step g a) ^ 2 := by
  have rotate {α : Type} [Fintype α] (F : α → Γ → ι → ℝ) : ∑ a, ∑ b, ∑ i, F a b i = ∑ i, ∑ a, ∑ b, F a b i :=
    (sum_congr rfl fun _ _ => sum_comm).trans sum_comm
  refine (rotate _).trans_le ((sum_le_sum fun i _ => poincare (f i)).trans ?_)
  rw [← mul_sum, ← rotate]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => sum_le_sum fun _ _ => lipschitz _ _) (by positivity)

/-- **The Poincaré inequality for maps into a tree.** -/
theorem FourPoint.poincare (four : FourPoint ρ) (metric : IsPseudometric ρ) (poincare : Poincare step C₀) :
    ∑ a, ∑ b, ρ a b ^ 2 ≤ 144 * (C₀ * Fintype.card Γ * ∑ g, ∑ a, ρ a (step g a) ^ 2) := by
  classical
  rcases isEmpty_or_nonempty Γ with _ | ⟨⟨o⟩⟩
  · simp
  obtain ⟨branch, h, h0, lipschitz, apart, small, Z, large, close⟩ := four.exists_branches metric o
  let f (B : Finset Γ) (a : Γ) : ℝ := if branch a = B then h a else 0
  have distance (a b : Γ) :
      ∑ B, (f B a - f B b) ^ 2 = if branch a = branch b then (h a - h b) ^ 2 else h a ^ 2 + h b ^ 2 := by
    split_ifs with same
    · rw [Fintype.sum_eq_single (branch b) fun B ne => by simp [f, same, ne.symm]]
      simp [f, same]
    · rw [Fintype.sum_eq_add _ _ same fun B ne => by simp [f, ne.1.symm, ne.2.symm]]
      simp [f, same, Ne.symm same]
  have heights := poincare.vectors (ρ := ρ) f fun a b => by
    rw [distance]
    split_ifs with same
    · exact sq_le_sq' (abs_le.1 (lipschitz a b)).1 (abs_le.1 (lipschitz a b)).2
    · linarith [pow_le_pow_left₀ (add_nonneg (h0 a) (h0 b)) (apart a b same) 2, mul_nonneg (h0 a) (h0 b)]
  have low : ∑ a, Fintype.card Γ * h a ^ 2 ≤ ∑ a, 2 * ∑ b, ∑ B, (f B a - f B b) ^ 2 := sum_le_sum fun a _ => by
    rcases (h0 a).eq_or_lt with zero | pos
    · rw [← zero, zero_pow two_ne_zero, mul_zero]
      positivity
    have each : ∑ _b : Γ, h a ^ 2 ≤ ∑ b, (∑ B, (f B a - f B b) ^ 2 + if branch a = branch b then h a ^ 2 else 0) :=
      sum_le_sum fun b _ => by rw [distance]; split_ifs <;> linarith [sq_nonneg (h b), sq_nonneg (h a - h b)]
    rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul] at each
    have : (2 * #{b | branch a = branch b} : ℝ) ≤ Fintype.card Γ := by exact_mod_cast small a pos
    linarith [mul_le_mul_of_nonneg_right this (sq_nonneg (h a))]
  rw [← mul_sum, ← mul_sum] at low
  obtain ⟨z, hz, lowest⟩ := exists_min_image Z h (card_pos.1 (by omega))
  have radii := poincare.vectors (ρ := ρ) (fun _ : Unit => ρ z) fun a b => by
    have := abs_le.1 (metric.symm b a ▸ metric.abs_sub_le z b a)
    simpa using sq_le_sq' this.1 this.2
  have near : ∑ _b ∈ Z, ∑ a, ρ z a ^ 2 ≤ ∑ b, ∑ a, (2 * (ρ z b - ρ z a) ^ 2 + 8 * h b ^ 2) := by
    refine (sum_le_sum fun b hb => sum_le_sum fun a _ => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ Z) fun _ _ _ => by positivity)
    have : ρ z b ≤ 2 * h b := by linarith [close z hz b hb, lowest b hb]
    linarith [pow_le_pow_left₀ (metric.nonneg z b) this 2, sq_nonneg (ρ z a - 2 * ρ z b)]
  have pairs : ∑ a, ∑ b, ρ a b ^ 2 ≤ ∑ a, ∑ b, (2 * ρ z a ^ 2 + 2 * ρ z b ^ 2) :=
    sum_le_sum fun a _ => sum_le_sum fun b _ => by
      linarith [pow_le_pow_left₀ (metric.nonneg a b) (metric.le_add a b z) 2, sq_nonneg (ρ z a - ρ z b)]
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, Fintype.card_unit, Nat.cast_one, one_mul]
    at radii near pairs
  have : (Fintype.card Γ : ℝ) ≤ 2 * #Z := by exact_mod_cast large.le
  linarith [mul_le_mul_of_nonneg_right this (sum_nonneg (s := univ) fun a _ => sq_nonneg (ρ z a))]

end ThresholdCircuits.Geometry
