import AaronsonAmbainis.Concentration.OneLevel

/-!
# Integrating over the level

The paper integrates Lemma 6.2 three times: for the variance, for the tails and for the exponent 5. Here it is done once,
against any increasing function `φ`. Since `F` has finitely many values, the integral is a sum over the gaps between them.
-/

noncomputable section
namespace AaronsonAmbainis
open Finset

variable {Ω : ProductSpace} {F : Ω → ℝ} {U W : Ω → Ω.Coord → ℝ} {L m θ τ ξ : ℝ}

/-- The points of `V` cut the line above `m` into gaps. The increase of any function `χ` from `m` to a point of `V` is the
sum of its increases over the gaps below that point. -/
theorem exists_gaps (V : Finset ℝ) (m : ℝ) :
    ∃ gaps : Finset (ℝ × ℝ), (∀ g ∈ gaps, m ≤ g.1 ∧ g.1 < g.2 ∧ g.2 ∈ V) ∧
      ∀ v ∈ insert m V, ∀ χ : ℝ → ℝ, χ (max v m) - χ m = ∑ g ∈ gaps, (χ g.2 - χ g.1) * if g.2 ≤ v then 1 else 0 := by
  induction V using Finset.induction_on_max with
  | empty => exact ⟨∅, by simp⟩
  | insert b V largest ih =>
    obtain ⟨gaps, ends, total⟩ := ih
    have ends' (g) (hg : g ∈ gaps) : m ≤ g.1 ∧ g.1 < g.2 ∧ g.2 ∈ insert b V := by simp [ends g hg]
    rw [insert_comm]
    obtain hb | hb := le_or_gt b m
    · refine ⟨gaps, ends', (forall_mem_insert _ _ _).2 ⟨fun χ => ?_, total⟩⟩
      rw [max_eq_right hb, sub_self, sum_eq_zero fun g hg => ?_]
      rw [ite_eq_right (by linarith [(ends g hg).1, (ends g hg).2.1]), mul_zero]
    · obtain ⟨a, ha, le_a⟩ := exists_max_image (insert m V) id (insert_nonempty m V)
      have lt_b : ∀ v ∈ insert m V, v < b := (forall_mem_insert _ _ _).2 ⟨hb, largest⟩
      have hma : m ≤ a := le_a m (mem_insert_self m V)
      have new : (a, b) ∉ gaps := fun h => lt_irrefl b (largest b (ends _ h).2.2)
      refine ⟨insert (a, b) gaps, (forall_mem_insert _ _ _).2 ⟨⟨hma, lt_b a ha, mem_insert_self b V⟩, ends'⟩,
        (forall_mem_insert _ _ _).2 ⟨fun χ => ?_, fun v hv χ => ?_⟩⟩
      · have old : ∑ g ∈ gaps, (χ g.2 - χ g.1) * (if g.2 ≤ b then 1 else 0) = χ (max a m) - χ m := by
          refine (sum_congr rfl fun g hg => ?_).trans (total a ha χ).symm
          have below : g.2 ≤ a := le_a _ (mem_insert_of_mem (ends g hg).2.2)
          rw [ite_eq_left below, ite_eq_left (below.trans (lt_b a ha).le)]
        rw [sum_insert new, old, ite_eq_left le_rfl, max_eq_left hb.le, max_eq_left hma]
        ring
      · rw [sum_insert new, ite_eq_right (lt_b v hv).not_ge, mul_zero, zero_add, total v hv]

/-- Lemma 6.2, multiplied by `dφ(θ)` and integrated over `θ ≥ m`. The hypothesis on `ψ` says that `dψ ≤ (θ - m) dφ`. -/
theorem FallsAndRises.all_levels (h : FallsAndRises F U W L m) (hτ : 0 < τ) {φ ψ : ℝ → ℝ} (increasing : Monotone φ)
    (slope : ∀ a b, a < b → ψ b - ψ a ≤ (b - m) * (φ b - φ a)) :
    Ω.law.ex (fun x => ψ (max (F x - τ) m) - ψ m) ≤
      8 * L / τ * ∑ i, expectedWeight W i * meanChange (fun x => φ (max (F x) m)) i := by
  have hL := h.pos
  obtain ⟨gaps, ends, total⟩ := exists_gaps (univ.image F ∪ univ.image fun x => F x - τ) m
  -- The gaps that a fall of `F` crosses add up to the fall of `φ(F)`.
  have crossed (x x' : Ω) : ∑ g ∈ gaps, (φ g.2 - φ g.1) * (if g.2 ≤ F x ∧ F x' < g.2 then 1 else 0) ≤
      max (φ (max (F x) m) - φ (max (F x') m)) 0 := by
    obtain rises | falls := le_total (F x) (F x')
    · exact le_max_of_le_right (sum_eq_zero fun g _ => by rw [ite_eq_right fun c => by linarith [c.1, c.2], mul_zero]).le
    · rw [← sub_sub_sub_cancel_right _ (φ (max (F x') m)) (φ m), total (F x) (by simp), total (F x') (by simp),
        ← sum_sub_distrib]
      refine le_max_of_le_left (sum_congr rfl fun g _ => ?_).le
      obtain below | above := le_or_gt g.2 (F x')
      · simp [below, below.trans falls]
      · simp [above, above.not_ge]
  calc Ω.law.ex (fun x => ψ (max (F x - τ) m) - ψ m)
      = ∑ g ∈ gaps, (ψ g.2 - ψ g.1) * Ω.law.pr fun x => g.2 + τ ≤ F x := by
        rw [Law.ex_congr _ fun x => total (F x - τ) (by simp) ψ]
        simp only [Law.ex_sum, Law.ex_const_mul, Law.pr_eq, le_sub_iff_add_le]
    _ ≤ ∑ g ∈ gaps, (φ g.2 - φ g.1) * (16 * L / τ * ∑ i, expectedWeight W i * boundary F g.2 i) := by
        refine sum_le_sum fun g hg => ?_
        obtain ⟨above, gap, -⟩ := ends g hg
        linarith [mul_le_mul_of_nonneg_right (slope _ _ gap) (Law.pr_nonneg Ω.law fun x => g.2 + τ ≤ F x),
          mul_le_mul_of_nonneg_left (h.one_level (above.trans gap.le) hτ) (sub_nonneg.2 (increasing gap.le))]
    _ = 8 * L / τ * ∑ i, expectedWeight W i * (2 * ∑ g ∈ gaps, (φ g.2 - φ g.1) * boundary F g.2 i) := by
        simp only [mul_sum]
        exact sum_comm.trans (sum_congr rfl fun i _ => sum_congr rfl fun g _ => by ring)
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (by positivity)
        refine mul_le_mul_of_nonneg_left ?_ (Law.ex_nonneg _ _ (h.nonneg · i))
        simp only [meanChange_eq_two_mul_fall, boundary, ← exRedraw_const_mul i (_ - _), ← exRedraw_sum]
        exact mul_le_mul_of_nonneg_left (exRedraw_mono i fun x v => crossed x _) zero_le_two

/-- The same over the levels above `θ` only, when all expected weights are at most `ξ`. -/
theorem FallsAndRises.levels_above (h : FallsAndRises F U W L m) (hθ : m ≤ θ) (hτ : 0 < τ)
    (light : ∀ i, expectedWeight W i ≤ ξ) {φ : ℝ → ℝ} (increasing : ∀ a b, θ ≤ a → a ≤ b → φ a ≤ φ b) :
    (θ - m) * Ω.law.ex (fun x => φ (max (F x - τ) θ) - φ θ) ≤
      8 * L / τ * ξ * ∑ i, meanChange (fun x => φ (max (F x) θ)) i := by
  have hL := h.pos
  have mono : Monotone fun v => φ (max v θ) := fun a b hab => increasing _ _ (le_max_right a θ) (max_le_max hab le_rfl)
  have integral := h.all_levels hτ mono (ψ := fun v => (θ - m) * φ (max v θ)) fun a b hab => by
    obtain hb | hb := le_total b θ
    · simp [hb, hab.le.trans hb]
    · nlinarith [mono hab.le]
  simp only [max_assoc, max_eq_right hθ, ← mul_sub, Law.ex_const_mul] at integral
  rw [mul_assoc, mul_sum _ _ ξ]
  exact integral.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (light i) (meanChange_nonneg _ i)) (by positivity))

end AaronsonAmbainis
