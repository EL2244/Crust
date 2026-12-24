import OneWayToHiding.Circuits.Programs

/-! # A set that the attacker cannot know -/

noncomputable section
namespace OneWayToHiding
open Shared.Quantum
variable {a b : ℕ} {A : Attacker a b} {μ : Law (Setting A)} {p : ℝ}

open Classical in
/-- The event `x ∈ S` takes at most a share `p` of any weight that depends only on her state and the extractor's oracles. -/
theorem Unpredictable.ex_ite_le (h : Unpredictable μ p) (x : Bits a)
    {f : Ket (A.Qubit → Bool) × Oracle a b × Oracle a b → ℝ} (nonneg : ∀ view, 0 ≤ f view) :
    (μ.ex fun s => if x ∈ s.S then f (s.start, s.O, s.side) else 0) ≤ p * μ.ex fun s => f (s.start, s.O, s.side) := by
  let views := μ.support.image fun s => (s.start, s.O, s.side)
  have byView (E : Setting A → Prop) [DecidablePred E] : (μ.ex fun s => if E s then f (s.start, s.O, s.side) else 0) =
      ∑ view ∈ views, (μ.pr fun s => E s ∧ (s.start, s.O, s.side) = view) * f view := by
    simp only [Law.pr, ← Law.ex_mul_const, ← Law.ex_sum]
    refine μ.ex_congr_support fun s hs => ?_
    have : (s.start, s.O, s.side) ∈ views := Finset.mem_image_of_mem _ hs
    rw [Finset.sum_eq_single_of_mem _ this fun view _ ne => by rw [ite_eq_right fun both => ne both.2.symm, zero_mul]]
    by_cases hE : E s <;> simp [hE]
  have all := byView fun _ => True
  simp only [ite_true, true_and] at all
  rw [byView, all, Finset.mul_sum]
  exact Finset.sum_le_sum fun view _ => by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (h x view) (nonneg view)

/-- Measuring a vector that was prepared without a test gives an element of `S` with relative probability at most `p`. -/
theorem Unpredictable.outcomeProb_le (h : Unpredictable μ p) {ι : Type} [Fintype ι]
    (φ : Ket (A.Qubit → Bool) → Oracle a b → Oracle a b → Ket ι) (read : ι → Bits a) :
    (μ.ex fun s => outcomeProb (φ s.start s.O s.side) (read · ∈ s.S)) ≤ p * μ.ex fun s => normSq (φ s.start s.O s.side) := by
  simp only [outcomeProb, normSq, Law.ex_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => h.ex_ite_le (read i) (f := fun v => ‖φ v.1 v.2.1 v.2.2 i‖ ^ 2) fun _ => sq_nonneg _

end OneWayToHiding
