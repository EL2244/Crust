import Proof.Sharp.Preimages
import Proof.Game.Joint

/-! # The retry loop of the fourth-root map, from the success rate at every point -/
namespace HashToGroup.Proof
open NistP Finset
open scoped Classical

section Generic
variable {α β Ω : Type} [Fintype α] [Fintype β] [Fintype Ω] [Nonempty α] [Nonempty β] [Nonempty Ω]

/-- A sampler that is exact on a subset S of the inputs and succeeds at rate at least ρ, for every target. -/
theorem sim_dist_of_rate (f : α → β) (S : Set α) (sample : β → Ω → Option α) (k : ℕ)
    (exact : ∀ y, ExactOn f S y (sample y))
    {ρ : ℝ} (rate : ∀ y, ρ * Fintype.card Ω ≤ #{ω | (sample y ω).isSome}) :
    (1 / 2) * (∑ a, |∑ y, retryProb (sample y) k (some a) / Fintype.card β - 1 / Fintype.card α|
      + ∑ y, retryProb (sample y) k none / Fintype.card β)
      ≤ tv f + (#{a | a ∉ S} : ℝ) / Fintype.card α + (1 - ρ) ^ k := by
  have hN : (0 : ℝ) < Fintype.card β := by exact_mod_cast Fintype.card_pos
  have hA : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hO : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  set N : ℝ := (Fintype.card β : ℝ) with hNd
  set A : ℝ := (Fintype.card α : ℝ) with hAd
  let f' : α → Option β := fun a => if a ∈ S then some (f a) else none
  have hf' (a : α) (y : β) : f' a = some y ↔ a ∈ S ∧ f a = y := by
    by_cases h : a ∈ S <;> simp [f', h]
  have ex' (y : β) : ExactOn f' Set.univ (some y) (sample y) :=
    ⟨fun ω a e => ⟨trivial, (hf' a y).2 ((exact y).1 ω a e)⟩,
      fun a _ e => (exact y).2 a ((hf' a y).1 e).1 ((hf' a y).1 e).2⟩
  set φ : β → ℝ := fun y => retryProb (sample y) k none with hφ
  set m : β → ℝ := fun y => (fibre f' (some y) : ℝ) with hm
  set δ : ℝ := (#{a | a ∉ S} : ℝ) / A with hδ
  have m0 (y) : 0 ≤ m y := Nat.cast_nonneg _
  have φ0 (y) : 0 ≤ φ y := retryProb_nonneg _ _ _
  have mΩ (y) : m y ≤ Fintype.card Ω := by
    have : fibre f' (some y) ≤ Fintype.card Ω := by
      rw [← (ex' y).card_isSome]; exact card_le_univ _
    simp only [hm]; exact_mod_cast this
  have φe (y) : φ y = (1 - m y / Fintype.card Ω) ^ k := (ex' y).retry_fail k
  have b0 (y) : 0 ≤ 1 - m y / Fintype.card Ω := sub_nonneg.2 ((div_le_one hO).2 (mΩ y))
  have mle (y) : m y ≤ fibre f y := by
    have : fibre f' (some y) ≤ fibre f y :=
      card_le_card fun a ha => by
        simp only [mem_filter, mem_univ, true_and] at ha ⊢
        exact ((hf' a y).1 ha).2
    simp only [hm]; exact_mod_cast this
  have none_card : (fibre f' none : ℝ) = #{a | a ∉ S} := by
    unfold fibre; congr 2; ext a; by_cases h : a ∈ S <;> simp [f', h]
  have summ : ∑ y, m y = A - #{a | a ∉ S} := by
    have := sum_fibre f'
    rw [Fintype.sum_option] at this
    have h2 : (fibre f' none : ℝ) + ∑ y, m y = A := by
      simp only [hm, hAd]; exact_mod_cast this
    linarith
  have sumf : ∑ y, (fibre f y : ℝ) = A := by simp only [hAd]; exact_mod_cast sum_fibre f
  have one : ∑ _y : β, 1 / N = 1 := by
    rw [sum_const, card_univ, nsmul_eq_mul, mul_one_div, div_self hN.ne']
  have sabs : ∑ y, |1 / N - m y / A| ≤ 2 * tv f + δ := by
    have h1 (y) : |1 / N - m y / A| ≤ |(fibre f y : ℝ) / A - 1 / N| + ((fibre f y : ℝ) / A - m y / A) := by
      have h : 0 ≤ (fibre f y : ℝ) / A - m y / A := by
        rw [← sub_div]; exact div_nonneg (sub_nonneg.2 (mle y)) hA.le
      have := le_abs_self ((fibre f y : ℝ) / A - 1 / N)
      have := neg_abs_le ((fibre f y : ℝ) / A - 1 / N)
      rw [abs_le]; constructor <;> linarith
    refine (sum_le_sum fun y _ => h1 y).trans (le_of_eq ?_)
    rw [sum_add_distrib, sum_sub_distrib, ← sum_div, ← sum_div, sumf, summ, tv, hδ]
    field_simp; ring
  have Φ : ∑ y, φ y / N ≤ (1 - ρ) ^ k := by
    refine (sum_le_sum (g := fun _ => (1 - ρ) ^ k * (1 / N)) fun y _ => ?_).trans (by rw [← mul_sum, one, mul_one])
    rw [mul_one_div, φe]
    refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (b0 y) (sub_le_sub_left ?_ _) k) hN.le
    rw [le_div_iff₀ hO]
    simpa only [hm, (ex' y).card_isSome] using rate y
  have zero (y : β) (a : α) (h : f' a ≠ some y) : retryProb (sample y) k (some a) = 0 :=
    retryProb_eq_zero (f := f') (fun ω a e => ((ex' y).1 ω a e).2) h k
  have main : ∑ a, |∑ y, retryProb (sample y) k (some a) / N - 1 / A|
      ≤ δ + ∑ y, (φ y / N + |1 / N - m y / A|) := by
    rw [← sum_fiberwise (s := univ) (g := f'), Fintype.sum_option]
    refine add_le_add (le_of_eq ?_) (sum_le_sum fun y _ => ?_)
    · rw [hδ, ← none_card, sum_congr rfl (g := fun _ => 1 / A), sum_const, nsmul_eq_mul, mul_one_div]
      · unfold fibre; congr
      · intro a ha
        rw [sum_eq_zero fun y _ => by rw [zero y a (by rw [(mem_filter.1 ha).2]; simp), zero_div],
          zero_sub, abs_neg, abs_of_pos (by positivity)]
    · have hc : (#{a ∈ (univ : Finset α) | f' a = some y} : ℝ) = m y := by
        simp only [hm]; unfold fibre; congr
      rw [sum_congr rfl (g := fun _ => |(1 - φ y) / m y / N - 1 / A|), sum_const, nsmul_eq_mul]
      · have hc' : ∀ (s : Finset α), (∀ a, a ∈ s ↔ f' a = some y) → (#s : ℝ) = m y := by
          intro s hs
          rw [← hc]; congr 2; ext a; simp [hs]
        rw [hc' _ (by simp)]
        rcases (m0 y).eq_or_lt with h | h
        · rw [← h, zero_mul]; have := φ0 y; positivity
        · rw [← abs_of_pos h, ← abs_mul, abs_of_pos h]
          have e : m y * ((1 - φ y) / m y / N - 1 / A) = (1 / N - m y / A) - φ y / N := by
            field_simp; ring
          have : 0 ≤ φ y / N := div_nonneg (φ0 y) hN.le
          have := le_abs_self (1 / N - m y / A)
          have := neg_abs_le (1 / N - m y / A)
          rw [e, abs_le]; constructor <;> linarith
      · intro a ha
        have ha' : f' a = some y := (mem_filter.1 ha).2
        rw [sum_eq_single y (fun y' _ hy => by
          rw [zero y' a (by rw [ha']; simpa using Ne.symm hy), zero_div]) (by simp),
          (ex' y).retry_uniform ha']
  rw [sum_add_distrib] at main
  change (1 / 2) * (_ + ∑ y, φ y / N) ≤ _
  linarith

end Generic

variable {C : Curve}

namespace ConstsFourth
variable (k : ConstsFourth C)

/-- The output of m tries for a uniform point, against the uniform law on pairs, failure counted. -/
theorem fieldFourth_le_of_rate {ρ : ℝ} (rate : ∀ P, ρ * (2 * C.p) ≤ #{c | (k.sampleFourth P c).isSome}) (m : ℕ) :
    (1 / 2) * (∑ a, |∑ P, retryProb (k.sampleFourth P) m (some a) / Fintype.card C.Point
        - 1 / Fintype.card (C.F × C.F)|
      + ∑ P, retryProb (k.sampleFourth P) m none / Fintype.card C.Point)
      ≤ tv k.mapFourth + 1 / C.p + (1 - ρ) ^ m := by
  have hp : (0 : ℝ) < C.p := by exact_mod_cast C.p_prime.pos
  have h := sim_dist_of_rate k.mapFourth {uv | uv.2 ≠ 0} k.sampleFourth m k.sampleFourth_exact (ρ := ρ) fun P => by
    rw [Fintype.card_prod, card_F, Fintype.card_bool]
    push_cast
    rw [mul_comm (C.p : ℝ)]; exact rate P
  have hc : ∀ s : Finset (C.F × C.F), (∀ a, a ∈ s ↔ a.2 = 0) → #s = C.p := by
    intro s hs
    have : s = (univ : Finset C.F) ×ˢ {0} := by
      ext a; rw [hs, mem_product, mem_singleton]; simp
    rw [this, card_product, card_univ, card_F]; simp
  rw [hc _ (by simp)] at h
  refine h.trans (le_of_eq ?_)
  rw [Fintype.card_prod, card_F]; push_cast; field_simp

variable [C.Layout]

theorem simulatorR_le_of_rate {ρ : ℝ} (rate : ∀ P, ρ * (2 * C.p) ≤ #{c | (k.sampleFourth P c).isSome}) (m : ℕ) :
    (1 / 2) * (∑ b, |retryLaw k.sampleFourth m b - 1 / Fintype.card (Bytes C × Bytes C)|
        + ∑ P, retryProb (k.sampleFourth P) m none / Fintype.card C.Point)
      ≤ (tv k.mapFourth + 2 * (((2 : ℝ) ^ C.bits - C.p) / 2 ^ C.bits)) + (1 / C.p + (1 - ρ) ^ m) := by
  linarith [retryLaw_dist_le k.sampleFourth m, k.fieldFourth_le_of_rate rate m]

theorem jointDistFourth_le_of_rate {ρ : ℝ} (rate : ∀ P, ρ * (2 * C.p) ≤ #{c | (k.sampleFourth P c).isSome}) (m : ℕ) :
    Game.jointDist (deriveFourth k) (toBytes k.sampleFourth m)
      ≤ (tv k.mapFourth + 2 * (((2 : ℝ) ^ C.bits - C.p) / 2 ^ C.bits)) + (1 / C.p + (1 - ρ) ^ m) := by
  have h1 := jointDist_toBytes_le k.mapFourth k.sampleFourth (fun P ω a e => ((k.sampleFourth_exact P).1 ω a e).2) m
  have h2 := k.fieldFourth_le_of_rate rate m
  have e : deriveFourth k = fun b : Input C => fromBytes k.mapFourth (halves b) := rfl
  rw [e]
  linarith

end ConstsFourth
end HashToGroup.Proof
