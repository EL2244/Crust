import AffineExtractors.Pattern.Copies
import AffineExtractors.Pattern.Degree
import AffineExtractors.Pattern.Survivors
import AffineExtractors.Pattern.Vanishing
import Shared.Algebra.Fields.Trace

/-!
# A good slice in every subspace

This file puts together Theorem 8.2 from the five steps of the paper.

1. `Rotations`: the leading form of `Tr(α P)` is the sum of all rotations of the pattern around the circle.
2. `Cover`: on a large subspace, a `1/T` part of any set of conjugates is independent, together with one short arc.
3. `GoodSlice`: so there is a slice on which the arc is zero, except for the switches that we choose to leave on.
4. `Survivors`: on that slice, `s` rotations become good coins in disjoint variables.
5. `Vanishing`: all the other rotations vanish there.

By the three facts about `ρ`, the function is at least as balanced as the XOR of the coins. Corollary 8.3 follows by the
XOR lemma.
-/

noncomputable section

namespace AffineExtractors

open Finset Module MvPolynomial

variable {n m T R g s : ℕ}

/-! ## Theorem 8.2 -/

/-- If the survivors are coins on their own variables and the other rotations vanish, then the sum of all rotations is
as fair as the XOR of `s` coins. -/
theorem Layout.xor_of_survivors {𝕃 : Type} [Field 𝕃] [CharP 𝕃 2] (h : Layout n T R g s) {p : ℝ} {α : 𝕃} (ne : α ≠ 0)
    {rotation : ℕ → MvPolynomial (Coordinate g) 𝕃}
    (coins : ∀ u < s, IsCoin {i | i.2.val / spacing T R = u} p (rotation (spacing T R * u)))
    (others : ∀ j < n, (∀ u < s, j ≠ spacing T R * u) → rotation j = 0) :
    1 - 2 * ρ (∑ j ∈ range n, C (α ^ 2 ^ j) * rotation j) ≤ (1 - 2 * p) ^ s := by
  have := h.lt_spacing
  have survivors : (range s).image (spacing T R * ·) ⊆ range n := image_subset_iff.2 fun u hu => mem_range.2 <| by
    have := h.survivor_le (mem_range.1 hu)
    have := h.gap_ge
    omega
  rw [← sum_subset survivors fun j hj other => mul_eq_zero_of_right _ <| others j (mem_range.1 hj) fun u hu eq =>
      other (mem_image.2 ⟨u, mem_range.2 hu, eq.symm⟩),
    sum_image fun _ _ _ _ => Nat.eq_of_mul_eq_mul_left (by omega)]
  have xor := (IsCoin.sum (I := range s) (fun u hu => (coins u (mem_range.1 hu)).C_mul
    (pow_ne_zero (2 ^ (spacing T R * u)) ne)) fun _ _ _ _ _ hi hi' => Eq.trans (Eq.symm hi) hi').le_rank
  rw [card_range] at xor
  linarith

/-- **Theorem 8.2.** -/
theorem balanced_on_subspaces : BalancedOnSubspaces := by
  intro n T R 𝕃 α x₀ U admissible ne dim
  obtain none | some := (copies n T R).eq_zero_or_pos
  · simp only [none, pow_zero]
    exact ⟨fun _ _ => bias_le_one .., fun _ _ _ _ => bias_le_one ..⟩
  have layout := admissible.layout some
  refine ⟨?_, fun d hd => ?_⟩
  · obtain ⟨E, K, good⟩ := layout.exists_goodSlice 𝕃 dim {0, 1, 3}
    refine ((𝕃.leads_traceP E admissible.degree_pos α).uncorrelated x₀).mono le_rfl ?_
    rw [show (0.9 : ℝ) = 1 - 2 * 0.05 by norm_num]
    exact layout.xor_of_survivors ne (fun u hu => good.survivor hu)
      fun j hj other => (good.vanishes (by simp) hj other).pattern layout.spacing_le
  · obtain ⟨E, K, good⟩ := layout.exists_goodSlice 𝕃 dim {0, 1}
    refine ((𝕃.leads_derivative E admissible.degree_pos α d).uncorrelated x₀).mono le_rfl ?_
    rw [show (0.8 : ℝ) = 1 - 2 * 0.1 by norm_num]
    exact layout.xor_of_survivors ne (fun u hu => good.survivor_derivative hu (pow_ne_zero _ (by simpa using hd)))
      fun j hj other => (good.vanishes (by simp) hj other).derivative layout.spacing_le _

theorem degree_of_polynomial : DegreeOfPolynomial := fun _ _ _ 𝕃 i pos => 𝕃.degree_bitsP pos .id i

/-! ## Many output bits -/

/-- A prime length that has room for one copy is larger than `T`. -/
theorem Admissible.of_prime (prime : n.Prime) (hT : 3 ≤ T) (hR : 7 * T * (T + 1) ≤ R) (pos : 0 < copies n T R) :
    Admissible n T R :=
  have large : 3 * T ≤ n :=
    (Nat.le_mul_of_pos_right _ (leaves_pos R)).trans <| (Nat.div_pos_iff.1 pos).2.trans (Nat.div_le_self _ _)
  ⟨hT, hR, fun p hp dvd => by have := (Nat.prime_dvd_prime_iff_eq hp prime).1 dvd; omega⟩

/-- Theorem 8.2 for any independent linear bits `π` of `P`, since each of their nonzero parities is some `Tr(α P)`. -/
theorem BinaryField.bitsP_ignores (𝕃 : BinaryField n) (admissible : Admissible n T R) {U : Submodule 𝔽₂ (BitString n)}
    (dim : 3 * n ≤ T * finrank 𝔽₂ U) (x₀ : BitString n) {π : BitString n →ₗ[𝔽₂] BitString m}
    (onto : Function.Surjective π) :
    (Ignores (affineSource x₀ U) (2 * R + 2) (0.9 ^ copies n T R) fun x => π (𝕃.bitsP T R x)) ∧
      ∀ d ≠ 0, Ignores (affineSource x₀ U) (2 * R + 1) (0.8 ^ copies n T R) fun x =>
        π (𝕃.bitsP T R x) + π (𝕃.bitsP T R (x + d)) := by
  have parity (c : BitString m) (hc : c ≠ 0) : ∃ α ≠ 0, ∀ x, c ⬝ᵥ π (𝕃.bitsP T R x) = 𝕃.traceP T R α x := by
    obtain ⟨α, hα⟩ : ∃ α : 𝕃, ∀ z, c ⬝ᵥ π (𝕃.ofBits.symm z) = Algebra.trace 𝔽₂ 𝕃 (α * z) :=
      FiniteField.exists_forall_eq_trace_mul (dotProductBilin 𝔽₂ 𝔽₂ c ∘ₗ π ∘ₗ 𝕃.ofBits.symm.toLinearMap)
    refine ⟨α, fun zero => hc (_root_.funext fun i => ?_), fun _ => hα _⟩
    obtain ⟨x, hx⟩ := onto (Pi.single i 1)
    simpa [zero, hx] using hα (𝕃.ofBits x)
  refine ⟨fun c hc => ?_, fun d hd c hc => ?_⟩ <;> obtain ⟨α, ne, hα⟩ := parity c hc <;> simp only [dotProduct_add, hα]
  exacts [(balanced_on_subspaces n T R 𝕃 α x₀ U admissible ne dim).1,
    (balanced_on_subspaces n T R 𝕃 α x₀ U admissible ne dim).2 d hd]

/-- Lemma 6.1, the XOR lemma, for the bias `0.9 ^ s`. It uses that `0.9 < 2 ^ (-1/16 - 1/12)`. -/
theorem close_of_small_bias {ι : Type} [Fintype ι] {X : Law (BitString n)} {F : BitString n → ι → 𝔽₂} {t : ℝ}
    (small : ∀ c ≠ 0, (bias X fun x => c ⬝ᵥ F x) ≤ 0.9 ^ s) (room : t + Fintype.card ι / 2 ≤ s / 16 + s / 12 + 1) :
    Close (2 ^ (-t)) (X.map F) (unif _) := by
  classical
  refine (Law.SmallBias.close_unif (μ := X.map F) small (by positivity)).mono ?_
  calc √(2 ^ Fintype.card ι) * 0.9 ^ s / 2 ≤ √(2 ^ Fintype.card ι) * (2 ^ (-7 / 48 : ℝ)) ^ s / 2 := by gcongr; numerical
    _ = 2 ^ (Fintype.card ι * (1 / 2) + -7 / 48 * s - 1 : ℝ) := by
        simp only [Real.rpow_sub two_pos, Real.rpow_add two_pos, Real.rpow_mul zero_le_two, Real.rpow_natCast,
          Real.rpow_one, Real.sqrt_eq_rpow]
    _ ≤ 2 ^ (-t) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)

/-- **Corollary 8.3.** -/
theorem many_output_bits : ManyOutputBits := by
  intro n T R m 𝕃 position x₀ d U admissible dim hd AExt X s
  have degree : MapDegreeLE AExt (2 * R + 3) := 𝕃.degree_bitsP admissible.degree_pos (.funLeft 𝔽₂ 𝔽₂ position)
  have ignores := 𝕃.bitsP_ignores admissible dim x₀
    (LinearMap.funLeft_surjective_of_injective 𝔽₂ 𝔽₂ _ position.injective)
  have value : Ignores X (2 * R + 2) (0.9 ^ s) AExt := ignores.1
  have derivative : Ignores X (2 * R + 1) (0.9 ^ s) fun x => AExt x + AExt (x + d) :=
    (ignores.2 d hd).mono le_rfl (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
  clear_value AExt X s
  refine ⟨fun few => ?_, fun few => ?_⟩
  · have room : (s / 12 + Fintype.card (Fin m) / 2 : ℝ) ≤ s / 16 + s / 12 + 1 := by
      rw [Fintype.card_fin]
      rify at few
      linarith
    exact ⟨close_of_small_bias (fun c hc => (value c hc).bias_le) room,
      close_of_small_bias (fun c hc => (derivative c hc).bias_le) room⟩
  -- A parity of the pair is a parity of the derivative, or else a parity of the value plus terms of lower degree.
  have pair (c c' : BitString m) (ne : ¬(c = 0 ∧ c' = 0)) :
      (bias X fun x => c ⬝ᵥ AExt x + c' ⬝ᵥ AExt (x + d)) ≤ 0.9 ^ s := by
    by_cases same : c + c' = 0
    · obtain rfl : c = c' := _root_.funext fun i => CharTwo.add_eq_zero.1 (congrFun same i)
      simpa only [dotProduct_add] using (derivative c (by simpa using ne)).bias_le
    · exact (((value _ same).add_lower ((degree.dotProduct c').difference d)).congr fun x => by
        rw [add_dotProduct]; ring).bias_le
  have close := close_of_small_bias (X := X) (s := s) (F := fun x => Sum.elim (AExt x) (AExt (x + d))) (t := m + 1)
    (fun c hc => by
      simpa only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] using
        pair (fun i => c (.inl i)) (fun i => c (.inr i)) fun h =>
          hc (_root_.funext (Sum.rec (congrFun h.1) (congrFun h.2))))
    (by
      simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add]
      rify at few
      linarith [m.cast_nonneg (α := ℝ)])
  have split := close.map (Equiv.sumArrowEquivProdArrow _ _ _)
  rwa [unif_map, law_bijective (Equiv.bijective _)] at split

end AffineExtractors
