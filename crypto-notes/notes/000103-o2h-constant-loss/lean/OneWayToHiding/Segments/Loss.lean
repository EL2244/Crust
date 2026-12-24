import OneWayToHiding.Segments.Amplification
import OneWayToHiding.Measured.Bounds

/-! # The loss of amplifying one segment (Theorem 13.2)

We carry the potential of Lemma 12.3 through her circuit once more. At the two ends of a segment we move from the states of
the measured run to their light parts and back. So the rest is paid for once for each segment, and only the light parts are
paid for at every layer. -/

noncomputable section
namespace OneWayToHiding
open Matrix Shared.Quantum
variable {a b : ℕ} {Q : Type} {A : Attacker a b}

/-- A cut divides at most one layer. -/
theorem Circuit.HasQueryDepth.cut {C C₁ C₂ : Circuit a b Q} {d : ℕ} (h : C.HasQueryDepth d) (e : C = C₁ ++ C₂) :
    ∃ d₁ d₂, C₁.HasQueryDepth d₁ ∧ C₂.HasQueryDepth d₂ ∧ d₁ + d₂ ≤ d + 1 := by
  induction h generalizing C₁ C₂ with
  | gates h =>
    rw [e, queries_append] at h
    exact ⟨0, 0, .gates (by omega), .gates (by omega), by omega⟩
  | layer h =>
    obtain ⟨L₁, L₂, rfl, rfl, rfl⟩ := List.map_eq_append_iff.1 e
    exact ⟨1, 1, .layer (List.pairwise_append.1 h).1, .layer (List.pairwise_append.1 h).2.1, le_rfl⟩
  | append h h' ih ih' =>
    obtain ⟨M, rfl, second⟩ | ⟨M, first, rfl⟩ := List.append_eq_append_iff.1 e
    · obtain ⟨d₁, d₂, h₁, h₂, le⟩ := ih' second
      exact ⟨_, _, h.append h₁, h₂, by omega⟩
    · obtain ⟨d₁, d₂, h₁, h₂, le⟩ := ih first
      exact ⟨_, _, h₁, h₂.append h', by omega⟩

namespace Segments
variable (s : ℕ) (e : Environment A)

/-- What the measured run does to a state that gets through `C`. -/
abbrev through (C : Circuit a b A.Qubit) : Op (A.Qubit → Bool) := C.watched e.O e.side e.S

theorem through_contraction (C : Circuit a b A.Qubit) (ψ) : normSq (through e C *ᵥ ψ) ≤ normSq ψ :=
  sub_nonneg.1 (C.caught_nonneg e.O e.side e.S ψ)

/-- The probabilities of success, summed over the segments and the two directions, when φ enters the first segment forwards
and χ enters the last backwards. -/
def total (segments : List (Circuit a b A.Qubit)) (φ χ : Ket (A.Qubit → Bool)) : ℝ :=
  ∑ i ∈ Finset.range segments.length,
    (amplified s (through e (segments.getD i [])) (through e (segments.take i).flatten *ᵥ φ) +
      amplified s (through e (segments.getD i []).inv) (through e (Circuit.inv (segments.drop (i + 1)).flatten) *ᵥ χ))

variable (segments : List (Circuit a b A.Qubit)) (φ χ : Ket (A.Qubit → Bool))

theorem total_cons (C : Circuit a b A.Qubit) : total s e (C :: segments) φ χ =
    amplified s (through e C) φ + amplified s (through e C.inv) (through e (Circuit.inv segments.flatten) *ᵥ χ) +
      total s e segments (through e C *ᵥ φ) χ := by
  rw [total, List.length_cons, Finset.sum_range_succ', add_comm]
  simp only [total, through, List.getD_cons_zero, List.getD_cons_succ, List.take_zero, List.take_succ_cons, List.drop_succ_cons,
    List.drop_zero, List.flatten_nil, List.flatten_cons, Circuit.watched, Circuit.watched_append, one_mulVec, ← mulVec_mulVec]

theorem amplified_nonneg (C : Circuit a b A.Qubit) : 0 ≤ amplified s (through e C) φ := by
  obtain ⟨L, h⟩ := exists_light_part (through_contraction e C) s φ
  linarith [normSq_nonneg (φ - L),
    mul_nonneg (show 0 ≤ gain s by unfold gain; positivity) (sub_nonneg.2 (through_contraction e C L))]

theorem total_nonneg : 0 ≤ total s e segments φ χ :=
  Finset.sum_nonneg fun _ _ => add_nonneg (amplified_nonneg ..) (amplified_nonneg ..)

/-- **Theorem 13.2, second inequality.** -/
theorem total_le : 2 * total s e segments φ χ ≤
    gain s * (Circuit.caught e.O e.side e.S segments.flatten φ + (Circuit.inv segments.flatten).caught e.O e.side e.S χ) := by
  induction segments generalizing φ with
  | nil => simp [total]
  | cons C segments ih =>
    have one (C : Circuit a b A.Qubit) (ψ) : 2 * amplified s (through e C) ψ ≤ gain s * C.caught e.O e.side e.S ψ :=
      amplified_le (through_contraction e C) s ψ
    rw [total_cons, List.flatten_cons, Circuit.inv_append, Circuit.caught_append, Circuit.caught_append]
    linarith [ih (through e C *ᵥ φ), one C φ, one C.inv (through e (Circuit.inv segments.flatten) *ᵥ χ)]

variable {s} (pos : 0 < s) (σ : Setting A) (x₀ x₁ : Ket (A.Qubit → Bool)) {d : ℕ}
include pos

/-- **Step 4,** for one segment. -/
theorem sqrt_potential_segment {C : Circuit a b A.Qubit} (depth : C.HasQueryDepth d) :
    √(σ.potentialAfter C x₀ x₁ (through σ.toEnvironment C *ᵥ φ) χ) ≤ √(potential x₀ x₁ φ (through σ.toEnvironment C.inv *ᵥ χ)) +
      √((4 + (d + 1) / gain s) *
        (2 * (amplified s (through σ.toEnvironment C) φ + amplified s (through σ.toEnvironment C.inv) χ))) := by
  have κ := gain_pos pos
  obtain ⟨L, hL⟩ := exists_light_part (through_contraction σ.toEnvironment C) s φ
  obtain ⟨L', hL'⟩ := exists_light_part (through_contraction σ.toEnvironment C.inv) s χ
  have enter : √(potential x₀ x₁ L (through σ.toEnvironment C.inv *ᵥ L')) ≤
      √(potential x₀ x₁ φ (through σ.toEnvironment C.inv *ᵥ χ)) + √(normSq (φ - L) + normSq (χ - L')) :=
    (sqrt_potential_move ..).trans (add_le_add le_rfl (Real.sqrt_le_sqrt (by
      rw [← mulVec_sub]; exact add_le_add le_rfl (through_contraction ..))))
  have cross := σ.sqrt_potential_watched x₀ x₁ L L' depth
  have leave : √(σ.potentialAfter C x₀ x₁ (through σ.toEnvironment C *ᵥ φ) χ) ≤
      √(σ.potentialAfter C x₀ x₁ (through σ.toEnvironment C *ᵥ L) L') + √(normSq (φ - L) + normSq (χ - L')) :=
    (sqrt_potential_move ..).trans (add_le_add le_rfl (Real.sqrt_le_sqrt (by
      rw [← mulVec_sub, normSq_sub_rev φ, normSq_sub_rev χ]; exact add_le_add (through_contraction ..) le_rfl)))
  have both := sqrt_mul_add_sqrt_mul_le (a := 2 ^ 2) (b := (d + 1) / gain s) (by positivity) (by positivity)
    (add_nonneg (normSq_nonneg (φ - L)) (normSq_nonneg (χ - L')))
    (mul_nonneg κ.le (add_nonneg (C.caught_nonneg σ.O σ.side σ.S L) (C.inv.caught_nonneg σ.O σ.side σ.S L')))
  rw [Real.sqrt_mul (sq_nonneg 2), Real.sqrt_sq two_pos.le, ← mul_assoc, div_mul_cancel₀ _ κ.ne'] at both
  refine le_trans (by linarith) (add_le_add le_rfl (both.trans (Real.sqrt_le_sqrt ?_)))
  rw [show (2 : ℝ) ^ 2 = 4 by norm_num]
  exact mul_le_mul_of_nonneg_left (by simp only [Circuit.caught]; linarith) (by positivity)

/-- **Step 4,** for all of them. -/
theorem sqrt_potential_segments (depth : Circuit.HasQueryDepth segments.flatten d) :
    √(σ.potentialAfter segments.flatten x₀ x₁ (through σ.toEnvironment segments.flatten *ᵥ φ) χ) ≤
      √(potential x₀ x₁ φ (through σ.toEnvironment (Circuit.inv segments.flatten) *ᵥ χ)) +
      √((4 * segments.length + (d + 2 * segments.length) / gain s) * (2 * total s σ.toEnvironment segments φ χ)) := by
  have κ := gain_pos pos
  induction segments generalizing x₀ x₁ φ d with
  | nil => simp [total, through, Circuit.watched, Setting.potentialAfter]
  | cons C segments ih =>
    obtain ⟨d₁, d₂, h₁, h₂, le⟩ := depth.cut List.flatten_cons
    have first := sqrt_potential_segment φ (through σ.toEnvironment (Circuit.inv segments.flatten) *ᵥ χ) pos σ x₀ x₁ h₁
    rw [List.flatten_cons, Setting.potentialAfter_append, Circuit.inv_append, through, through, Circuit.watched_append,
      Circuit.watched_append, ← mulVec_mulVec, ← mulVec_mulVec]
    refine (ih _ _ _ h₂).trans ((add_le_add first le_rfl).trans ((add_assoc ..).trans_le (add_le_add le_rfl ?_)))
    refine (sqrt_mul_add_sqrt_mul_le (by positivity) (by positivity)
      (mul_nonneg two_pos.le (add_nonneg (amplified_nonneg ..) (amplified_nonneg ..)))
      (mul_nonneg two_pos.le (total_nonneg ..))).trans (Real.sqrt_le_sqrt ?_)
    rw [← mul_add, ← total_cons]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg two_pos.le (total_nonneg ..))
    have : ((d₁ : ℝ) + d₂) * (gain s)⁻¹ ≤ (d + 1) * (gain s)⁻¹ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast le) (by positivity)
    simp only [List.length_cons, Nat.cast_succ, div_eq_mul_inv]; linarith

/-- **Theorem 13.2, first inequality.** Each cut may divide a layer, and each segment makes a move of its own at its end. -/
theorem gap_le_total (whole : segments.flatten = A.circuit) (depth : A.circuit.HasQueryDepth d) :
    σ.gap ≤ (4 * segments.length + (d + 2 * segments.length) / gain s) *
      (2 * total s σ.toEnvironment segments σ.start (signFlip A.output *ᵥ through σ.toEnvironment A.circuit *ᵥ σ.start)) := by
  have κ := gain_pos pos
  have := sqrt_potential_segments segments σ.start (signFlip A.output *ᵥ through σ.toEnvironment A.circuit *ᵥ σ.start) pos σ
    σ.start σ.start (whole ▸ depth)
  rw [whole, potential_start, Real.sqrt_zero, zero_add,
    Real.sqrt_le_sqrt_iff (mul_nonneg (by positivity) (mul_nonneg two_pos.le (total_nonneg ..)))] at this
  exact (σ.gap_le_potential _).trans this

end Segments
end OneWayToHiding
