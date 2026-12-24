import TriangleKeys.Protocol.ManyBits
import TriangleKeys.Reduction.Cost
import TriangleKeys.Statements

/-!
# Eve finds a solution (Section 8.4)

* `Isolation`: we may assume that the input has exactly one solution (Lemma 8.6).
* `Masking`: one set of masks turns the input into a random instance for each tuple of blocks, in such a way that the
  index of the solution has a known value (Lemma 8.8).
* `Simulation`: we show Eve a conversation that points to this value, and she guesses a parity of the index.
* `Decoding`: many such guesses narrow the index down to a few candidates.
* `Algorithm` and `Cost`: the whole algorithm, which tests the candidates, is right and is fast.
-/

namespace TriangleKeys
open Filter
set_option synthInstance.maxSize 4096

variable {m : Model} {sizes : Sizes} {P : Pattern} {Λ : ℕ → Layout P} {q ν γ σ τ : ℝ}

/-- **Theorem 8.9.** -/
theorem reduction : Reduction := fun m P Λ q ν γ h D ξ pos time growth eve σ cost => by
  have : Param D ξ := ⟨time.ptime, growth.nonneg (.of_forall pos), growth⟩
  have fast := h.samples_algorithm (a := max (q + max σ ν) γ) pos cost (by simp) (by simp) (by simp)
  obtain ⟨A, cost, solves⟩ := fast.implemented.solves
  refine ⟨A, cost, ?_⟩
  filter_upwards [solves, h.large.tendsto_bits.eventually ((eventually_ge_atTop 4).and slack_le)] with n solves large
  exact fun noticeable advantage => solves _ (Layout.Breaks.algorithm_right ⟨large.1, large.2, pos n, noticeable, advantage⟩)

/-- The bound `4 m / L` is polynomially small, so Theorem 8.9 applies to the advantage `n ^ -ξ` if `ξ` is small enough. -/
theorem Large.noticeable {ℓ : ℕ → ℕ} (large : Large fun n => 2 ^ ℓ n) :
    ∃ δ > (0 : ℝ), ∀ ξ ≤ δ, ∀ᶠ n : ℕ in atTop, (4 * listLength (ℓ n) / 2 ^ ℓ n : ℝ) ≤ 1 / (⌊(n : ℝ) ^ ξ⌋₊ + 1 : ℕ) := by
  have short : ∀ᶠ k : ℕ in atTop, 4 * listLength k * (((2 : ℝ) ^ k) ^ (1 / 4 : ℝ) + 1) ≤ 2 ^ k := by
    clear * -
    unfold listLength
    growth
  replace short := large.tendsto_bits.eventually short
  obtain ⟨δ, pos, large⟩ := large
  refine ⟨δ * (1 / 4), by positivity, fun ξ small => ?_⟩
  filter_upwards [short, large, eventually_ge_atTop 1] with n short large one
  have root : (⌊(n : ℝ) ^ ξ⌋₊ : ℝ) ≤ ((2 : ℝ) ^ ℓ n) ^ (1 / 4 : ℝ) := calc
    _ ≤ (n : ℝ) ^ ξ := Nat.floor_le (by positivity)
    _ ≤ (n : ℝ) ^ (δ * (1 / 4)) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast one) small
    _ ≤ _ := by rw [Real.rpow_mul n.cast_nonneg]; gcongr; exact_mod_cast large
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, Nat.cast_succ]
  exact le_trans (by gcongr) short

/-- **Lemma 8.5** for a layout. -/
theorem HasExponents.works (h : HasExponents m Λ q ν γ) : Works m (fun n => (Λ n).protocol) ν := h.evaluates.works

/-- **Corollary 8.10.** An advantage of `n ^ -ξ` would give an algorithm that beats the cost `n ^ τ`. -/
theorem HasExponents.withstands (h : HasExponents m Λ q ν γ) (above : max γ (q + ν) < τ)
    (hard : Needs m sizes τ fun n => (Λ n).HasSolution) (cheap : σ < τ - q) :
    Withstands m sizes (fun n => (Λ n).protocol) σ := by
  obtain ⟨δ, pos, noticeable⟩ := h.large.noticeable
  have room : max (q + max σ ν) γ < τ := by
    simp only [← max_add_add_left, max_lt_iff] at above ⊢
    exact ⟨⟨by linarith, above.2⟩, above.1⟩
  obtain ⟨ξ, pos, small⟩ := exists_rat_btwn (lt_min pos (half_pos (sub_pos.2 room)))
  rw [lt_min_iff] at small
  let D (n : ℕ) := ⌊(n : ℝ) ^ (ξ : ℝ)⌋₊ + 1
  have power := Param.size.floor_rpow (q := ξ) (by exact_mod_cast pos.le)
  have easy : Param D ξ := (Param.add (hM := power) (hN := .const 1)).mono (by exponents)
  refine ⟨ξ, pos, fun eve cost => ?_⟩
  obtain ⟨A, fast, solves⟩ :=
    reduction m P Λ q ν γ h D ξ (fun _ => Nat.succ_pos _) easy.time.polyTime easy.growth eve σ cost.hasExponent
  refine (hard A (fast.hasCost (by linarith))).mp ?_
  filter_upwards [solves, noticeable ξ small.1.le, eventually_gt_atTop 0] with n solves noticeable pos fails
  refine (not_le.1 fun advantage => fails (solves noticeable advantage)).trans_le ?_
  rw [Real.rpow_neg n.cast_nonneg, one_div, Nat.cast_succ]
  exact inv_anti₀ (by positivity) (Nat.lt_floor_add_one _).le

/-- **Lemma 8.5 and Corollaries 8.10 and 8.11.** -/
theorem any_pattern : AnyPattern := fun m P Λ q ν γ h => ⟨h.works, fun sizes τ above hard E below => by
  have := h.dimensions
  have nonneg := h.nonneg
  have parties : ν < τ - q := by linarith [le_max_right γ (q + ν)]
  have cheap : ν * E < τ - q := by
    rcases nonneg.2.eq_or_lt with rfl | pos
    · rwa [zero_mul]
    · exact (lt_div_iff₀' pos).1 below
  obtain ⟨σ, more, less⟩ := exists_between (max_lt parties cheap)
  rw [max_lt_iff] at more
  exact ⟨h.withstands above hard cheap, (h.withstands above hard less).encryptsManyBits h.works more.1 more.2⟩⟩

end TriangleKeys
