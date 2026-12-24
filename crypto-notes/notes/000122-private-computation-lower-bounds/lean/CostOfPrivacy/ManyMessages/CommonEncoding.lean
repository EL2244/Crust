import CostOfPrivacy.Counting.AlmostAll

/-!
# One tuple of messages is possible on many inputs (Step 1 of Lemma 11.3)

This is all that the lower bound uses of correctness and privacy. We take the more frequent value of `f` where the
paper takes the value 1, so nothing needs to be assumed about `f`.
-/

namespace CostOfPrivacy.ManyMessages

open Finset

variable {k n : ℕ} {ι : Type} [Fintype ι] {π : PSM k n} {f : Fn k n} {δ ε : ℝ}

/-- The messages on the input `x` with the randomness `r`. -/
def encode (π : PSM k n) (x : Inputs k n) (r : π.Rand) : ∀ i, π.Msg i := fun i => π.enc i (x i) r

theorem messages_eq (x : Inputs k n) : π.messages x = π.rand.map (encode π x) := rfl

/-- Those of the inputs `y I` on which the referee errs when the randomness is `r`. -/
def mistakes (π : PSM k n) (f : Fn k n) (y : ι → Inputs k n) (r : π.Rand) : Finset ι :=
  {I | π.dec (encode π (y I) r) ≠ f (y I)}

/-- Whatever the shifts `e I`, one tuple `v` encodes an `α` fraction of all inputs `x`, each by randomness that errs on
at most a `ρ` fraction of the neighbours `x + e I`. -/
def HasCommonEncoding (π : PSM k n) (f : Fn k n) (ρ α : ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [Nonempty ι] (e : ι → Inputs k n), ∃ (v : ∀ i, π.Msg i) (U : Finset (Inputs k n)),
    α * 2 ^ (k * n) ≤ #U ∧ ∀ x ∈ U, ∃ r, encode π x r = v ∧ #(mistakes π f (x + e ·) r) ≤ ρ * Fintype.card ι

theorem exists_frequent_value (f : Fn k n) : ∃ b, (2 : ℝ) ^ (k * n) / 2 ≤ #{x | f x = b} :=
  Fintype.exists_le_card_fiber_of_nsmul_le_card f <| by
    rw [ZMod.card, card_inputs, ← pow_mul', nsmul_eq_mul]; push_cast; linarith

/-- With weak privacy, a tuple that is possible on one input is possible on all inputs with the same value. -/
theorem hasCommonEncoding_of_weaklyPrivate (weak : π.WeaklyPrivate f) : HasCommonEncoding π f 0 (1 / 2) := by
  intro ι _ _ e
  obtain ⟨b, frequent⟩ := exists_frequent_value f
  obtain ⟨x₀, hx₀⟩ := card_pos.1 (Nat.cast_pos.1 (lt_of_lt_of_le (by positivity) frequent))
  obtain ⟨v, possible⟩ := (π.messages x₀).support_nonempty
  refine ⟨v, univ.filter (f · = b), by linarith, fun x hx => ?_⟩
  rw [weak.2 x₀ x ((mem_filter.1 hx₀).2.trans (mem_filter.1 hx).2.symm)] at possible
  obtain ⟨r, hr, encodes⟩ := Law.mem_support_map.1 possible
  have right (y) : ¬π.dec (encode π y r) ≠ f y :=
    Law.pr_eq_zero_iff.1 ((weak.1 y).antisymm (Law.pr_nonneg _ _)) _ (Law.mem_support_map.2 ⟨r, hr, rfl⟩)
  exact ⟨r, encodes, by rw [mistakes, filter_false_of_mem fun I _ => right _]; simp⟩

/-- By Markov's inequality, most values of the randomness make few mistakes. -/
theorem pr_few_mistakes [Nonempty ι] (correct : π.Correct f δ) (y : ι → Inputs k n) {c : ℝ} (hc : 0 < c) :
    1 - c * δ ≤ π.rand.pr fun r => #(mistakes π f y r) ≤ 1 / c * Fintype.card ι := by
  have size : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have limit : 0 < 1 / c * Fintype.card ι := mul_pos (by positivity) size
  have mean : (π.rand.ex fun r => #(mistakes π f y r)) ≤ Fintype.card ι * δ := by
    simp only [mistakes]
    rw [Law.ex_card_filter, ← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun I _ => correct (y I)
  have markov : (π.rand.pr fun r => 1 / c * Fintype.card ι < #(mistakes π f y r)) ≤ c * δ :=
    (π.rand.pr_gt_le (fun _ => Nat.cast_nonneg _) limit).trans <| (div_le_iff₀ limit).2 <| mean.trans_eq (by field_simp)
  simp only [← not_le, Law.pr_not] at markov
  linarith

/-- With errors, a tuple drawn from the simulator will do. -/
theorem hasCommonEncoding_of_errors {γ : ℝ} (hγ : γ = 1 - 2 * δ - ε) (pos : 0 < γ) (hε : 0 ≤ ε)
    (correct : π.Correct f δ) (privacy : π.Private f ε) : HasCommonEncoding π f (1 / (2 + γ)) (γ / 4) := by
  classical
  intro ι _ _ e
  obtain ⟨b, frequent⟩ := exists_frequent_value f
  obtain ⟨simulated, close⟩ := privacy
  let Serves (x v) := ∃ r, encode π x r = v ∧ #(mistakes π f (x + e ·) r) ≤ 1 / (2 + γ) * Fintype.card ι
  have often (x) (hx : f x = b) : γ / 2 ≤ (simulated b).pr (Serves x) := by
    have real : 1 - (2 + γ) * δ ≤ (π.messages x).pr (Serves x) :=
      (pr_few_mistakes correct (x + e ·) (by positivity)).trans (π.rand.pr_mono fun r few => ⟨r, rfl, few⟩)
    have ideal := (statDist_le_iff.1 (close x)).pr_le (Serves x)
    rw [hx] at ideal
    linarith [mul_le_mul_of_nonneg_left (show δ ≤ 1 / 2 by linarith) pos.le]
  obtain ⟨v, hv⟩ := (simulated b).exists_ex_le fun v => #(({x | f x = b} : Finset _).filter (Serves · v))
  refine ⟨v, _, le_trans ?_ hv, fun x hx => (mem_filter.1 hx).2⟩
  rw [Law.ex_card_filter]
  refine le_trans ?_ (sum_le_sum fun x hx => often x (mem_filter.1 hx).2)
  rw [sum_const, nsmul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left frequent pos.le]

end CostOfPrivacy.ManyMessages
