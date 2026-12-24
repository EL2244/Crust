import ThreeQueryLCC.Quadratic.Average

/-!
# Powers of a quadratic family (Lemma 7.4)

Multiplying by one factor at a time, with a single bound on the noise, would lose a factor `Λ²` at each step. So we
remember where the noise arises. On the input `v`, the `i`th factor makes noise in proportion to `‖Sⁱ v‖²`, and all the
later factors together stretch it by at most `2 Λ²`.
-/

namespace ThreeQueryLCC

open Matrix Finset Realization
open Fintype (card)

variable {X m : Type} [Fintype m] [DecidableEq m] {S : X → Matrix m m ℝ} {L Λ ω : ℝ} {a : ℕ}

/-- Powers of a family that has very little noise. -/
theorem IsQuadratic.pow_of_small_noise (h : IsQuadratic S L ω) (hω : 0 ≤ ω) (small : 2 * a * Λ ^ 2 * ω ≤ 1)
    (bounded : ∀ x, ∀ j ≤ a, (S x ^ j).opNorm ≤ Λ) : IsQuadratic (fun x => S x ^ a) (a * L) (Λ ^ 2) := by
  obtain ⟨U, _, G, size, quiet⟩ := isQuadratic_iff.1 h
  have stretch (x) {j} (hj : j ≤ a) (v) : l2Norm (S x ^ j *ᵥ v) ^ 2 ≤ Λ ^ 2 * l2Norm v ^ 2 :=
    (opNorm_le_iff_sq ((opNorm_nonneg _).trans (bounded x j hj))).1 (bounded x j hj) v
  have total (x) {j} (hj : j ≤ a) (v) :
      2 * Λ ^ 2 * ω * ∑ i ∈ range j, l2Norm (S x ^ i *ᵥ v) ^ 2 ≤ Λ ^ 2 * l2Norm v ^ 2 :=
    calc _ ≤ 2 * Λ ^ 2 * ω * ∑ _ ∈ range j, Λ ^ 2 * l2Norm v ^ 2 :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => stretch x ((mem_range.1 hi).le.trans hj) v) (by positivity)
      _ = 2 * j * Λ ^ 2 * ω * (Λ ^ 2 * l2Norm v ^ 2) := by rw [sum_const, card_range, nsmul_eq_mul]; ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) (small.trans' (by gcongr))
  have build (j) (hj : j ≤ a) : ∃ (V : Type) (_ : Fintype V) (H : Realization (fun x => S x ^ j) V),
      Real.log (card V) ≤ j * L ∧ ∀ x v, H.noise x v ≤ 2 * Λ ^ 2 * ω * ∑ i ∈ range j, l2Norm (S x ^ i *ᵥ v) ^ 2 := by
    induction j with
    | zero =>
      rw [funext fun x => pow_zero (S x)]
      exact ⟨Unit, _, const X 1, by simp, fun x v => by simp [noise_const]⟩
    | succ j ih =>
      have hj := Nat.le_of_succ_le hj
      obtain ⟨V, _, H, sizeH, noiseH⟩ := ih hj
      rw [funext fun x => pow_succ (S x) j]
      refine ⟨_, _, H.mul G, (log_card_prod_le sizeH size).trans_eq (by push_cast; ring), fun x v => ?_⟩
      have step := H.noise_mul_le G x (B := 2 * Λ ^ 2)
        (fun w => by linarith [stretch x hj w, noiseH x w, total x hj w]) v
      have later := noiseH x (S x *ᵥ v)
      simp only [mulVec_mulVec, ← pow_succ] at later
      rw [sum_range_succ', pow_zero, one_mulVec]
      linarith [mul_le_mul_of_nonneg_left (quiet x v) (sq_nonneg Λ)]
  obtain ⟨V, _, H, sizeH, noiseH⟩ := build a le_rfl
  exact isQuadratic_iff.2 ⟨V, _, H, sizeH, fun x v => (noiseH x v).trans (total x le_rfl v)⟩

/-- **Lemma 7.4** for equal factors. If the powers of a quadratic family are bounded, then they are quadratic, with
polynomially many copies of the state. -/
theorem IsQuadratic.pow (h : IsQuadratic S L 1) (ha : 1 ≤ a) (hΛ : 1 ≤ Λ)
    (bounded : ∀ x, ∀ j ≤ a, (S x ^ j).opNorm ≤ Λ) :
    IsQuadratic (fun x => S x ^ a) ((2 * a * Λ) ^ 2 * L) (Λ ^ 2) := by
  have ha : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have copies : 1 ≤ 2 * a * Λ ^ 2 := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hΛ)
  refine ((h.average_real zero_le_one copies).pow_of_small_noise (by positivity) ?_ bounded).mono
    (le_of_eq (by ring)) le_rfl
  exact (mul_one_div_cancel (by positivity)).le

end ThreeQueryLCC
