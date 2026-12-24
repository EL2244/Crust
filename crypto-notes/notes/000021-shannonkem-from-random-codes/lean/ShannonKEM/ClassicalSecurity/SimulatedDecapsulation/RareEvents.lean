import ShannonKEM.ClassicalSecurity.SimulatedDecapsulation.LazySampling
import ShannonKEM.Background.CloseNumbers
/-!
# Sparse inner products, and square roots as weighted sums

A bit of a syndrome is cheap to compute, since the secret vector has few ones. And the square-root bound
for a rare event can be written without roots, in a form that can be summed over keys and ciphertexts.
-/
noncomputable section
namespace ShannonKEM
open Classical Sum

/-- The inner product with a fixed vector of weight at most `t`, plus a constant, takes `t + 1` gates. -/
theorem sparse_dotProduct_cost {X κ : Type} [Fintype κ] {W : Wires X} {t : ℕ} {x : X → κ → Bit} (hx : HasV W x)
    (v : κ → Bit) (c0 : Bit) (hv : Nat.card {j // v j = 1} ≤ t) :
    C1 (t + 1) W fun z => c0 + x z ⬝ᵥ v := by
  have total := C1.sum (n := 0) (fun (j : {j // v j = 1}) z => x z j.1) fun j => (hx j.1).c1
  refine ((C1.un (c0 + ·) total).le (by omega)).congr fun z => congrArg (c0 + ·) ?_
  refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ (fun j zero => ?_)
    fun j => by rw [j.2, mul_one]
  rw [(by decide : ∀ b : Bit, b ≠ 1 → b = 0) (v j) fun one => zero ⟨⟨j, one⟩, rfl⟩, mul_zero]

/-- `SqrtLe` gives the inequality between real square roots. -/
theorem SqrtLe.sqrt_le {a b c : ℚ} (q : SqrtLe a b c) : √a ≤ √b + √c := by
  have root (b : ℚ) {ε : ℝ} (hε : 0 < ε) : ∃ x : ℚ, 0 ≤ x ∧ b ≤ x * x ∧ x < √b + ε := by
    obtain ⟨x, above, below⟩ := exists_rat_btwn (lt_add_of_pos_right √b hε)
    obtain ⟨nonneg, square⟩ := Real.sqrt_le_iff.1 above.le
    exact ⟨x, mod_cast nonneg, by rw [← sq]; exact_mod_cast square, below⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨x, x0, x1, x2⟩ := root b (half_pos hε)
  obtain ⟨y, y0, y1, y2⟩ := root c (half_pos hε)
  have : √a ≤ x + y :=
    Real.sqrt_le_iff.2 ⟨by positivity, by rw [sq]; exact_mod_cast q x y x0 y0 x1 y1⟩
  linarith

/-- If √a ≤ √b + √c, then `a` is at most a weighted sum of `b` and `c`, for any weight `k`. -/
theorem SqrtLe.le_weighted_sum {a b c k : ℚ} (q : SqrtLe a b c) (hb : 0 ≤ b) (hc : 0 ≤ c) (hk : 0 < k) :
    a ≤ (1 + k) * b + (1 + k⁻¹) * c := by
  have weights (x y : ℝ) : (x + y) ^ 2 ≤ (1 + k) * x ^ 2 + (1 + (k : ℝ)⁻¹) * y ^ 2 :=
    calc (x + y) ^ 2 ≤ (x + y) ^ 2 + (k * x - y) ^ 2 / k := le_add_of_nonneg_right (by positivity)
      _ = _ := by field_simp; ring
  have bound := (Real.sqrt_le_iff.1 q.sqrt_le).2.trans (weights _ _)
  rw [Real.sq_sqrt (mod_cast hb), Real.sq_sqrt (mod_cast hc)] at bound
  exact_mod_cast bound

end ShannonKEM
