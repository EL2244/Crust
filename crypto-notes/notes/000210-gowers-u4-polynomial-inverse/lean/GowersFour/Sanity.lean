import GowersFour.Exponent
import Shared.LinearAlgebra.Rank
/-!
# The hypotheses can be met, and the conclusions can fail

The map of Example 2.2 meets the hypotheses of Theorem 2.1 and Corollary 7.5, and its equations are not exact. Squaring in
a large field is far from every affine map, and a random function is far from every cubic.
-/

noncomputable section

open BigOperators Finset Law Matrix Real

namespace GowersFour

variable {p n : ℕ} [Fact p.Prime]

/-! ## A map that is roughly additive -/

theorem rank_cross_le (a b : Fin n → ZMod p) : (vecMulVec a b + vecMulVec b a).rank ≤ 2 :=
  (rank_add_le _ _).trans (add_le_add (rank_vecMulVec_le a b) (rank_vecMulVec_le b a))

/-- The map `a ↦ a aᵀ` meets the hypothesis of Corollary 7.5 with `r = 2`. -/
theorem outer_nearly_additive (a b : Fin n → ZMod p) :
    (vecMulVec a a + vecMulVec b b - vecMulVec (a + b) (a + b)).rank ≤ 2 := by
  rw [← rank_neg]
  convert rank_cross_le a b using 2
  ext i j
  simp only [Matrix.neg_apply, Matrix.sub_apply, Matrix.add_apply, vecMulVec_apply, Pi.add_apply]
  ring

/-- It respects all `p ^ (3n)` additive quadruples up to rank 2. -/
theorem outer_respects_quadruples :
    Set.ncard {(a₁, a₂, a₃, a₄) : (Fin n → ZMod p) × (Fin n → ZMod p) × (Fin n → ZMod p) × (Fin n → ZMod p) |
      a₁ + a₂ = a₃ + a₄ ∧ (vecMulVec a₁ a₁ + vecMulVec a₂ a₂ - vecMulVec a₃ a₃ - vecMulVec a₄ a₄).rank ≤ 2} =
        p ^ (3 * n) := by
  let quadruple (t : (Fin n → ZMod p) × (Fin n → ZMod p) × (Fin n → ZMod p)) :=
    (t.1, t.1 + t.2.1 + t.2.2, t.1 + t.2.1, t.1 + t.2.2)
  have injective : Function.Injective quadruple := by
    rintro ⟨x, h, k⟩ ⟨x', h', k'⟩ e
    simp only [quadruple, Prod.mk.injEq] at e
    obtain ⟨rfl, -, e₁, e₂⟩ := e
    rw [add_left_cancel e₁, add_left_cancel e₂]
  refine (congrArg _ ?_).trans ((Set.ncard_range_of_injective injective).trans (by simp [← pow_add]; ring))
  refine Set.ext fun ⟨a₁, a₂, a₃, a₄⟩ => ⟨fun ⟨sum, _⟩ => ⟨(a₁, a₃ - a₁, a₄ - a₁), ?_⟩, ?_⟩
  · simp only [quadruple, add_sub_cancel, ← add_sub_assoc, ← sum, add_sub_cancel_left]
  · rintro ⟨⟨x, h, k⟩, e⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ : x = a₁ ∧ x + h + k = a₂ ∧ x + h = a₃ ∧ x + k = a₄ := by simpa [quadruple] using e
    refine ⟨by abel, ?_⟩
    convert rank_cross_le h k using 2
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, vecMulVec_apply, Pi.add_apply]
    ring

/-- For `p = 2` it respects no quadruple of four distinct points exactly. -/
theorem outer_not_exact {a₁ a₂ a₃ a₄ : Fin n → ZMod 2} (sum : a₁ + a₂ = a₃ + a₄) (h₂ : a₁ ≠ a₂) (h₃ : a₁ ≠ a₃)
    (h₄ : a₁ ≠ a₄) : vecMulVec a₁ a₁ + vecMulVec a₂ a₂ ≠ vecMulVec a₃ a₃ + vecMulVec a₄ a₄ := by
  obtain rfl := eq_sub_of_add_eq' sum
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩, k, hk⟩ := And.intro (Function.ne_iff.1 h₃) (And.intro (Function.ne_iff.1 h₄) (Function.ne_iff.1 h₂))
  intro exact
  have first := congrFun₂ exact i j
  have second := congrFun₂ exact i k
  simp only [Matrix.add_apply, vecMulVec_apply, Pi.sub_apply, Pi.add_apply] at first second hk
  have impossible : ∀ x y z x' y' z' x'' y'' z'' : ZMod 2, x ≠ x' → y ≠ y'' → z ≠ z' + z'' - z →
      x * y + (x' + x'' - x) * (y' + y'' - y) = x' * y' + x'' * y'' →
        x * z + (x' + x'' - x) * (z' + z'' - z) ≠ x' * z' + x'' * z'' := by decide
  exact impossible _ _ _ _ _ _ _ _ _ hi hj hk first second

/-! ## A map that is far from every affine map -/

/-- Let `φ a` be multiplication by `a ^ 2` in the field with `p ^ n` elements. The discrepancy of a quadruple that is not
degenerate is invertible. So the points at which `φ` is near a given affine map have distinct differences, and there are few
of them: the conclusion of Theorem 2.1 fails. -/
theorem exists_far_from_affine (odd : p ≠ 2) (R : ℕ) :
    ∃ (n : ℕ) (φ : (Fin n → ZMod p) → Matrix (Fin n) (Fin n) (ZMod p)),
      ∀ (L : (Fin n → ZMod p) →ₗ[ZMod p] Matrix (Fin n) (Fin n) (ZMod p)) (M : Matrix (Fin n) (Fin n) (ZMod p)),
        Set.ncard {a | (φ a - (L a + M)).rank ≤ R} * p ^ R < p ^ n := by
  classical
  let n := 4 * R + 2
  let basis := Module.finBasisOfFinrankEq (ZMod p) _ (GaloisField.finrank p (show n ≠ 0 by omega))
  let e := basis.equivFun.symm
  refine ⟨n, fun a => Algebra.leftMulMatrix basis (e a ^ 2), fun L M => ?_⟩
  let E (a : Fin n → ZMod p) := Algebra.leftMulMatrix basis (e a ^ 2) - (L a + M)
  let B : Finset (Fin n → ZMod p) := {a | (E a).rank ≤ R}
  have two : (2 : GaloisField p n) ≠ 0 := Ring.two_ne_zero (by rwa [ringChar.eq _ p])
  have distinct : Set.InjOn (fun t : (Fin n → ZMod p) × (Fin n → ZMod p) => t.1 - t.2) B.offDiag := by
    rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd (same : a - b = c - d)
    simp only [B, coe_offDiag, Set.mem_offDiag, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hab hcd
    obtain rfl : d = c - (a - b) := by rw [same, sub_sub_cancel]
    suffices a = c by simp [this]
    by_contra ne
    have discrepancy : E a - E b - (E c - E (c - (a - b))) =
        Algebra.leftMulMatrix basis (2 * (e a - e b) * (e a - e c)) := by
      rw [show 2 * (e a - e b) * (e a - e c) = e a ^ 2 - e b ^ 2 - (e c ^ 2 - (e c - (e a - e b)) ^ 2) by ring]
      simp only [E, map_sub]
      abel
    have full := rank_eq_card_iff_isUnit.2 <| (Ne.isUnit <| mul_ne_zero (mul_ne_zero two
      (sub_ne_zero.2 (e.injective.ne hab.2.2))) (sub_ne_zero.2 (e.injective.ne ne))).map (Algebra.leftMulMatrix basis)
    have small := (rank_sub_le _ _).trans (add_le_add ((rank_sub_le _ _).trans (add_le_add hab.1 hab.2.1))
      ((rank_sub_le _ _).trans (add_le_add hcd.1 hcd.2.1)))
    rw [discrepancy, full, Fintype.card_fin] at small
    omega
  have count := card_le_card_of_injOn _ (fun _ _ => mem_coe.2 (mem_univ _)) distinct
  rw [offDiag_card, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    show p ^ n = p ^ (2 * R + 1) * p ^ (2 * R + 1) by rw [← pow_add]; congr 1; omega] at count
  have one := (Fact.out : p.Prime).one_lt
  have few : #B ≤ p ^ (2 * R + 1) := by
    have := pow_pos (zero_lt_one.trans one) (2 * R + 1)
    by_contra! many
    have := Nat.mul_le_mul many many
    rw [tsub_le_iff_right] at count
    nlinarith
  calc _ = #B * p ^ R := by rw [← Set.ncard_coe_finset]; simp [B, E]
    _ ≤ p ^ (2 * R + 1 + R) := by rw [pow_add _ _ R]; exact Nat.mul_le_mul_right _ few
    _ < _ := Nat.pow_lt_pow_right one (by omega)

/-! ## A function that is far from every cubic -/

variable (p) in
/-- Some functions agree with every cubic on hardly more than `1/p` of the inputs: the conclusion of Corollary 1.2
fails. -/
theorem exists_far_from_cubics {ε : ℝ} (pos : 0 < ε) : ∃ (n : ℕ) (F : (Fin n → ZMod p) → ZMod p),
    ∀ P : MvPolynomial (Fin n) (ZMod p), P.totalDegree ≤ 3 → (dens {x | F x = P.eval x} : ℝ) < 1 / p + ε := by
  classical
  have eventually {c d : ℝ} (b : ℝ) (hc : 0 < c) (hd : 0 < d) :
      ∀ᶠ n : ℕ in Filter.atTop, ((n : ℝ) + 1) ^ 4 * b < d * exp (c * n) := by growth
  obtain ⟨n, few⟩ := (eventually (d := 2 * ε ^ 2) (log p) (log_pos (one_lt_prime (p := p))) (by positivity)).exists
  have size : Fintype.card (Fin n → ZMod p) = exp (log p * n) := by
    rw [← Nat.card_eq_fintype_card, card_eq_rpow (p := p), Module.finrank_fin_fun, rpow_def_of_pos prime_pos]
  let Cubics := {P : (Fin n → ZMod p) → ZMod p // Annihilated 4 P}
  have rare (P : Cubics) := hoeffding_count_upper (fun _ : Fin n → ZMod p => unif (ZMod p)) univ (fun x t => t = P.1 x)
    (p := 1 / p) (fun x _ => by rw [pr_unif_eq, ZMod.card]) pos.le
  obtain ⟨F, far⟩ := exists_forall_not _ <| (sum_le_sum (s := univ) fun P _ => rare P).trans_lt <| by
    have count : (Fintype.card Cubics : ℝ) ≤ exp (((n : ℝ) + 1) ^ 4 * log p) := by
      have := card_annihilated_le (p := p) (n := n) (A := ZMod p) 4
      rw [Nat.card_zmod, Nat.card_eq_fintype_card] at this
      rw [show ((n : ℝ) + 1) ^ 4 = ((n + 1) ^ 4 : ℕ) by push_cast; rfl, exp_nat_mul, exp_log prime_pos]
      exact_mod_cast this
    rw [sum_const, card_univ, card_univ, nsmul_eq_mul, exp_neg, ← div_eq_mul_inv, div_lt_one (exp_pos _), size]
    exact count.trans_lt (exp_lt_exp.2 (by linarith))
  refine ⟨n, F, fun P cubic => ?_⟩
  have := not_le.1 (far ⟨_, annihilated_eval cubic⟩)
  rw [card_univ, mul_comm, ← div_lt_iff₀ (Nat.cast_pos.2 Fintype.card_pos)] at this
  simpa only [dens, NNRat.cast_div, NNRat.cast_natCast] using this

end GowersFour
