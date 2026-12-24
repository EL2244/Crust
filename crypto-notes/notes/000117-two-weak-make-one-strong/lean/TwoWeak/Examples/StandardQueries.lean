import TwoWeak.Adaptive.Oracles
import TwoWeak.Examples.Blocks
import TwoWeak.Examples.FourierSampling
import TwoWeak.Statements.Adaptive

/-!
# Standard queries are not enough (Proposition 5.1)

The first `t` of the `4 t` bits name the block. The permutation `a w A` resists non-adaptive standard queries (`Blocks`). In the
cascade of two copies the scrambling `a` cancels, so the first output bit depends only on the block of `A₂ x`, and Fourier
sampling detects that (`FourierSampling`).

The paper's `A` is uniform among the invertible linear maps that preserve the first bit. A simpler map serves as well: it adds a
random linear function of the position to the name of the block, apart from its first bit.
-/

noncomputable section
namespace TwoWeak.Examples
open Equiv Filter Matrix Shared.Quantum Topology
variable {s k : ℕ}

/-! ## Hiding the blocks -/

/-- The map `A`, with the matrix `M` as its key. -/
def shear (M : Fin s → Block k) : Block (s + 1 + k) ≃ Block (s + 1) × Block k :=
  (Fin.appendEquiv _ _).symm.trans
    { toFun p := (p.1 + of (Fin.cons 0 M) *ᵥ p.2, p.2)
      invFun p := (p.1 - of (Fin.cons 0 M) *ᵥ p.2, p.2)
      left_inv _ := by simp only [add_sub_cancel_right]
      right_inv _ := by simp only [sub_add_cancel] }

theorem shear_block (M : Fin s → Block k) (x : Block (s + 1 + k)) :
    (shear M x).1 = x ∘ Fin.castAdd k + of (Fin.cons 0 M) *ᵥ x ∘ Fin.natAdd _ := rfl

theorem shear_first_bit (M : Fin s → Block k) (x : Block (s + 1 + k)) : (shear M x).1 0 = x (Fin.castAdd k 0) :=
  (congrArg (x _ + ·) (zero_dotProduct _)).trans (add_zero _)

/-- Points at the same position stay in different blocks. Otherwise `s` independent parities have to come out right. -/
theorem shear_hides : Hides (1 / 2 ^ s) (shear (s := s) (k := k)) := fun x y => by
  by_cases position : x ∘ Fin.natAdd _ = y ∘ Fin.natAdd _
  · exact (Law.pr_eq_zero _ fun M h => h.2 ((shear M).injective (Prod.ext h.1 position))).trans_le (by positivity)
  have parities : (law fun (M : Fin s → Block k) i => (x ∘ Fin.natAdd _ - y ∘ Fin.natAdd _) ⬝ᵥ M i) = unif (Block s) := by
    rw [law_pi_eq_pi fun _ z => _ ⬝ᵥ z, law_parity (sub_ne_zero.2 position), ← unif_pi]
  rw [← card_block, ← pr_eq_of_unif parities fun i => y (Fin.castAdd k i.succ) - x (Fin.castAdd k i.succ)]
  refine Law.pr_mono _ fun M h => funext fun i => ?_
  have bit : x (Fin.castAdd k i.succ) + M i ⬝ᵥ x ∘ Fin.natAdd _ = y (Fin.castAdd k i.succ) + M i ⬝ᵥ y ∘ Fin.natAdd _ :=
    congrFun h.1 i.succ
  rw [dotProduct_comm, dotProduct_sub, sub_eq_sub_iff_add_eq_add, ← bit, add_comm]

/-! ## The flaw in the cascade -/

/-- The first output bit of the cascade depends only on the block of `A₂ x`. -/
theorem cascade_dependsOnForms (a : Block (s + 1) × Block k ≃ Block (s + 1 + k)) {π : Perm (Block (s + 1 + k))}
    (member : π ∈ (cascade (randomFlawed a shear) (randomFlawed a shear)).support) :
    DependsOnForms (s + 1) (Pi.single (Fin.castAdd k 0) 1) π := by
  simp only [cascade, randomFlawed, Law.mem_support_map, Law.mem_support_prod, Law.mem_support_bind, mem_support_law,
    Prod.exists] at member
  obtain ⟨_, _, ⟨⟨M₁, τ₁, -, σ₁, rfl⟩, M₂, τ₂, -, σ₂, rfl⟩, composed⟩ := member
  have block (x) : τ₁ (shear M₁ (π x)).1 = τ₂ (shear M₂ x).1 := by
    have middle : flawed a (shear M₁) τ₁ σ₁ (π x) = flawed a (shear M₂) τ₂ σ₂ x := by simp [← composed]
    exact congrArg Prod.fst (a.injective middle)
  let bits {m} (e : Fin m → Fin (s + 1 + k)) : Matrix (Fin m) (Fin (s + 1 + k)) Bool := of fun i => Pi.single (e i) 1
  have select {m} (e : Fin m → Fin (s + 1 + k)) (x) : bits e *ᵥ x = x ∘ e :=
    funext fun i => (single_dotProduct _ _ _).trans (one_mul _)
  refine ⟨bits (Fin.castAdd k) + of (Fin.cons 0 M₂) * bits (Fin.natAdd (s + 1)), fun b => τ₁.symm (τ₂ b) 0, fun x => ?_⟩
  rw [add_mulVec, ← mulVec_mulVec, select, select, ← shear_block]
  simp only [← block, symm_apply_apply, shear_first_bit, single_dotProduct, one_mul]

/-! ## The counterexample -/

/-- With `L` blocks of `L³` points, the errors of `randomFlawed_secure` add up to `O(Q³/L)`. -/
theorem errors_le (Q : ℕ) {L : ℝ} (one : 1 ≤ L) :
    L * (20 * Q ^ 3 / L ^ 3) + (Q ^ 2 * (1 / L + 2 / L) + 4 * √(Q * (4 / L) ^ 2)) + 20 * Q ^ 3 / L ^ 4 ≤ 59 * Q ^ 3 / L := by
  have pos : 0 < L := by linarith
  have square : (Q : ℝ) ^ 2 ≤ Q ^ 3 := by
    rw [sq, pow_succ]
    exact_mod_cast Nat.mul_le_mul_right Q (Nat.le_self_pow two_ne_zero Q)
  have root : √Q ≤ Q ^ 3 := Real.sqrt_le_iff.2 ⟨by positivity, by rw [← pow_mul]; exact_mod_cast Nat.le_self_pow (by norm_num) Q⟩
  rw [Real.sqrt_mul Q.cast_nonneg, Real.sqrt_sq (by positivity)]
  calc _ ≤ L * (20 * Q ^ 3 / L ^ 2) + (Q ^ 3 * (1 / L + 2 / L) + 4 * (Q ^ 3 * (4 / L))) + 20 * Q ^ 3 / L ^ 1 := by
        gcongr L * (_ / ?_) + (?_ * _ + 4 * (?_ * _)) + _ / ?_ <;> exact pow_le_pow_right₀ one (by norm_num)
    _ = _ := by field_simp; ring

/-- Proposition 5.1 for `t = s + 1`, with explicit constants. -/
theorem exists_flawed {n : ℕ} (s : ℕ) (size : n = 4 * (s + 1)) : ∃ μ : Law (Perm (Block n)),
    (∀ Q : ℕ, SecureNonAdaptively forwardOracle Q (59 * Q ^ 3 / 2 ^ (s + 1)) μ) ∧
    Distinguishable forwardOracle (s + 1 + 1) (1 - 130 / 2 ^ (s + 1)) (cascade μ μ) := by
  obtain rfl : n = s + 1 + 3 * (s + 1) := by omega
  have two : (2 : ℝ) ≤ 2 ^ (s + 1) := le_self_pow₀ one_le_two s.succ_ne_zero
  have positions := (card_block (3 * (s + 1))).trans (pow_mul' _ _ _)
  obtain ⟨a, scrambles⟩ := exists_scrambles two (card_block _) positions (Fin.appendEquiv _ _)
  refine ⟨randomFlawed a shear, fun Q D once => (randomFlawed_secure scrambles shear_hides D once).trans ?_,
    distinguishable_of_dependsOnForms size (fun h => ?_) fun _ => cascade_dependsOnForms a⟩
  · rw [positions, card_block, size, pow_mul', show (1 : ℝ) / 2 ^ s = 2 / 2 ^ (s + 1) by rw [pow_succ]; field_simp]
    exact errors_le Q (one_le_two.trans two)
  · exact Bool.noConfusion ((Pi.single_eq_same _ _).symm.trans (congrFun h _) : true = false)

end Examples

open Equiv Examples Filter Shared.Quantum Topology

/-- **Proposition 5.1.** -/
theorem standard_queries_are_not_enough : StandardQueriesAreNotEnough := by
  refine ⟨59, fun t => 1 - 130 / 2 ^ t, ?_, fun | 0 => ⟨unif _, fun Q D _ => ?_, ?_⟩ | s + 1 => exists_flawed s rfl⟩
  · simpa [div_eq_mul_inv] using ((tendsto_pow_const_div_const_pow_of_one_lt 0 one_lt_two).const_mul 130).const_sub 1
  · rw [advantage, sub_self, abs_zero]
    positivity
  · exact distinguishable_of_attack (.const (.pure ())) (fun _ => True) (fun _ _ => Law.pr_true _) (by norm_num)

/-- The attack can be run with `Q = 2 (t + 1)` queries in place, and for this `Q` the bound `9 Q √ε` tends to zero. -/
theorem in_place_queries_are_needed : InPlaceQueriesAreNeeded := fun bound => by
  obtain ⟨C, β, large, each⟩ := standard_queries_are_not_enough
  have bounded (t : ℕ) : β t ≤ √(5184 * C * ((t + 1 : ℕ) ^ 5 / 2 ^ (t + 1))) := by
    obtain ⟨μ, secure, D, few, wins⟩ := each t
    obtain ⟨D', queries, same⟩ := D.exists_substitute (P := forwardOracle) <|
      (QueryImplements.restrict bothWays (false, ·)).substitute (implements_standard_of_inPlace (Block (4 * t)))
    have loses := bound _ μ _ _ (secure (2 * (t + 1))) D' (by omega)
    simp only [advantage, QueryAlgorithm.acceptance, same] at loses
    refine (wins.trans loses).trans_eq ?_
    rw [← Real.sqrt_sq (x := 9 * (2 * (t + 1) : ℕ)) (by positivity), ← Real.sqrt_mul (sq_nonneg _)]
    congr 1
    push_cast
    ring
  have small := (tendsto_pow_const_div_const_pow_of_one_lt 5 one_lt_two).comp (tendsto_add_atTop_nat 1)
  simpa [zero_lt_one.not_ge] using le_of_tendsto_of_tendsto' large (small.const_mul (5184 * C)).sqrt bounded

end TwoWeak
