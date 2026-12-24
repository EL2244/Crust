import AC0OfParities.Approximation
import AC0OfParities.Approximation.MajorityVote

/-!
# From polynomials to circuits

The two halves of the argument of Razborov and Smolensky meet here. A small circuit is close to a polynomial of low degree in its
inputs. So if `f` is far from all such polynomials, it is far from all small circuits.
-/

namespace AC0OfParities

variable {Ω : Type} [Finite Ω] [Nonempty Ω] {A : Set (Ω → ZMod 2)} {C f : Ω → ZMod 2} {w : ℕ} {ε η ν : ℝ}

/-- What the two counting arguments show: an integer polynomial of low degree in the inputs equals `f` on little more than
half of the points. -/
structure FarFromPolynomials (A : Set (Ω → ZMod 2)) (f : Ω → ZMod 2) (ν : ℝ) : Prop where
  /-- The bound that comes from a mask. -/
  mask : ∀ (P : Ω → ℤ) (w : ℕ), 1 ≤ w → IsPolynomialIn A P w → ((unif Ω).pr fun z => P z = (f z).val) ≤ 1 / 2 + w / √ν
  /-- The bound that comes from a matching. -/
  matching : ∀ (P : Ω → ℤ) (w k : ℕ), 1 ≤ w → IsPolynomialIn A P w → 100 * w ^ 2 * k ≤ ν →
    ((unif Ω).pr fun z => P z = (f z).val) ≤ 1 / 2 + 1 / 2 ^ (1 + k)

/-- By averaging, some one polynomial is right on most of the points. -/
theorem HasProbabilisticPolynomial.exists_close (hC : HasProbabilisticPolynomial A C w ε) :
    ∃ P, IsPolynomialIn A P w ∧ ((unif Ω).pr fun z => P z ≠ (C z).val) ≤ ε := by
  obtain ⟨μ, degree, error⟩ := hC
  obtain ⟨P, mem, le⟩ := μ.exists_mem_le_ex fun P => (unif Ω).pr fun z => P z ≠ (C z).val
  exact ⟨P, degree P mem, le.trans ((μ.ex_comm (unif Ω) _).trans_le ((unif Ω).ex_le_const error))⟩

/-- If `P` is close to `C`, then `P` bounds how often `C` is right, and `1 - P` how often it is wrong. -/
theorem HasProbabilisticPolynomial.advantage_le (hC : HasProbabilisticPolynomial A C w ε)
    (far : ∀ P, IsPolynomialIn A P w → ((unif Ω).pr fun z => P z = (f z).val) ≤ 1 / 2 + η) : advantage C f ≤ ε + η := by
  obtain ⟨P, degree, close⟩ := hC.exists_close
  have flip : ∀ b c : ZMod 2, b ≠ c → 1 - (b.val : ℤ) = c.val := by decide
  have right : ((unif Ω).pr fun z => C z = f z) ≤ ε + (1 / 2 + η) :=
    (Law.pr_le_add _ fun z eq => not_or_of_imp fun e => eq ▸ e).trans (add_le_add close (far P degree))
  have wrong : ((unif Ω).pr fun z => ¬C z = f z) ≤ ε + (1 / 2 + η) :=
    le_trans (Law.pr_le_add _ fun z ne => not_or_of_imp fun e => by rw [e, flip _ _ ne])
      (add_le_add close (far (1 - P ·) (.sub (.const 1) degree)))
  rw [Law.pr_not] at wrong
  exact abs_le.2 ⟨by linarith, by linarith⟩

namespace FarFromPolynomials

/-- Bound (c): a vote among `t` polynomials, against a matching with `t` parts. -/
theorem advantage_le_exp (far : FarFromPolynomials A f ν) (hC : HasProbabilisticPolynomial A C w (1 / 4)) (hw : 1 ≤ w) {t : ℕ}
    (ht : 100 * t ^ 3 * w ^ 2 ≤ ν) : advantage C f ≤ 2 * Real.exp (-t / 8) := by
  rw [two_mul]
  refine (hC.majority_vote t).advantage_le fun P degree => ?_
  obtain rfl | pos := t.eq_zero_or_pos
  · exact (Law.pr_le_one _ _).trans (by simp)
  refine (far.matching P (t * w) t (Nat.mul_pos pos hw) degree (by push_cast; linarith)).trans (add_le_add le_rfl ?_)
  calc (1 / 2 ^ (1 + t) : ℝ) ≤ (1 / 2) ^ t := by
        rw [← one_div_pow]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ ≤ Real.exp (-1 / 8) ^ t := pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (-1 / 8)]) t
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring

/-- A function that is far from polynomials satisfies the three bounds of Theorems 6.1 and 7.1. -/
theorem hard (far : FarFromPolynomials A f ν) (hA : SumClosed A) (hν : 0 < ν) : Hard A f ν := by
  intro C ℓ h w hℓ hw circuit
  have close : HasProbabilisticPolynomial A C w (1 / 2 ^ ℓ) := hw ▸ circuit.hasProbabilisticPolynomial hA hℓ
  have pos : 0 < w := by rw [hw]; positivity
  refine ⟨close.advantage_le fun P => far.mask P w pos, close.advantage_le fun P degree => ?_, fun t two => ?_⟩
  · have parts : 100 * (w : ℝ) ^ 2 * ⌊ν / (100 * w ^ 2)⌋₊ ≤ ν := (le_div_iff₀' (by positivity)).1 (Nat.floor_le (by positivity))
    exact (far.matching P w _ pos degree parts).trans
      (add_le_add le_rfl (one_div_pow_le_one_div_pow_of_le one_le_two (by omega)))
  · refine far.advantage_le_exp (close.mono le_rfl (one_div_le_one_div_of_le (by norm_num) ?_)) pos
    exact le_trans (by norm_num) (pow_le_pow_right₀ one_le_two two)

end FarFromPolynomials

end AC0OfParities
