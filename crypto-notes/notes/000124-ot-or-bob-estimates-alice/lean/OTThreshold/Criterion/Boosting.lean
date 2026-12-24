import Shared.Probability.Divergence.ChangeOfMeasure
import OTThreshold.Background.Advice
import OTThreshold.Criterion.Descent

/-! # The trained estimate is a predictor (Step 3 of Theorem 11.1)

Training an estimate and then evaluating it takes polynomial time. So if no predictor has a mean-square advantage above `a`,
then neither has the trained estimate, and some imaginary source passes the tests and has about the advantage `a` against
*unlimited* parties.

Tests may read advice. The predictor that runs them then reads the same advice, and no other. -/

noncomputable section
namespace OTThreshold.Criterion
open Complexity Cryptography Filter

section
variable {α β V : Type} [Coded α] [Coded V] {D : α → Type} [∀ a, Coded (D a)] {e : β → Tree} {a : β → α} {k : β → ℕ}

/-- Real samples and tests can be drawn, and tests can be run, in polynomial time. By the last condition, the descriptions of
the tests do not grow with the estimate. -/
structure Problem.IsEfficient (P : ∀ a, Problem V (D a)) : Prop where
  real : Samplable fun a => (P a).real
  test : PPT fun a => Function.uncurry (P a).test
  draw ⦃β : Type⦄ ⦃e : β → Tree⦄ ⦃a : β → α⦄ ⦃σ : β → V → Law F2⦄ :
    PTime e a → PSample (ext e fun _ => V) (fun p => σ p.1 p.2) → PSample e fun c => (P (a c)).draw (σ c)
  short (a : α) (σ : V → Law F2) : ((P a).draw σ).support ⊆ ((P a).draw fun _ => unif F2).support

/-- The next power of two above a polynomial is a polynomial. -/
theorem pbound_two_pow_log2 {n : β → ℕ} (hn : PTime e n) : PBound e fun c => 2 ^ ((n c).log2 + 1) :=
  (hn.pbound.two_pow_of_le_log 1 fun _ => (one_mul _).ge).mul (.const 2)

@[ptime] theorem psample_sign {i : ∀ c, Point (k c)} (hk : PTime e k) (hi : PTime e i) :
    PSample e fun c => sign (k c) (i c) := psample_dyadic hi.finVal.btime hk

namespace Problem.IsEfficient
variable {P : ∀ a, Problem V (D a)} (hP : IsEfficient P)
include hP

theorem estimate ⦃β : Type⦄ ⦃e : β → Tree⦄ ⦃a : β → α⦄ ⦃k : β → ℕ⦄ ⦃h : ∀ c, List (Update (D (a c)))⦄ ⦃v : β → V⦄
    (ha : PTime e a) (hk : PTime e k) (small : PTime e fun c => 2 ^ k c) (hh : PTime e h) (hv : PTime e v) :
    PSample e fun c => (P (a c)).estimate (k c) (h c) (v c) := by
  unfold Problem.estimate answer nudge
  ptime [hP.test.call₂]

theorem update {h : ∀ c, List (Update (D (a c)))} (ha : PTime e a) (hk : PTime e k) (small : PTime e fun c => 2 ^ k c)
    (hh : PTime e h) : PSample e fun c => (P (a c)).update (k c) (h c) := by
  unfold Problem.update tests direction imitation answer
  ptime [hP.real.call, hP.test.call₂, hP.draw, hP.estimate]

theorem trained (ha : PTime e a) (hk : PTime e k) (small : PTime e fun c => 2 ^ k c) :
    PSample e fun c => (P (a c)).trained (k c) := by
  refine .bind (psample_randomIndex (by ptime) (small.two_pow_mul 2).pbound) <|
    psample_grow (β := fun p => ((unif F2).prod ((P (a p.1)).draw fun _ => unif F2)).prod (unif F2)) (by ptime [hP.draw])
      (fun p h => ?_) .var (hP.update ha.weaken.weaken hk.weaken.weaken small.weaken.weaken .var)
  exact Law.support_bind_mono (Law.support_prod_mono subset_rfl (hP.short ..)) fun _ _ =>
    Law.support_map_mono (Law.support_subset_support_unif _) _

end Problem.IsEfficient
end

variable {V : Type}

/-- The guessing problem `ν` for a party that is also handed the advice `z`. -/
def advised (z : Advice) (ν : Law (V × F2)) : Law ((V × Advice) × F2) := ν.map fun p => ((p.1, z), p.2)

def toEstimate (k : ℕ) (i : Point k) : Estimate := .clip (1 - 2 * (i.val / 2 ^ k))

theorem cast_toEstimate (k : ℕ) (i : Point k) : ((toEstimate k i).val : ℝ) = value k i := by
  have cast : ((1 - 2 * (i.val / 2 ^ k) : ℚ) : ℝ) = value k i := by simp [value]
  exact (Estimate.cast_clip_of_abs_le (cast ▸ abs_value_le k i)).trans cast

variable [Coded V] {D : ℕ × Advice → Type} [∀ a, Coded (D a)] {P : ∀ a, Problem V (D a)}

/-- Train on a grid that is finer than `1 / n κ`, and then evaluate. -/
theorem Problem.IsEfficient.exists_predictor (hP : IsEfficient P) {n : ℕ → ℕ} (hn : PolyTime n) :
    ∃ f : Predictor (V × Advice), ∀ κ z, ∃ k, n κ < 2 ^ k ∧
      (f.ex κ (advised z (P (κ, z)).real) fun y t => 2 * y * t - t ^ 2) = (P (κ, z)).gain k := by
  obtain ⟨k, fine, hk, small⟩ : ∃ k : ℕ → ℕ, (∀ κ, n κ < 2 ^ k κ) ∧ PTime enc k ∧ PTime enc fun κ => 2 ^ k κ := by
    have := hn.ptime
    have := pbound_two_pow_log2 hn.ptime
    exact ⟨fun κ => (n κ).log2 + 1, fun _ => Nat.lt_log2_self, by ptime, by ptime⟩
  refine ⟨⟨fun κ p => ((P (κ, p.2)).trained (k κ)).bind fun h => ((P (κ, p.2)).estimate (k κ) h p.1).map (toEstimate (k κ)),
    ppt_iff.2 (.bind (hP.trained (by ptime) hk.weaken small.weaken) ?_)⟩, fun κ z => ⟨k κ, fine κ, ?_⟩⟩
  · unfold toEstimate
    ptime [hP.estimate, PTime.btime]
  · have square (y : F2) (t : ℝ) : 2 * bitSign y * t - t ^ 2 = 1 - (bitSign y - t) ^ 2 := by linear_combination bitSign_sq y
    simp only [Predictor.ex, advised, gain, Law.ex_map, Law.ex_bind, cast_toEstimate, square, Law.ex_sub, Law.ex_const]
    exact congrArg _ (Law.ex_comm ..)

/-- **Boosting.** If efficient parties have mean-square advantage at most `a`, then unlimited parties have little more in
some imaginary source that passes the tests to within `1 / q`, for any given polynomial `q`. -/
theorem boosting (hP : Problem.IsEfficient P) {I : Set ℕ} {z : ℕ → Advice} {a γ : ℝ}
    (hard : Adv₂LE I (fun κ => advised (z κ) (P (κ, z κ)).real) a) (hγ : 0 < γ) {q : ℕ → ℕ} (hq : PolyTime q) :
    ∀ᶠ κ in along I, ∃ σ, adv₂ (relabel (P (κ, z κ)).real σ) ≤ a + γ ∧ q κ * (P (κ, z κ)).misfit σ ≤ 1 := by
  obtain ⟨f, gain⟩ := hP.exists_predictor (n := fun κ => 16 * (2 * q κ + κ) ^ 4) (by efficient [hq.call])
  filter_upwards [(hard f).eventually_le_add (half_pos hγ), eventually_div_le 1 (half_pos hγ),
    along_le_atTop (eventually_ge_atTop 2)] with κ hard small (large : 2 ≤ κ)
  obtain ⟨k, fine, gain⟩ := gain κ (z κ)
  generalize P (κ, z κ) = P at *
  have large : (2 : ℝ) ≤ κ := mod_cast large
  have nonneg : (0 : ℝ) ≤ q κ := Nat.cast_nonneg _
  obtain ⟨σ, good⟩ := P.exists_imitation k (q := 2 * q κ + κ) (by linarith) (mod_cast fine.le)
  have error : 1 / (2 * q κ + κ : ℝ) ≤ 1 / κ := one_div_le_one_div_of_le (by linarith) (by linarith)
  have found : 0 ≤ P.misfit σ := Law.ex_nonneg _ _ fun _ => abs_nonneg _
  have atMostOne : P.gain k ≤ 1 := sub_le_self _ ((P.trained k).ex_nonneg _ (P.loss_nonneg k))
  refine ⟨σ, ?_, ?_⟩
  · linarith [mul_nonneg nonneg found, mul_nonneg κ.cast_nonneg found]
  · linarith [mul_nonneg κ.cast_nonneg found, adv₂_nonneg (relabel P.real σ), one_div_le_one_div_of_le two_pos large]

end OTThreshold.Criterion
