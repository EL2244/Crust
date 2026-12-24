import Common.Tools.StatDist
import Common.Tools.GaussReject
import Common.Tools.Law
/-! # The common part of two laws, and runs that may stop -/
noncomputable section
namespace Vrf.Aborts
open Classical Common
open scoped ENNReal
variable {Q α β σ τ : Type} {R : Q → Type}

/-- The mass that p and p' share, and none for the rest. -/
def meet (p p' : PMF β) : PMF (Option β) := ⟨fun o => o.elim (excess p p') fun b => min (p b) (p' b),
  ENNReal.summable.hasSum_iff.2 ((tsum_option _).trans (excess_add_min p p'))⟩
/-- u lies under p. -/
def Low (u : PMF (Option β)) (p : PMF β) : Prop := ∀ F : Option β → ℝ≥0∞, F none = 0 → mean u F ≤ mean p fun b => F (some b)
/-- u holds all of p but η. -/
def High (u : PMF (Option β)) (p : PMF β) (η : ℝ≥0∞) : Prop := ∀ (A C : β → ℝ≥0∞) (B : Option β → ℝ≥0∞), (∀ b, A b ≤ 1) →
  (∀ b, A b ≤ B (some b) + C b) → mean p A ≤ mean u B + η + mean p C
theorem mean_meet (p p' : PMF β) (F) : mean (meet p p') F = excess p p' * F none + ∑' b, min (p b) (p' b) * F (some b) :=
  tsum_option _
theorem low_none (p : PMF β) : Low (.pure none) p := fun F h => by rw [mean_pure, h]; exact zero_le
theorem low_left (p p' : PMF β) : Low (meet p p') p := fun F h => by
  rw [mean_meet, h, mul_zero, zero_add]; exact ENNReal.tsum_le_tsum fun b => mul_le_mul_left (min_le_left ..) _
theorem low_right (p p' : PMF β) : Low (meet p p') p' := fun F h => by
  rw [mean_meet, h, mul_zero, zero_add]; exact ENNReal.tsum_le_tsum fun b => mul_le_mul_left (min_le_right ..) _
theorem high_meet {p p' : PMF β} {η : ℝ} (h : statDist p p' ≤ η) : High (meet p p') p' (.ofReal η) := fun A C B one le => by
  refine le_trans ?_ (add_le_add_left (add_le_add (le_add_self.trans (mean_meet p p' B).ge)
    ((excess_comm ..).trans_le (excess_le_ofReal h))) _)
  rw [mean, mean, excess, ← ENNReal.tsum_add, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun b => ?_
  calc p' b * A b = min (p b) (p' b) * A b + (p' b - p b) * A b := by rw [← add_mul, add_comm, min_comm, tsub_add_min]
    _ ≤ min (p b) (p' b) * (B (some b) + C b) + (p' b - p b) := add_le_add (mul_le_mul_right (le b) _) (mul_le_of_le_one_right' (one b))
    _ ≤ _ := by rw [mul_add, add_right_comm]; gcongr; exact min_le_right ..
theorem High.two {u : PMF (Option β)} {p : PMF β} {η η' : ℝ≥0∞} (h : High u p η) {A N : β → ℝ≥0∞} {B} (one : ∀ b, A b ≤ 1)
    (le : ∀ b, A b ≤ B (some b) + (η' + (η + η') * N b)) : mean p A ≤ mean u B + (η + η') * (mean p N + 1) :=
  (h _ _ _ one le).trans_eq (by rw [mean_add, mean_const, mean_mul]; ring)

/-- One run under another, call by call. The first run scores nothing once it is dead. -/
theorem run_le {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} (dead : σ → Prop) (I : σ → τ → Prop)
    {φ : α × σ → ℝ≥0∞} {φ' : α × τ → ℝ≥0∞} (stay : ∀ x s, dead s → ∀ r ∈ (h x s).support, dead r.2)
    (zero : ∀ a s, dead s → φ (a, s) = 0) (last : ∀ a s t, I s t → φ (a, s) ≤ φ' (a, t))
    (step : ∀ x s t F F', I s t → (∀ r s, dead s → F (r, s) = 0) → (∀ r s t, I s t → F (r, s) ≤ F' (r, t)) →
      mean (h x s) F ≤ mean (h' x t) F') (p : Prog Q R α) {s t} (i : I s t) :
    mean (lawWith h p s) φ ≤ mean (lawWith h' p t) φ' := by
  induction p generalizing s t with
  | ret a => simpa only [lawWith, mean_pure] using last a s t i
  | draw d k ih => simp only [lawWith, mean_bind]; exact mean_mono _ fun b _ => ih b i
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    exact step x s t _ _ i (fun r s hs => le_zero_iff.1 (mean_le _ fun a ha => (zero _ _ (lawWith_inv stay _ hs a ha)).le))
      fun r _ _ j => ih r j
end Vrf.Aborts
