import Vrf.Qrom.Proof.Normal.Runs
import Vrf.Qrom.Proof.Normal.Aside
/-! # Three hosts around one program, and private tables at fixed oracles -/
noncomputable section
namespace Vrf.Symmetric
open Classical Vrf.Core Function Vrf.Math
open Common hiding right
open scoped ENNReal
variable {Q Z Y α β σ₁ σ₂ σ₃ : Type} {R : Q → Type}

theorem mean_le_add {d : PMF β} {f g h : β → ℝ≥0∞} (e : ∀ b ∈ d.support, f b ≤ g b + h b) : mean d f ≤ mean d g + mean d h :=
  (mean_mono _ e).trans (mean_add ..).le
theorem mean_le_one {d : PMF β} {f : β → ℝ≥0∞} (e : ∀ b, f b ≤ 1) : mean d f ≤ 1 := mean_le _ fun b _ => e b
theorem one_le_mean {d : PMF β} {f : β → ℝ≥0∞} (e : ∀ b ∈ d.support, 1 ≤ f b) : 1 ≤ mean d f :=
  (mean_const d 1).ge.trans (mean_mono _ e)
/-- The first run is worth at most the other two. It is worth nothing once it is dead, and the third is worth 1 once it is sure. -/
theorem run_three {h₁ : (x : Q) → σ₁ → PMF (R x × σ₁)} {h₂ : (x : Q) → σ₂ → PMF (R x × σ₂)} {h₃ : (x : Q) → σ₃ → PMF (R x × σ₃)}
    (Rel : σ₁ → σ₂ → σ₃ → Prop) (Dead : σ₁ → Prop) (Sure : σ₃ → Prop)
    (dead : ∀ x s, Dead s → ∀ r ∈ (h₁ x s).support, Dead r.2) (sure : ∀ x s, Sure s → ∀ r ∈ (h₃ x s).support, Sure r.2)
    (step : ∀ x s t u, Rel s t u → ∀ F₁ F₂ F₃ : _ → ℝ≥0∞, (∀ r s' t' u', Rel s' t' u' → F₁ (r, s') ≤ F₂ (r, t') + F₃ (r, u')) →
      (∀ r s', Dead s' → F₁ (r, s') = 0) → (∀ r u', Sure u' → 1 ≤ F₃ (r, u')) → (∀ y, F₁ y ≤ 1) →
      mean (h₁ x s) F₁ ≤ mean (h₂ x t) F₂ + mean (h₃ x u) F₃)
    {φ₁ : α × σ₁ → ℝ≥0∞} {φ₂ : α × σ₂ → ℝ≥0∞} {φ₃ : α × σ₃ → ℝ≥0∞} (le : ∀ y, φ₁ y ≤ 1) (zero : ∀ a s, Dead s → φ₁ (a, s) = 0)
    (one : ∀ a u, Sure u → 1 ≤ φ₃ (a, u)) (last : ∀ a s t u, Rel s t u → φ₁ (a, s) ≤ φ₂ (a, t) + φ₃ (a, u))
    (p : Prog Q R α) {s t u} (i : Rel s t u) :
    mean (lawWith h₁ p s) φ₁ ≤ mean (lawWith h₂ p t) φ₂ + mean (lawWith h₃ p u) φ₃ := by
  induction p generalizing s t u with
  | ret a => simpa only [lawWith, mean_pure] using last a s t u i
  | draw d k ih => simp only [lawWith, mean_bind]; exact mean_le_add fun b _ => ih b i
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    exact step x s t u i _ _ _ (fun r s' t' u' j => ih r j) (fun r s' d =>
      nonpos_iff_eq_zero.1 (mean_le _ fun y hy => (zero y.1 y.2 (lawWith_inv dead _ d y hy)).le))
      (fun r u' d => one_le_mean fun y hy => one y.1 y.2 (lawWith_inv sure _ d y hy)) fun _ => mean_le_one le

variable (g : (x : Q) → R x) (μ : PMF Y)
/-- Fixed functions beside a random oracle that is drawn as it is read. -/
def lazily : (c : Q ⊕ Z) → (Z → Option Y) → PMF (Two R (fun _ => Y) c × (Z → Option Y)) :=
  fun c T => fixed g (keeps (fun _ => μ) c T)
theorem fixed_aside_true (p : Prog (Q ⊕ Z) (Two R fun _ => Y) Prop) :
    fixed g (aside (fun _ => μ) p) True = mean (lawWith (lazily g μ) p fun _ => none) fun r => ind r.1 := by
  rw [aside, fixed_map, Qrom.Normal.fixed_serve, ← mean_ind_true, mean_map]; rfl
theorem lazily_left (p : Prog Q R α) (T : Z → Option Y) (F) :
    mean (lawWith (lazily g μ) (left p) T) F = mean (fixed g p) fun a => F (a, T) := by
  have := Qrom.Normal.fixed_serve g (keeps (fun _ : Z => μ)) (left p) T
  rw [Qrom.Normal.serve_left, fixed_map] at this
  exact (congrArg (mean · F) this.symm).trans (mean_map ..)
theorem lazily_call [i : DecidableEq Z] (z : Z) (T : Z → Option Y) (F) :
    mean (lawWith (lazily g μ) (right (call z)) T) F = mean ((T z).elim μ .pure) fun v => F (v, update T z (some v)) := by
  obtain rfl : i = fun a b => propDecidable (a = b) := Subsingleton.elim ..
  rw [show (right (call z) : Prog _ (Two R fun _ => Y) _) = call (Sum.inr z) from via_call .., lawWith_call, lazily, keeps]
  cases h : T z with
  | none => simp only [fixed_map, fixed_sample, mean_map, Option.elim_none]
  | some v => simp only [fixed_pure, mean_pure, Option.elim_some]; rw [← h, update_eq_self]
theorem lazily_kept (o : Option Y) (T : Z → Option Y) (F) :
    mean (lawWith (lazily g μ) (o.elim (sample μ) pure) T) F = mean (o.elim μ .pure) fun v => F (v, T) := by
  cases o
  exacts [mean_lawWith_sample .., by simp only [Option.elim_some, lawWith_pure, mean_pure]]
end Vrf.Symmetric
