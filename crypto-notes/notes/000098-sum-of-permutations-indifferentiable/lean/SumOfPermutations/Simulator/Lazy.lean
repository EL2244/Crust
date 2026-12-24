import SumOfPermutations.Procedures

/-!
# Sampling the oracle lazily

The values of the oracle are independent, and `B x` is the law of the value at `x`. A query replaces that law by a point
mass.
-/

noncomputable section
namespace SumOfPermutations.Proc
open Function
variable {X Y α β : Type} [DecidableEq X] {a b : ℝ} {B : X → Law Y} {φ : α → (X → Law Y) → ℝ}

/-- The expected bill, if a tick costs `a`, a query costs `b`, and `φ` is due at the end. -/
def bill (a b : ℝ) : Proc X Y α → (α → (X → Law Y) → ℝ) → (X → Law Y) → ℝ
  | ret r, φ, B => φ r B
  | tick next, φ, B => a + next.bill a b φ B
  | ask x next, φ, B => b + (B x).ex fun y => (next y).bill a b φ (update B x (.pure y))
  | draw μ next, φ, B => μ.ex fun c => (next c).bill a b φ B

@[simp] theorem bill_pure (r : α) : (pure r : Proc X Y α).bill a b φ B = φ r B := rfl
@[simp] theorem bill_tick (p : Proc X Y α) : (tick p).bill a b φ B = a + p.bill a b φ B := rfl
@[simp] theorem bill_sample (μ : Law α) : (sample μ).bill a b φ B = μ.ex (φ · B) := rfl

@[simp] theorem bill_query (x : X) (φ : Y → (X → Law Y) → ℝ) :
    (query x).bill a b φ B = b + (B x).ex fun y => φ y (update B x (.pure y)) := rfl

@[simp] theorem bill_bind (p : Proc X Y β) (f : β → Proc X Y α) :
    (p >>= f).bill a b φ B = p.bill a b (fun r B' => (f r).bill a b φ B') B := by
  induction p generalizing B <;> simp [bill, *]

theorem bill_eq_add (p : Proc X Y α) (ψ : α → (X → Law Y) → ℝ) :
    p.bill a b φ B = p.bill a b ψ B + p.bill 0 0 (fun r B' => φ r B' - ψ r B') B := by
  induction p generalizing B with
  | ret r => simp [bill]
  | tick next ih => simp only [bill]; rw [ih]; ring
  | ask x next ih => simp only [bill]; rw [Law.ex_congr _ fun y => ih y, Law.ex_add]; ring
  | draw μ next ih => simp only [bill]; rw [Law.ex_congr _ fun y => ih y, Law.ex_add]

theorem bill_mem_unit {f : α → ℝ} (hf : ∀ r, 0 ≤ f r ∧ f r ≤ 1) (p : Proc X Y α) (B : X → Law Y) :
    0 ≤ p.bill 0 0 (fun r _ => f r) B ∧ p.bill 0 0 (fun r _ => f r) B ≤ 1 := by
  induction p generalizing B <;> simp only [bill, zero_add]
  case ret r => exact hf r
  case tick ih => exact ih B
  all_goals rename_i ih; exact ⟨Law.ex_nonneg _ _ fun _ => (ih _ _).1, Law.ex_le_const _ fun _ => (ih _ _).2⟩

/-- Moving the law of each value by a statistical distance `η` costs at most `η` for each query. -/
theorem bill_le_of_close {f : α → ℝ} (hf : ∀ r, 0 ≤ f r ∧ f r ≤ 1) {η : ℝ} (hη : 0 ≤ η) (p : Proc X Y α) {B' : X → Law Y}
    (close : ∀ x (g : Y → ℝ), (∀ y, 0 ≤ g y ∧ g y ≤ 1) → (B' x).ex g ≤ η + (B x).ex g) :
    p.bill 0 0 (fun r _ => f r) B' ≤ p.bill 0 η (fun r _ => f r) B := by
  induction p generalizing B B' <;> simp only [bill, zero_add]
  case ret => exact le_rfl
  case tick ih => exact ih close
  case draw ih => exact Law.ex_mono _ fun c => ih c close
  case ask x next ih =>
    refine (close x _ fun y => bill_mem_unit hf _ _).trans (add_le_add le_rfl (Law.ex_mono _ fun y => ih y fun x' g hg => ?_))
    obtain rfl | other := eq_or_ne x' x
    · simpa using hη
    · simpa [other] using close x' g hg

variable [Finite X]

theorem ex_pi_reveal (B : X → Law Y) (x : X) (f : Y → (X → Y) → ℝ) :
    ((B x).ex fun y => (Law.pi (update B x (.pure y))).ex (f y)) = (Law.pi B).ex fun F => f (F x) F := by
  rw [Law.ex_pi_update B x, Law.ex_comm]
  simp [Law.pi_update]

/-- Lazy sampling is the same as drawing the oracle first. -/
theorem bill_eq_ex (p : Proc X Y α) (f : α → (X → Y) → ℝ) :
    p.bill 0 0 (fun r B' => (Law.pi B').ex (f r)) B = (Law.pi B).ex fun F => (p.run F).ex (f · F) := by
  induction p generalizing B <;> simp only [bill, run, zero_add, Law.ex_pure, Law.ex_bind, *]
  · exact ex_pi_reveal B _ _
  · exact Law.ex_comm _ _ _

theorem bill_eq_meanTicks (p : Proc X Y α) : p.bill 1 0 (fun _ _ => 0) B = (Law.pi B).ex fun F => p.meanTicks F := by
  induction p generalizing B <;> simp only [bill, meanTicks, zero_add, Law.ex_const, Law.ex_add, *]
  · exact ex_pi_reveal B _ _
  · exact Law.ex_comm _ _ _

end SumOfPermutations.Proc
