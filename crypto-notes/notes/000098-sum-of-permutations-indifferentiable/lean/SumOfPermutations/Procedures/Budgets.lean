import SumOfPermutations.Procedures

/-! # Rules for the worst-case cost of a procedure -/

namespace SumOfPermutations.Proc
variable {X X' Y α β : Type} {a b r r' : ℝ} {reserve : α → ℝ} {p : Proc X Y α}

@[simp] theorem within_pure {v : α} : (pure v : Proc X Y α).Within a b reserve r ↔ reserve v ≤ r := Iff.rfl

/-- Give the first procedure `r` out of the budget `r'`. -/
theorem Within.bind (h : p.Within a b reserve r) {f : α → Proc X Y β} {reserve' : β → ℝ}
    (rest : ∀ v left, reserve v + (r' - r) ≤ left → (f v).Within a b reserve' left) : (p >>= f).Within a b reserve' r' := by
  induction p generalizing r r' with
  | ret v => exact rest v r' (by linarith [show reserve v ≤ r from h])
  | tick next ih => exact ih h fun v left le => rest v left (by linarith)
  | ask x next ih => exact fun y => ih y (h y) fun v left le => rest v left (by linarith)
  | draw μ next ih => exact fun c => ih c (h c) rest

/-- If a pass through the body costs at most `cost`, then a unit of the loop's credit is worth `a + cost`. -/
theorem within_loop {test : α → Bool} {body : α → Proc X Y α} {cost : ℝ}
    (h : ∀ v, (body v).Within a b reserve (reserve v + cost)) (c : ℕ) (v : α) (le : (a + cost) * c + reserve v ≤ r) :
    (loop test body c v).Within a b (fun out => (a + cost) * out.1 + reserve out.2) r := by
  induction c generalizing v r with
  | zero => exact le
  | succ c ih =>
    rw [loop_succ]
    split_ifs
    · push_cast at le
      exact (h v).bind fun v' left le' => ih v' (by linarith)
    · exact le

theorem Within.rename (h : p.Within a b reserve r) (f : X → X') : (p.rename f).Within a b reserve r := by
  induction p generalizing r with
  | ret v => exact h
  | tick next ih => exact ih h
  | ask x next ih => exact fun y => ih y (h y)
  | draw μ next ih => exact fun c => ih c (h c)

end SumOfPermutations.Proc
