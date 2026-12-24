import ShannonKEM.DecryptionFailures.OneBlock.Moments.CommonSlots
/-! Functions of disjoint sets of entries of a uniformly random table are independent. The main
result, `apart`, says that if `f` depends only on the entries whose indices satisfy `P`, and `g`
only on the other entries, then the average of their product is the product of their averages. In
the more general form `apart'`, `g` also takes the value of `f` as an argument, and its average does
not change if it reads an independent copy of the table instead. -/
noncomputable section
namespace ShannonKEM.Slots
open Classical
variable {α β Y Z : Type} [Fintype α] [Fintype β] [Fintype Y] [Nonempty Y] (P : α → β → Prop)
/-- If `f` reads only the entries in `P` and `g` only the others, then `g` may read a fresh table. -/
theorem apart' (f : (α → β → Y) → Z) (g : Z → (α → β → Y) → ℚ) (hf : ∀ X X', (∀ a b, P a b → X a b = X' a b) → f X = f X') (hg : ∀ z X X', (∀ a b, ¬ P a b → X a b = X' a b) → g z X = g z X') :
    (avg fun X => g (f X) X) = avg fun X => avg (g (f X)) := by
  let mix (X X' : α → β → Y) : α → β → Y := fun a b => if P a b then X a b else X' a b
  have ii (X X') : mix (mix X X') (mix X' X) = X := funext fun a => funext fun b => by by_cases q : P a b <;> simp only [mix, q, ite_true, ite_false]
  have e := avg_inv (fun p : _ × _ => (mix p.1 p.2, mix p.2 p.1)) (fun p => (mix p.1 p.2, mix p.2 p.1)) (fun p => Prod.ext (ii ..) (ii ..)) (fun p => Prod.ext (ii ..) (ii ..)) fun p => g (f p.1) p.1
  rw [avg_prod, avg_prod] at e
  exact (avg_congr fun X => (avg_const _).symm).trans (e.symm.trans (avg_congr fun X => avg_congr fun X' => (hg _ _ X' fun _ _ q => ite_eq_right q).trans (congrArg (g · X') (hf _ X fun _ _ q => ite_eq_left q))))
/-- So the mean of their product is the product of their means. -/
theorem apart (f g : (α → β → Y) → ℚ) (hf : ∀ X X', (∀ a b, P a b → X a b = X' a b) → f X = f X') (hg : ∀ X X', (∀ a b, ¬ P a b → X a b = X' a b) → g X = g X') :
    (avg fun X => f X * g X) = avg f * avg g :=
  (apart' P f (fun z X => z * g X) hf fun z X X' q => congrArg (z * ·) (hg X X' q)).trans ((avg_congr fun _ => avg_mul ..).trans (avg_mul' ..))
end ShannonKEM.Slots
