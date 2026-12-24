import ConcreteGap.Circuit.Routing
import ConcreteGap.Extraction.Defs

/-!
# Reading a row

The linear forms of the position are computed once for the row. Each block then costs three gates for each AND, and one
for each formula. This is where nearly all of the parties' gates go.
-/

noncomputable section
namespace ConcreteGap.Circuit
open Complexity
open Finset hiding ext

variable {α ι : Type} [Coded ι] {e : α → Tree} {Γ : Scope α ι}

variable (e Γ) in
/-- A string is computed together with all the zeros that follow it. -/
abbrev Padded (s : α → ℕ) (y : α → ℕ → F2) : Prop := Makes e Γ s (fun _ _ => True) y

theorem Padded.of {s n : α → ℕ} {y : α → ℕ → F2} (h : Vec e Γ s n y) (hn : PTime e n := by ptime) :
    Padded e Γ s fun a i => if i < n a then y a i else 0 :=
  .as (Makes.union h (Makes.wires (D := fun _ _ => True) (y := fun _ _ => 0) (fun _ _ => .inr 0) (.const _)
    fun _ _ _ _ _ => rfl))

theorem Padded.skip {y : α → ℕ → F2} (h : Padded e Γ free y) (n : ℕ) : Padded e Γ free fun a => skip n (y a) :=
  Makes.reindex h (fun _ i => n + i) (by ptime) (fun _ _ => le_rfl) fun _ _ _ _ => ⟨trivial, rfl⟩

/-- Each further linear form costs one gate. -/
theorem Padded.withSums (sums : List (ℕ × ℕ)) (n : ℕ) {y : α → ℕ → F2} (h : Padded e Γ free y) :
    Padded e Γ (fun _ => sums.length) fun a => withSums sums n (y a) := by
  induction sums generalizing ι n y with
  | nil => exact h
  | cons pair rest ih =>
    exact Makes.mono (let_bits more := Makes.as (t := fun _ => 1) (D' := fun _ _ => True) (Makes.union
      (Makes.reindex (t := fun _ => 1) (D' := fun _ i => i = n) (z := fun a _ => y a pair.1 + y a pair.2)
        (Bit.add (h.get fun _ => pair.1) (h.get fun _ => pair.2)) (fun _ _ => ()) (.const _) (fun _ _ => le_rfl)
        fun _ _ _ _ => ⟨trivial, rfl⟩) h) fun _ _ _ _ => rfl;
      ih (n + 1) more) (by simp [add_comm])

variable {x y : α → ℕ → F2}

/-- Each AND costs three gates, since a stored bit is added to both of its arguments. -/
theorem Bit.tree (t : AndTree) (hy : Padded e Γ free y) (hx : Padded e Γ free x) :
    Bit e Γ (fun _ => 3 * t.ands) fun a => t.eval (y a) (x a) := by
  induction t generalizing x with
  | leaf form => exact hy.get fun _ => form
  | and l r left right =>
    exact Makes.mono (Bit.mul (Bit.add (left (Padded.skip hx 2)) (hx.get fun _ => 0))
      (Bit.add (right (Padded.skip hx (2 + 2 * l.ands))) (hx.get fun _ => 1))) (by rw [AndTree.ands]; count)

/-- One bit of a codeword. -/
theorem Bit.trees (ts : List AndTree) (hy : Padded e Γ free y) (hx : Padded e Γ free x) :
    Bit e Γ (fun _ => 3 * (ts.map AndTree.ands).sum + ts.length) fun a => AndTree.evalSum (y a) ts (x a) := by
  induction ts generalizing x with
  | nil => exact hx.get fun _ => 0
  | cons t ts ih =>
    exact Makes.mono (Bit.add (Bit.tree t hy hx) (ih (Padded.skip hx (2 * t.ands)))) fun _ _ => by simp; omega

/-- The symbol at the position `z` of a row whose blocks are `row`. -/
theorem Vec.symbol (K : BaseCode) {lam : α → ℕ} {z : α → ℕ → F2} {row : α → ℕ × ℕ → F2} (hz : Vec e Γ free (fun _ => K.r) z)
    (hrow : Makes e Γ free (fun a k => k.1 < lam a ∧ k.2 < K.blockLength) row) (hlam : PTime e lam := by ptime) :
    Vec e Γ (fun a => K.sums.length + lam a * K.gates) lam
      fun a k => K.codeBit (fun i => if i < K.blockLength then row a (k, i) else 0) (z a) :=
  .as (let_bits forms := Padded.withSums K.sums K.r (Padded.of hz);
    Vec.of lam (Bit.trees K.formulas forms.within (Padded.of (hrow.slice (fun _ => K.blockLength) fun p i => (p.2, i)))))
    (by intros; rfl) (by simp only [BaseCode.gates, BaseCode.ands_eq]; count)

end ConcreteGap.Circuit
