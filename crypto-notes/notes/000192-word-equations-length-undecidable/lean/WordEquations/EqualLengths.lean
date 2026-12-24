import WordEquations.Background.Computability

/-!
# Constraints of the form |X| = |Y| suffice

Every length constraint can be written as |E| = |F| for two strings of letters and variables, and then, with new
variables, as X = E, Y = F and |X| = |Y|.
-/

namespace WordEquations

open Complexity

variable {α : Type} (a : α)

/-- A string whose length is the sum of the positive terms of `f`. -/
def positivePart (f : AffineForm ℕ) : Pattern α :=
  (f.terms.flatMap fun t => .replicate t.1.toNat (var t.2)) ++ .replicate f.const.toNat (letter a)

/-- The same for `-f`. -/
def negativePart (f : AffineForm ℕ) : Pattern α := positivePart a (.sub ⟨[], 0⟩ f)

theorem eval_eq_zero_iff (f : AffineForm ℕ) (σ : ℕ → List α) : f.eval (fun n => (σ n).length) = 0 ↔
    (substitute σ (positivePart a f)).length = (substitute σ (negativePart a f)).length := by
  have power (k s) : (substitute σ (.replicate k s)).length = k * (substitute σ [s]).length := by simp [substitute]
  suffices f.eval (fun n => (σ n).length) =
      (substitute σ (positivePart a f)).length - (substitute σ (negativePart a f)).length by omega
  obtain ⟨terms, c⟩ := f
  induction terms with
  | nil => simp [positivePart, negativePart, AffineForm.sub, power]
  | cons t terms ih =>
    have split : t.1 = max t.1 0 - max (-t.1) 0 := by omega
    simp [positivePart, negativePart, AffineForm.sub, power] at ih ⊢
    linear_combination ih + (σ t.2).length * split

/-- The old variables are renamed X₃ₙ, and the constraint with number `k` gets the new variables X₃ₖ₊₁ and X₃ₖ₊₂. -/
def toEqualLengths (I : ConstrainedEquation α) : EqualLengthSystem α where
  equations := (I.equation.rename fun n => 3 * n) :: (List.range I.constraints.length).flatMap fun k =>
    let f := I.constraints.getD k ⟨[], 0⟩
    [⟨[var (3 * k + 1)], renameVars (fun n => 3 * n) (positivePart a f)⟩,
      ⟨[var (3 * k + 2)], renameVars (fun n => 3 * n) (negativePart a f)⟩]
  equalLengths := (List.range I.constraints.length).map fun k => (3 * k + 1, 3 * k + 2)

theorem solvable_iff_toEqualLengths (I : ConstrainedEquation α) :
    (∃ σ, I.IsSolution σ) ↔ ∃ σ, (toEqualLengths a I).IsSolution σ := by
  have numbered (p : AffineForm ℕ → Prop) :
      (∀ f ∈ I.constraints, p f) ↔ ∀ k < I.constraints.length, p (I.constraints.getD k ⟨[], 0⟩) := by
    simp +contextual [List.forall_mem_iff_forall_getElem]
  have defining (σ : ℕ → List α) (n E) : WordEquation.IsSolution ⟨[var n], E⟩ σ ↔ σ n = substitute σ E := by
    simp [WordEquation.IsSolution]
  simp only [ConstrainedEquation.IsSolution, EqualLengthSystem.IsSolution, toEqualLengths, numbered,
    eval_eq_zero_iff a, List.forall_mem_cons, List.forall_mem_flatMap, List.forall_mem_map, List.mem_range, defining,
    WordEquation.isSolution_rename, substitute_renameVars]
  constructor
  · rintro ⟨σ, solves, lengths⟩
    let X (k) := substitute σ (positivePart a (I.constraints.getD k ⟨[], 0⟩))
    let Y (k) := substitute σ (negativePart a (I.constraints.getD k ⟨[], 0⟩))
    refine ⟨fun n => if n % 3 = 0 then σ (n / 3) else if n % 3 = 1 then X (n / 3) else Y (n / 3), ?_⟩
    simpa [Nat.mul_add_div, X, Y, solves] using lengths
  · rintro ⟨σ, ⟨solves, new⟩, lengths⟩
    exact ⟨_, solves, fun k hk => (new k hk).1 ▸ (new k hk).2.1 ▸ lengths k hk⟩

theorem computable_toEqualLengths [Primcodable α] : Computable (toEqualLengths a) := by
  obtain ⟨_, _⟩ := exists_computablyCoded α
  refine TuringComputable.computable ?_
  suffices TuringComputable fun I => ((toEqualLengths a I).equations, (toEqualLengths a I).equalLengths) from this
  simp only [toEqualLengths, negativePart, positivePart, renameVars, letter, var]
  computable

end WordEquations
