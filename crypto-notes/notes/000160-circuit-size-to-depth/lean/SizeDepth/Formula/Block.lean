import SizeDepth.Formula.Rules
import SizeDepth.Identity.Degree
import Shared.Complexity.Definitions.Encoding

/-!
# Programs and their block polynomials

A program computes a sequence of bits, each by a shallow formula in the input and the earlier bits. Circuits are programs,
and so are machines with memory. One kind of block polynomial serves for both, modelled on the paper's Section 10.3: sum over
all candidates for the block, and multiply a check for each step. The checks run in parallel, so their degrees merely add.
-/

noncomputable section

namespace SizeDepth

open Complexity Finset Expr

/-- The formula `step n` computes the bit number `n`. Its variables are the inputs `ι` and the numbers of other bits. -/
abbrev Program (ι : Type) : Type := ℕ → Expr Empty (ι ⊕ Binary ℕ)

/-- The degree of a formula is at most exponential in its depth. -/
theorem Expr.degree_eval {ν ι σ : Type} [DecidableEq ν] {S : Set σ} {x : ι → MvPolynomial σ F2}
    (h : ∀ i, DegreeLE S 1 1 (x i)) (a : Expr ν ι) (γ : ν → List Bool) : DegreeLE S 1 (2 ^ a.cost 1) (a.eval x γ) := by
  have bit (b d) : DegreeLE S 1 d (ofBit b : MvPolynomial σ F2) := by cases b; exacts [.zero, .one]
  have up {p : MvPolynomial σ F2} {k k'} (h : DegreeLE S 1 (2 ^ k) p) (le : k ≤ k') : DegreeLE S 1 (2 ^ k') p :=
    h.mono (Nat.pow_le_pow_right two_pos le)
  induction a generalizing γ with
  | const | guess => exact bit ..
  | var i => exact h i
  | add a b ha hb => exact .add (up (ha γ) (by simp; omega)) (up (hb γ) (by simp; omega))
  | mul a b ha hb =>
    exact ((up (ha γ) (le_max_left _ (b.cost 1))).mul (up (hb γ) (le_max_right (a.cost 1) _))).mono
      (by rw [mul_eq, cost_mul, pow_add]; omega)
  | sum n k a ha => exact .sum fun _ => up (ha _) (by simp)

namespace Program

variable {ι : Type} (step : Program ι)

/-- On the input `x` the program computes the bits `z`. A bit that has not been computed yet reads as zero. -/
def Computes (x : ι → Bool) (z : ℕ → Bool) : Prop :=
  ∀ n, (step n).Decides (Sum.elim x fun j => decide (j.val < n) && z j.val) (z n = true)

/-- What step `t + l` reads, in the block that begins at `t`. Bits of the block itself are taken from the candidate. -/
def source (t l : ℕ) (i : ι ⊕ Binary ℕ) : Expr Unit (ι ⊕ Binary ℕ) :=
  i.elim (fun _ => var i) fun n => if n.val < t then var i else if n.val < t + l then guess () (n.val - t) else 0

/-- The bit `l` of the candidate is what its step computes. -/
def check (t l : ℕ) : Expr Unit (ι ⊕ Binary ℕ) := 1 + guess () l + ((step (t + l)).rename Empty.elim).subst (source t l)

/-- The bit `j` of the candidate, if all `b` checks succeed. -/
def blockTerm (t b j : ℕ) : Expr Unit (ι ⊕ Binary ℕ) := guess () j * prodRange b fun l => step.check t l

/-- The block polynomial for the bit `j` of the block of `b` bits that begins at `t`. -/
def blockPoly (t b j : ℕ) : Expr Unit (ι ⊕ Binary ℕ) := sum () b (step.blockTerm t b j)

variable {step}

/-- Only the true values pass all the checks, so the block polynomial is correct (Lemmas 6.4 and 10.5). -/
theorem Computes.eval_blockPoly {x : ι → Bool} {z : ℕ → Bool} (h : step.Computes x z) {t b j : ℕ} (lt : j < b)
    {X : ι ⊕ Binary ℕ → F2} (input : ∀ i, X (.inl i) = ofBit (x i)) (earlier : ∀ n, n.val < t → X (.inr n) = ofBit (z n.val))
    (γ : Unit → List Bool) : (step.blockPoly t b j).eval X γ = ofBit (z (t + j)) := by
  -- If the candidate is right before `l`, then the check tells whether it is right at `l`.
  have check (y : List Bool) (l) (right : ∀ l' < l, y.getD l' false = z (t + l')) :
      (step.check t l).eval X (Function.update γ () y) = if y.getD l false = z (t + l) then 1 else 0 := by
    have sources (i) : (source t l i).eval X (Function.update γ () y) =
        ofBit (Sum.elim x (fun j => decide (j.val < t + l) && z j.val) i) := by
      rcases i with i | n
      · exact input i
      simp only [source, Sum.elim_inr, eval_ite, eval_var, eval_guess, Function.update_self, eval_zero]
      split_ifs with old new
      · rw [earlier n old, decide_eq_true (by omega), Bool.true_and]
      · rw [right _ (by omega), decide_eq_true new, Bool.true_and, Nat.add_sub_cancel' (not_lt.1 old)]
      · rw [decide_eq_false new]; rfl
    have decides := h (t + l) Empty.elim
    simp only [Program.check, eval_add, eval_one, eval_guess, Function.update_self, eval_subst_rename, sources]
    generalize eval (A := F2) (step (t + l)) _ _ = value, y.getD l false = guess, z (t + l) = truth at decides
    revert value guess truth
    decide
  have get (y : Fin b → Bool) {l} (lt : l < b) : (List.ofFn y).getD l false = y ⟨l, lt⟩ := by simp [lt]
  simp only [blockPoly, blockTerm, eval_sum, eval_mul, eval_guess, eval_prodRange, Function.update_self]
  rw [Fintype.sum_eq_single fun l : Fin b => z (t + l), get _ lt, prod_eq_one, mul_one]
  · intro l hl
    rw [check _ _ fun l' lt => get _ (lt.trans (mem_range.1 hl)), ite_eq_left (get _ (mem_range.1 hl))]
  · refine fun y ne => mul_eq_zero_of_right _ (by_contra fun passes => ne (funext fun l => ?_))
    have right (l) : l < b → (List.ofFn y).getD l false = z (t + l) := by
      induction l using Nat.strongRecOn with | _ l ih
      refine fun lt => by_contra fun wrong => passes (prod_eq_zero (mem_range.2 lt) ?_)
      rw [check _ _ fun l' lt' => ih l' lt' (lt'.trans lt), ite_eq_right wrong]
    exact (get y l.2).symm.trans (right l l.2)

theorem cost_blockTerm_le {s ℓ b : ℕ} (shallow : ∀ n, (step n).cost s ≤ s * ℓ) (short : b ≤ 2 ^ ℓ) (t j : ℕ) :
    (step.blockTerm t b j).cost s ≤ 3 * s + 2 * (s * ℓ) := by
  have check (l) : (step.check t l).cost s ≤ 2 * s + s * ℓ := by
    have := ((step (t + l)).rename Empty.elim).cost_subst_le (f := source t l) (s := s) (c := 0) fun i => by
      cases i <;> simp [source, apply_ite (cost s)]
    have := shallow (t + l)
    simp only [Program.check, cost_add, cost_one, cost_guess, cost_rename] at *
    omega
  exact (cost_mul_le (Nat.zero_le _) (cost_prodRange_le short fun l _ => check l)).trans (by omega)

end Program

end SizeDepth
