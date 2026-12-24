import MALowerBound.Family
import Shared.Algebra.Codes.ReedSolomon
import Shared.Algebra.MvPolynomial.Lines
import Shared.Algebra.Polynomial.Roots
import Shared.Probability.Basic
import Shared.Probability.Part

/-!
# Checking a claimed value of the last polynomial

Arthur is given functions `C 0, …, C I` that are claimed to be the polynomials `f 0, …, f I` of a family. He checks a
value of `C (i + 1)` against two values of `C i`, checks that `C i` has low degree on the line through these two points,
and moves to a random point of the line. A false claim is likely to stay false until he reaches `f 0`, which he can
evaluate. These are the tests in the proof of Proposition 11.1.
-/

noncomputable section

namespace MALowerBound

open Polynomial

variable {F : Type} [Field F] {M I D : ℕ}

/-- The function `g` is a polynomial in one variable of degree at most `D`, that is, a Reed–Solomon codeword. -/
abbrev IsPolynomial (D : ℕ) (g : F → F) : Prop := g ∈ LinearCode.reedSolomon id (D + 1)

/-- Different polynomials rarely agree. -/
theorem pr_agree_le [Fintype F] {g g' : F → F} (h : IsPolynomial D g) (h' : IsPolynomial D g') (ne : g ≠ g') :
    ((unif F).pr fun t => g t = g' t) ≤ D / Fintype.card F := by
  classical
  obtain ⟨ψ, degree, rfl⟩ := LinearCode.mem_reedSolomon_succ.1 h
  obtain ⟨ψ', degree', rfl⟩ := LinearCode.mem_reedSolomon_succ.1 h'
  rw [pr_unif]
  gcongr
  exact card_filter_eval_eq_eval_le (fun same => ne (by rw [same])) degree degree' _

/-! ## One step -/

namespace Step

variable (s : Step M) {f C C' : (Fin M → F) → F}

/-- The line through the two points that the step takes from `p`. -/
def line (p : Fin M → F) (t : F) : Fin M → F := AffineMap.lineMap (s.left.apply p) (s.right.apply p) t

theorem isPolynomial_line (degree : HasDegreeLE f D) (p : Fin M → F) : IsPolynomial D fun t => f (s.line p t) := by
  obtain ⟨ψ, low, values⟩ := degree.exists_polynomial_on_line (s.left.apply p) (s.right.apply p - s.left.apply p)
  exact LinearCode.mem_reedSolomon_succ.2
    ⟨ψ, low, funext fun t => by rw [line, AffineMap.lineMap_apply_module', add_comm, values, id]⟩

/-- Arthur's two tests at the point `p`, of the claim that the step leads from `C` to `C'`. -/
def Passes (D : ℕ) (C C' : (Fin M → F) → F) (p : Fin M → F) : Prop :=
  C' p = s.apply C p ∧ IsPolynomial D fun t => C (s.line p t)

/-- If a false value passes the tests, then the value at a random point of the line is likely to be false too. -/
theorem pr_escape_le [Fintype F] (degree : HasDegreeLE f D) (p : Fin M → F) :
    ((unif F).pr fun t => (s.Passes D C C' p ∧ C' p ≠ s.apply f p) ∧ C (s.line p t) = f (s.line p t)) ≤
      D / Fintype.card F := by
  by_cases h : s.Passes D C C' p ∧ C' p ≠ s.apply f p
  · refine (Law.pr_mono _ fun _ => And.right).trans (pr_agree_le h.1.2 (s.isPolynomial_line degree p) fun same => ?_)
    have left : C (s.left.apply p) = f (s.left.apply p) := by simpa [line] using congrFun same 0
    have right : C (s.right.apply p) = f (s.right.apply p) := by simpa [line] using congrFun same 1
    exact h.2 (by rw [h.1.1, apply, apply, left, right])
  · simpa [h] using div_nonneg (Nat.cast_nonneg D) (Nat.cast_nonneg (α := ℝ) (Fintype.card F))

end Step

/-! ## All steps -/

variable (step : ℕ → Step M) (p : Fin M → F)

/-- The point at which Arthur looks at `C i`. He starts at `p` with `C I`, and `t` holds his random choices. -/
def testPoint (t : Fin I → F) (i : ℕ) : Fin M → F :=
  ((List.finRange I).drop i).foldr (fun j q => (step j.val).line q (t j)) p

/-- All of Arthur's tests succeed. The last one compares `C 0` with the first polynomial. -/
def PassesTests (D : ℕ) (first : (Fin M → F) → F) (C : ℕ → (Fin M → F) → F) (t : Fin I → F) : Prop :=
  (∀ i : Fin I, (step i).Passes D (C i) (C (i + 1)) (testPoint step p t (i + 1))) ∧
    C 0 (testPoint step p t 0) = first (testPoint step p t 0)

variable {step p} {f C : ℕ → (Fin M → F) → F}

theorem testPoint_last (t : Fin I → F) : testPoint step p t I = p := by
  rw [testPoint, List.drop_of_length_le (by simp), List.foldr_nil]

theorem testPoint_eq_line (t : Fin I → F) (i : Fin I) :
    testPoint step p t i = (step i).line (testPoint step p t (i + 1)) (t i) := by
  rw [testPoint, List.drop_eq_getElem_cons (by simp), List.foldr_cons, List.getElem_finRange]
  rfl

/-- A point does not depend on the next choice. -/
theorem testPoint_update (t : Fin I → F) (i : Fin I) (u : F) :
    testPoint step p (Function.update t i u) (i + 1) = testPoint step p t (i + 1) :=
  List.foldr_rel (r := Eq) rfl fun j hj _ _ same => by
    obtain ⟨k, _, rfl⟩ := List.mem_drop_iff_getElem.1 hj
    rw [same, Function.update_of_ne (Fin.ne_of_val_ne (by simp; omega))]

variable (succ : ∀ i < I, f (i + 1) = (step i).apply (f i)) (degree : ∀ i ≤ I, HasDegreeLE (f i) D)
include succ degree

/-- **Completeness.** The true polynomials always pass. -/
theorem passesTests_of_honest (honest : ∀ i ≤ I, C i = f i) (t : Fin I → F) : PassesTests step p D (f 0) C t := by
  refine ⟨fun i => ?_, by rw [honest 0 I.zero_le]⟩
  rw [honest i i.2.le, honest (i + 1) i.2, succ i i.2]
  exact ⟨rfl, Step.isPolynomial_line _ (degree i i.2.le) _⟩

/-- **Soundness.** A false value of the last polynomial passes with probability at most `I D / q`. -/
theorem pr_passesTests_le [Fintype F] (wrong : C I p ≠ f I p) :
    (unif (Fin I → F)).pr (PassesTests step p D (f 0) C) ≤ I * (D / Fintype.card F) := by
  let Escapes (i : Fin I) (q : Fin M → F) (u : F) :=
    ((step i).Passes D (C i) (C (i + 1)) q ∧ C (i + 1) q ≠ (step i).apply (f i) q) ∧
      C i ((step i).line q u) = f i ((step i).line q u)
  -- The first claim is false and the last is true, so some step turns a false claim into a true one.
  have somewhere (t : Fin I → F) (passes : PassesTests step p D (f 0) C t) :
      ∃ i : Fin I, Escapes i (testPoint step p t (i + 1)) (t i) := by
    by_contra never
    have right (i : ℕ) (le : i ≤ I) : C i (testPoint step p t i) = f i (testPoint step p t i) := by
      induction i with
      | zero => exact passes.2
      | succ i ih =>
        exact by_contra fun ne =>
          never ⟨⟨i, le⟩, ⟨passes.1 _, succ i le ▸ ne⟩, testPoint_eq_line t ⟨i, le⟩ ▸ ih (Nat.le_of_succ_le le)⟩
    exact wrong (testPoint_last (step := step) (p := p) t ▸ right I le_rfl)
  have rare (i : Fin I) :
      ((unif (Fin I → F)).pr fun t => Escapes i (testPoint step p t (i + 1)) (t i)) ≤ D / Fintype.card F := by
    rw [unif_pi, ← Law.pi_resample_one _ i]
    simp only [Law.pr_bind, Law.pr_map, testPoint_update, Function.update_self]
    exact Law.ex_le_const _ fun t => (step i).pr_escape_le (degree i i.2.le) _
  simpa using (Law.pr_mono _ somewhere).trans (Law.pr_exists_le_card_mul_const _ rare)

end MALowerBound
