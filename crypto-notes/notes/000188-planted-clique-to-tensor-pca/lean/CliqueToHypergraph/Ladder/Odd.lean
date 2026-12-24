import CliqueToHypergraph.Ladder.Inner

/-!
# Odd functions

A score of stage `a` reads only the first `a` parts, and is negated when the signs on any one of them are. What is
learned about a score need not have this symmetry, but it can be given it at no loss.
-/

noncomputable section

namespace CliqueToHypergraph

open Finset

section Times

variable {ι : Type} [Fintype ι]

/-- The entrywise product of two vectors of signs. -/
def times (c y : ι → Bool) : ι → Bool := fun i => y i == c i

omit [Fintype ι] in
theorem times_comm (c c' y : ι → Bool) : times c (times c' y) = times c' (times c y) :=
  funext fun i => by unfold times; cases y i <;> cases c i <;> cases c' i <;> rfl

/-- Negating fair signs does not change their law. -/
theorem ex_signs_times {m : ι → ℝ} (c : ι → Bool) (fair : ∀ i, c i = false → m i = 0) (φ : (ι → Bool) → ℝ) :
    ((signs m).ex fun y => φ (times c y)) = (signs m).ex φ := by
  suffices h : (signs m).map (times c) = signs m by conv_rhs => rw [← h, Law.ex_map]
  refine (Law.pi_map _ fun i b => b == c i).symm.trans (congrArg _ (funext fun i => Law.ext' fun ψ => ?_))
  cases hc : c i
  · simp [fair i hc, ex_randomSign, add_comm]
  · simp

theorem ex_unif_times (c : ι → Bool) (φ : (ι → Bool) → ℝ) :
    ((unif (ι → Bool)).ex fun y => φ (times c y)) = (unif (ι → Bool)).ex φ := by
  rw [← signs_zero, ex_signs_times c fun _ _ => rfl]

end Times

variable {h n a : ℕ} {f g : Row h n → ℝ}

/-- Negate the signs on the part `b`. -/
def negatePart (b : Fin h) : Row h n → Row h n := times fun v => v.1 ≠ b

/-- The function `f` reads only the first `a` parts, and is odd in each of them. -/
structure IsOdd (a : ℕ) (f : Row h n → ℝ) : Prop where
  reads : DependsOn f {v | v.1.val < a}
  odd : ∀ b : Fin h, b.val < a → ∀ y, f (negatePart b y) = -f y

namespace IsOdd

theorem zero : IsOdd a fun _ : Row h n => 0 := ⟨fun _ _ _ => rfl, fun _ _ _ => neg_zero.symm⟩

theorem comp₂ (φ : ℝ → ℝ → ℝ) (odd : ∀ x y, φ (-x) (-y) = -φ x y) (hf : IsOdd a f) (hg : IsOdd a g) :
    IsOdd a fun y => φ (f y) (g y) :=
  ⟨fun _ _ e => congrArg₂ φ (hf.reads e) (hg.reads e), fun b hb y => by simp only [hf.odd b hb, hg.odd b hb, odd]⟩

/-- Negating several parts negates the function once for each. -/
theorem negate_parts (hf : IsOdd a f) (e : Fin h → Bool) (S : Finset (Fin h)) (hS : ∀ b ∈ S, b.val < a)
    (y : Row h n) : f (fun v => if v.1 ∈ S then y v == e v.1 else y v) = (∏ b ∈ S, sgn (e b)) * f y := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert b S hb ih =>
    rw [prod_insert hb, mul_assoc, ← ih fun c hc => hS c (mem_insert_of_mem hc)]
    cases he : e b
    · rw [sgn_false, neg_one_mul, ← hf.odd b (hS b (mem_insert_self _ _))]
      exact congrArg f (funext fun v => by by_cases hv : v.1 = b <;> simp [negatePart, times, hv, hb, he])
    · rw [sgn_true, one_mul]
      exact congrArg f (funext fun v => by by_cases hv : v.1 = b <;> simp [hv, hb, he])

end IsOdd

/-- The signs of `y` on the first `a` parts, with part `b` multiplied by `e b`, and the signs of `rest` on the
others. -/
def splice (a : ℕ) (e : Fin h → Bool) (rest y : Row h n) : Row h n :=
  fun v => if v.1.val < a then y v == e v.1 else rest v

/-- The component of `ψ` that is odd in the first `a` parts, with the signs on the other parts fixed. -/
def oddPart (a : ℕ) (rest : Row h n) (ψ : Row h n → ℝ) (y : Row h n) : ℝ :=
  (unif (Fin h → Bool)).ex fun e => (∏ b ∈ univ.filter (·.val < a), sgn (e b)) * ψ (splice a e rest y)

theorem isOdd_oddPart (a : ℕ) (rest : Row h n) (ψ : Row h n → ℝ) : IsOdd a (oddPart a rest ψ) := by
  refine ⟨fun y y' same => Law.ex_congr _ fun e => ?_, fun b hb y => ?_⟩
  · rw [show splice a e rest y = splice a e rest y' from
      funext fun v => ite_congr rfl (fun hv => by rw [same v hv]) fun _ => rfl]
  · rw [oddPart, oddPart, ← Law.ex_neg, ← ex_unif_times fun c => c ≠ b]
    refine Law.ex_congr _ fun e => ?_
    have twice : splice a (times (fun c => c ≠ b) e) rest (negatePart b y) = splice a e rest y :=
      funext fun v => by
        simp only [splice, negatePart, times]
        cases y v <;> cases e v.1 <;> cases decide (v.1 ≠ b) <;> rfl
    have once : ∏ c ∈ univ.filter (·.val < a), sgn (c ≠ b) = -1 := by
      rw [prod_eq_single_of_mem b (by simpa using hb) fun c _ hc => by simp [hc]]; simp
    rw [twice]
    simp only [times, sgn_beq, prod_mul_distrib, once]
    ring

theorem ex_splice (a : ℕ) (e : Fin h → Bool) (φ : Row h n → ℝ) :
    ((unif (Row h n)).ex fun rest => (unif (Row h n)).ex fun y => φ (splice a e rest y)) = (unif (Row h n)).ex φ := by
  conv_rhs => rw [unif_fun, Law.iid, ← Law.pi_resample _ fun v : Inner h n => v.1.val < a, ← Law.iid, ← unif_fun]
  exact Law.ex_congr _ fun rest =>
    ex_unif_times (fun v : Inner h n => e v.1) fun y : Row h n => φ fun v => if v.1.val < a then y v else rest v

/-- Taking the odd component brings `ψ` closer to every odd function, on average over the signs that are fixed. -/
theorem IsOdd.ex_normSq_sub_oddPart_le (hf : IsOdd a f) (ψ : Row h n → ℝ) :
    ((unif (Row h n)).ex fun rest => normSq fun y => f y - oddPart a rest ψ y) ≤ normSq fun y => f y - ψ y := by
  let χ (e : Fin h → Bool) := ∏ b ∈ univ.filter (·.val < a), sgn (e b)
  have sq (e) : χ e * χ e = 1 := by simp only [χ, ← prod_mul_distrib, sgn_mul_self, prod_const_one]
  have fixed (e rest y) : f (splice a e rest y) = χ e * f y :=
    (hf.reads fun v (hv : v.1.val < a) => by simp [splice, hv]).trans (hf.negate_parts e _ (by simp) y)
  have jensen (rest y) : (f y - oddPart a rest ψ y) ^ 2
      ≤ (unif (Fin h → Bool)).ex fun e => (f (splice a e rest y) - ψ (splice a e rest y)) ^ 2 := by
    rw [← (unif (Fin h → Bool)).ex_const (f y), oddPart, ← Law.ex_sub]
    refine (Law.ex_sq_le _ _).trans_eq (Law.ex_congr _ fun e => ?_)
    rw [fixed]
    linear_combination (ψ (splice a e rest y) ^ 2 - f y ^ 2) * sq e
  refine (Law.ex_mono _ fun rest => Law.ex_mono _ (jensen rest)).trans_eq ?_
  simp only [Law.ex_comm _ (unif (Fin h → Bool)), ex_splice a _ fun y => (f y - ψ y) ^ 2, Law.ex_const, normSq]

end CliqueToHypergraph
