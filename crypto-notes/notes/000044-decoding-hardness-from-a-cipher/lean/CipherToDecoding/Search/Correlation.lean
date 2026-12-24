import Shared.Complexity.Math.F2
import Shared.Probability.Basic
import Shared.Probability.Fourier.Cube

/-!
# Predictors and their correlation

A *predictor* learns from `q` training pairs and then gives a test pair a score between `-1` and `1`. It is examined on
two encryption maps, `enc 0` and `enc 1`, which will differ by flipping one bit before the last step. It is trained on
`enc 0`, and its *correlation* is half the difference between its mean scores on the two maps.
-/

noncomputable section
namespace CipherToDecoding.Search
open Complexity

/-- Means of functions bounded by one that are close outside a rare event are close. -/
theorem abs_ex_sub_le_of_good {Ω : Type} (μ : Law Ω) {f g e : Ω → ℝ} (good : Ω → Prop) (hf : ∀ ω, |f ω| ≤ 1)
    (hg : ∀ ω, |g ω| ≤ 1) (nonneg : ∀ ω, 0 ≤ e ω) (close : ∀ ω, good ω → |f ω - g ω| ≤ e ω) :
    |μ.ex f - μ.ex g| ≤ μ.ex e + 2 * μ.pr (¬good ·) := by
  classical
  rw [Law.pr_eq, ← Law.ex_const_mul, ← Law.ex_add]
  refine Law.abs_ex_sub_le _ fun ω => ?_
  by_cases h : good ω
  · simpa [h] using close ω h
  · rw [ite_eq_left h]
    linarith [abs_sub (f ω) (g ω), hf ω, hg ω, nonneg ω]

variable {X : Type} [Fintype X] [Nonempty X] {q : ℕ}

/-- A score between `-1` and `1` for a test pair, given `q` training pairs. -/
structure Predictor (X : Type) (q : ℕ) where
  score : (Fin q → X × X) → X × X → ℝ
  abs_le : ∀ train test, |score train test| ≤ 1

namespace Predictor
variable (s : Predictor X q)

/-- The mean score of a test pair after training on known pairs of `enc`. -/
def trained (enc : X → X) (test : X × X) : ℝ := (unif (Fin q → X)).ex fun P => s.score (fun i => (P i, enc (P i))) test

/-- Half the difference between the scores of the two ciphertexts of `P`. -/
def gap (enc : F2 → X → X) (P : X) : ℝ := (unif F2).ex fun b => bitSign b * s.trained (enc 0) (P, enc b P)

open Classical in
/-- The correlation on the test plaintexts that are `selected`. The others count as zero. -/
def correlation (enc : F2 → X → X) (selected : X → Prop) : ℝ :=
  (unif X).ex fun P => if selected P then s.gap enc P else 0

open Classical in
/-- The correlation is the mean result of one examination on `q + 1` plaintexts, of which the first is the test. -/
theorem correlation_eq_ex (enc : F2 → X → X) (selected : X → Prop) :
    s.correlation enc selected = (unif (Fin (q + 1) → X)).ex fun P => (if selected (P 0) then 1 else 0) *
      (unif F2).ex fun b => bitSign b * s.score (fun i => (P i.succ, enc 0 (P i.succ))) (P 0, enc b (P 0)) := by
  rw [unif_fun (Fin (q + 1)), Law.iid, Law.pi_finCons, Law.ex_bind, correlation]
  refine Law.ex_congr _ fun P => ?_
  by_cases h : selected P <;>
    simp only [Law.ex_map, Fin.cons_zero, Fin.cons_succ, h, ite_true, ite_false, one_mul, zero_mul, Law.ex_const]
  rw [Law.ex_comm, gap]
  exact Law.ex_congr _ fun b => by rw [Law.ex_const_mul, trained, unif_fun (Fin q)]

theorem abs_trained_le (enc : X → X) (test : X × X) : |s.trained enc test| ≤ 1 :=
  Law.abs_ex_le_const _ fun _ => s.abs_le _ _

theorem abs_gap_le (enc : F2 → X → X) (P : X) : |s.gap enc P| ≤ 1 :=
  Law.abs_ex_le_const _ fun b => by rw [abs_mul, abs_bitSign, one_mul]; exact s.abs_trained_le _ _

theorem abs_correlation_le (enc : F2 → X → X) (selected : X → Prop) :
    |s.correlation enc selected| ≤ (unif X).pr selected :=
  (Law.abs_ex_le _ _).trans <| Law.ex_mono _ fun P => by
    split_ifs
    exacts [s.abs_gap_le _ _, abs_zero.le]

/-- Training on two maps that rarely differ gives nearly the same scores. -/
theorem trained_close (enc enc' : X → X) (test : X × X) :
    |s.trained enc test - s.trained enc' test| ≤ 2 * q * (unif X).pr fun P => enc P ≠ enc' P := by
  refine (abs_ex_sub_le_of_good _ (e := fun _ => 0) (fun P : Fin q → X => ∀ i, enc (P i) = enc' (P i))
    (fun _ => s.abs_le _ _) (fun _ => s.abs_le _ _) (fun _ => le_rfl) fun P h => by simp [h]).trans ?_
  have := (unif (Fin q → X)).pr_exists_le_card_mul_const (E := fun i P => enc (P i) ≠ enc' (P i))
    (p := (unif X).pr fun P => enc P ≠ enc' P) fun i => by
      rw [unif_fun]
      exact (Law.pr_pi_apply (fun _ => unif X) i fun P => enc P ≠ enc' P).le
  rw [Fintype.card_fin] at this
  simp only [Law.ex_const, not_forall]
  linarith

/-- Two examinations are compared. Their training pairs rarely differ. On the `good` test plaintexts they make the same
selection and show the same two ciphertexts, which are exchanged if `flip = 1`. -/
theorem correlation_close {enc enc' : F2 → X → X} {selected selected' : X → Prop} (flip : F2) (good : X → Prop)
    {ε₁ ε₂ : ℝ} (train : ((unif X).pr fun P => enc 0 P ≠ enc' 0 P) ≤ ε₁) (rare : (unif X).pr (¬good ·) ≤ ε₂)
    (test : ∀ P, good P → (selected P ↔ selected' P) ∧ (selected P → ∀ b, enc b P = enc' (b + flip) P)) :
    |s.correlation enc selected - bitSign flip * s.correlation enc' selected'| ≤
      2 * q * ε₁ * (unif X).pr selected + 2 * ε₂ := by
  classical
  have nonneg : 0 ≤ ε₁ := (Law.pr_nonneg _ _).trans train
  rw [correlation, correlation, ← Law.ex_const_mul]
  refine (abs_ex_sub_le_of_good _ (e := fun P => if selected P then 2 * q * ε₁ else 0) good (fun P => ?_) (fun P => ?_)
    (fun P => by split_ifs <;> positivity) fun P hP => ?_).trans (by rw [Law.ex_ite]; linarith)
  · split_ifs
    exacts [s.abs_gap_le _ _, by simp]
  · rw [abs_mul, abs_bitSign, one_mul]
    split_ifs
    exacts [s.abs_gap_le _ _, by simp]
  obtain ⟨same, shown⟩ := test P hP
  by_cases h : selected P
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left (same.1 h), gap, gap, ← Law.ex_const_mul,
      ← ex_unif_comp (law_add_right flip) fun b => bitSign flip * (bitSign b * s.trained (enc' 0) (P, enc' b P))]
    refine Law.abs_ex_sub_le_const _ fun b => ?_
    rw [← mul_assoc, ← bitSign_add, add_comm b, add_add_cancel_left, ← mul_sub, abs_mul, abs_bitSign, one_mul,
      shown h b, add_comm b]
    exact (s.trained_close _ _ _).trans (by gcongr)
  · simp [h, mt same.2 h]

end Predictor

/-! ## From a distinguisher to a predictor -/

variable [NeZero q]

/-- The usual hybrid argument. The test pair takes a random place in the input of the distinguisher `f`, after uniform
pairs and before training pairs. -/
def Predictor.hybrid (f : (Fin q → X × X) → ℝ) (bounded : ∀ pairs, |f pairs| ≤ 1) : Predictor X q where
  score train test := (unif (Fin q)).ex fun i => (unif (Fin q → X × X)).ex fun U =>
    f fun l => if l.val < i then U l else if l = i then test else train l
  abs_le _ _ := Law.abs_ex_le_const _ fun _ => Law.abs_ex_le_const _ fun _ => bounded _

/-- The predictor tells a known test pair from a uniform one with `1 / q` of the distinguisher's advantage. -/
theorem Predictor.hybrid_advantage (f : (Fin q → X × X) → ℝ) (bounded : ∀ pairs, |f pairs| ≤ 1) (enc : X → X) :
    ((unif X).ex fun P => (hybrid f bounded).trained enc (P, enc P)) - (unif _).ex ((hybrid f bounded).trained enc) =
      (((unif (Fin q → X)).ex fun P => f fun i => (P i, enc (P i))) - (unif _).ex f) / q := by
  set F := (hybrid f bounded).trained enc
  let H (i : ℕ) : ℝ := (unif (Fin q → X)).ex fun P => (unif (Fin q → X × X)).ex fun U =>
    f fun l => if l.val < i then U l else (P l, enc (P l))
  have swap (test) : F test =
      (unif (Fin q)).ex fun i => (unif (Fin q → X)).ex fun P => (unif (Fin q → X × X)).ex fun U =>
        f fun l => if l.val < i then U l else if l = i then test else (P l, enc (P l)) := Law.ex_comm _ _ _
  have known : ((unif X).ex fun P => F (P, enc P)) = (unif (Fin q)).ex fun i => H i := by
    simp only [swap]
    refine (Law.ex_comm _ _ _).trans <| Law.ex_congr _ fun i => (Law.ex_comm _ _ _).trans ?_
    simp only [H, unif_fun (Fin q) X]
    refine Eq.trans ?_ (Law.ex_pi_update _ i _).symm
    refine Law.ex_congr _ fun P => Law.ex_congr _ fun x => Law.ex_congr _ fun U => congrArg f (funext fun l => ?_)
    by_cases h : l = i <;> simp [h]
  have uniform : (unif (X × X)).ex F = (unif (Fin q)).ex fun i => H (i + 1) := by
    rw [Law.ex_congr _ swap]
    refine (Law.ex_comm _ _ _).trans <| Law.ex_congr _ fun i => (Law.ex_comm _ _ _).trans <|
      Law.ex_congr _ fun P => (Law.ex_comm _ _ _).trans ?_
    rw [unif_fun (Fin q) (X × X)]
    refine Eq.trans ?_ (Law.ex_pi_update _ i _).symm
    refine Law.ex_congr _ fun U => Law.ex_congr _ fun x => congrArg f (funext fun l => ?_)
    by_cases h : l = i
    · simp [h]
    · have : l.val < i + 1 ↔ l.val < i := by have := Fin.val_ne_of_ne h; omega
      simp only [this, h, ite_false, Function.update_of_ne h]
  rw [known, uniform, ← Law.ex_sub, ex_unif, Fin.sum_univ_eq_sum_range (fun i => H i - H (i + 1)),
    Finset.sum_range_sub']
  simp [H]

end CipherToDecoding.Search
