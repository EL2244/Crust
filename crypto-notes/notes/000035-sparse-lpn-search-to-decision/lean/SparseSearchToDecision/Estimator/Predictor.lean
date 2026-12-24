import SparseSearchToDecision.Estimator.Assignments
import SparseSearchToDecision.Vote

/-!
# The hybrid argument (Section 5.1)

The distinguisher tells `m` planted samples from `m` null samples. Changing the samples one at a time, we find an input
`j` whose label it notices, and so it predicts that label.

In the paper, the predictor reads the samples before `j` and draws those after `j` from the null distribution. Here it
reads all the other `m - 1` samples, and makes those after `j` null by giving them fresh labels. It then never has to
draw a random tuple, which fair coins cannot do exactly.
-/

noncomputable section
namespace SparseSearchToDecision
open Complexity Cryptography Finset Function

variable {ι : Type} [Fintype ι] {n m k : ℕ}

/-! ## The predictor -/

/-- The target takes the input `j` of the distinguisher, and the other `m - 1` samples take the other inputs in order.
This is the index of the sample at the input `i`. -/
def seat (j i : Fin m) : Option (Fin (m - 1)) :=
  if h : i.val < j.val then some ⟨i, by omega⟩ else if h : j.val < i.val then some ⟨i - 1, by omega⟩ else none

/-- The input of the distinguisher. The target `a` gets the label `y`, and the samples after it get fresh labels. -/
def question (j : Fin m) (a : Tuple n k) (z : Fin (m - 1) → Sample n k) (y : F2) (fresh : Str m) : Samples n m k :=
  unzip fun i => (seat j i).elim (a, y) fun l => if i < j then z l else ((z l).1, fresh i)

/-- Yao's next-bit predictor. It gives the target a uniform label, and compares the answer of `D` with that label. -/
def predictor (null : Law F2) (D : Samples n m k → Law F2) (j : Fin m) (a : Tuple n k) (z : Fin (m - 1) → Sample n k) :
    Law F2 :=
  (null.iid (Fin m)).bind fun fresh => (unif F2).bind fun y => (D (question j a z y fresh)).map (· + y)

/-- The expected guess of the predictor is the paper's `h`, from (5.4). -/
theorem meanSign_predictor (null : Law F2) (D : Samples n m k → Law F2) (j : Fin m) (a : Tuple n k)
    (z : Fin (m - 1) → Sample n k) : meanSign (predictor null D j a z) = (null.iid (Fin m)).ex fun fresh =>
      (D (question j a z 1 fresh)).pr (· = 1) - (D (question j a z 0 fresh)).pr (· = 1) := by
  simp only [predictor, meanSign_bind, meanSign_map_add]
  refine Law.ex_congr _ fun fresh => ?_
  rw [ex_unif_F2, meanSign_eq, meanSign_eq, bitSign_zero, bitSign_one]
  ring

namespace Hybrid

/-- The input of the distinguisher that the sample `l` takes. -/
def place : ∀ {m : ℕ}, Fin m → Fin (m - 1) → Fin m
  | _ + 1, j => j.succAbove

theorem seat_self (j : Fin m) : seat j j = none := by simp [seat]

theorem seat_place (j : Fin m) (l : Fin (m - 1)) : seat j (place j l) = some l := by
  have value : (place j l).val = if l.val < j.val then l.val else l.val + 1 :=
    match m with | _ + 1 => apply_ite Fin.val ..
  split_ifs at value
  · rw [seat, dite_eq_left (by omega)]
    exact congrArg some (Fin.ext value)
  · rw [seat, dite_eq_right (by omega), dite_eq_left (by omega)]
    exact congrArg some (Fin.ext (Nat.sub_eq_of_eq_add value))

theorem place_injective (j : Fin m) : Injective (place j) :=
  match m with | _ + 1 => Fin.succAbove_right_injective

theorem exists_place {i j : Fin m} (other : i ≠ j) : ∃ l, place j l = i :=
  match m with | _ + 1 => Fin.exists_succAbove_eq other

/-- The distinguisher sees every tuple that the predictor reads, and so every cover among them. -/
theorem girthAbove_of_question {t w : ℕ} {j : Fin m} {a : Tuple n k} {z : Fin (m - 1) → Sample n k} {y : F2}
    {fresh : Str m} (h : GirthAbove t w (question j a z y fresh).1) : GirthAbove t w (withTarget a z) := by
  have inverse : LeftInverse (seat j) fun o => o.elim j (place j) := by
    rintro (_ | l)
    exacts [seat_self j, seat_place j l]
  have tuples (i : Fin m) : (question j a z y fresh).1 i = withTarget a z (seat j i) := by
    simp only [question, unzip]
    cases seat j i <;> simp [apply_ite Prod.fst]
  simpa only [comp_def, tuples, inverse _] using h.comp inverse.injective

end Hybrid

/-! ## The edge -/

variable [NeZero n]

/-- The paper's `E`: the mean over a uniform key `x`, a random target `a` and independent samples `z i` for that key. -/
def Positions.mean (model : Positions) (P : Predicate k) (g : Str n → Tuple n k → (ι → Sample n k) → ℝ) : ℝ :=
  (unif (Str n)).ex fun x => (model.tuple n k).ex fun a => ((model.sample P x).iid ι).ex fun z => g x a z

/-- The edge of `h` is its correlation with the label that the target would get. -/
def Positions.edge (model : Positions) (P : Predicate k) (h : Tuple n k → (ι → Sample n k) → ℝ) : ℝ :=
  model.mean P fun x a z => excess P (x ∘ a) * h a z

/-- What the reductions need of a predictor with expected guess `h`. -/
structure IsPredictor (model : Positions) (P : Predicate k) (t b L : ℕ) (h : Tuple n k → (ι → Sample n k) → ℝ) :
    Prop where
  /-- It vanishes on small covers (Definition 5.1). -/
  vanishes : ∀ a z, ¬GirthAbove t (L + 1) (withTarget a z) → h a z = 0
  norm_le : (model.mean P fun _ a z => h a z ^ 2) ≤ 1
  edge : 1 / (b : ℝ) ^ L ≤ model.edge P h ^ 2

/-! ## The hybrids -/

namespace Hybrid
variable (model : Positions) (P : Predicate k) (x : Str n)

/-- The first `j` samples are planted, and the others are null. -/
def samples (m j : ℕ) : Law (Fin m → Sample n k) :=
  Law.pi fun i => if i.val < j then model.sample P x else model.nullSample P n

/-- The probability that `D` accepts the hybrid with `j` planted samples. -/
def acceptance (D : Samples n m k → Law F2) (j : ℕ) : ℝ :=
  (unif (Str n)).ex fun x => (samples model P x m j).ex fun Z => (D (unzip Z)).pr (· = 1)

theorem nullAdvantage_eq (D : Samples n m k → Law F2) :
    nullAdvantage (model.hypergraph n m k) P D = |acceptance model P D m - acceptance model P D 0| := by
  simp only [nullAdvantage, advantage, planted_eq, Law.pr_bind, Law.ex_bind, model.withKey_hypergraph,
    model.hypergraph_prod_null, Law.ex_map]
  simp only [acceptance, samples, Fin.is_lt, Nat.not_lt_zero, ite_true, ite_false, Law.ex_const]

/-- A planted sample with a fresh label is a null sample. -/
theorem samples_eq_relabel (j : ℕ) : samples model P x m j = ((model.sample P x).iid (Fin m)).bind fun Z =>
    ((nullLabel P).iid (Fin m)).map fun fresh i => if i.val < j then Z i else ((Z i).1, fresh i) := by
  have one (i : Fin m) : (if i.val < j then model.sample P x else model.nullSample P n) =
      (model.sample P x).bind fun s => (nullLabel P).map fun y => if i.val < j then s else (s.1, y) := by
    split_ifs
    · simp
    · rw [Positions.nullSample, ← model.sample_map_fst P x]
      rfl
  simp only [samples, one, Law.pi_bind, Law.pi_map]

/-- The question of the predictor is the hybrid, with the target and its label in the place of the sample `j`. -/
theorem ex_question (j : Fin m) (a : Tuple n k) (y : F2) (g : Samples n m k → ℝ) :
    (((model.sample P x).iid (Fin (m - 1))).ex fun z => ((nullLabel P).iid (Fin m)).ex fun fresh =>
      g (question j a z y fresh)) = (samples model P x m j).ex fun Z => g (unzip (update Z j (a, y))) := by
  have others : _ = (model.sample P x).iid (Fin (m - 1)) :=
    Law.pi_map_comp (fun _ => model.sample P x) (place_injective j)
  simp only [← others, samples_eq_relabel, Law.ex_bind, Law.ex_map]
  refine Law.ex_congr _ fun Z => Law.ex_congr _ fun fresh => congrArg (g ∘ unzip) (funext fun i => ?_)
  obtain rfl | other := eq_or_ne i j
  · rw [seat_self, update_self, Option.elim_none]
  · rw [update_of_ne other]
    obtain ⟨l, rfl⟩ := exists_place other
    rw [seat_place]
    rfl

/-- Neighbouring hybrids differ only in the label of the sample `j`. -/
theorem ex_succ_sub_ex (j : Fin m) (g : (Fin m → Sample n k) → ℝ) :
    (samples model P x m (j + 1)).ex g - (samples model P x m j).ex g = (model.tuple n k).ex fun a =>
      excess P (x ∘ a) * (samples model P x m j).ex fun Z => g (update Z j (a, 1)) - g (update Z j (a, 0)) := by
  have draw_first (ν : Fin m → Law (Sample n k))
      (others : ∀ i ≠ j, ν i = if i.val < j then model.sample P x else model.nullSample P n) :
      (Law.pi ν).ex g = (ν j).ex fun s => (samples model P x m j).ex fun Z => g (update Z j s) := by
    conv_lhs => rw [eq_update_iff.2 ⟨rfl, others⟩, Law.pi_update]
    exact Law.ex_comm _ _ fun Z s => g (update Z j s)
  have planted : (samples model P x m (j + 1)).ex g = _ :=
    draw_first _ fun i other => if_congr (by have := Fin.val_ne_of_ne other; omega) rfl rfl
  have null : (samples model P x m j).ex g = _ := draw_first _ fun _ _ => rfl
  rw [planted, null, ite_eq_left (Nat.lt_add_one _), ite_eq_right (lt_irrefl _), Positions.sample, Positions.nullSample,
    Law.ex_bind, Law.ex_prod, ← Law.ex_sub]
  refine Law.ex_congr _ fun a => ?_
  rw [Law.ex_map, ex_bit (P _), ex_bit (nullLabel P), excess, Law.ex_sub]
  ring

/-- The edge of the predictor is the step from one hybrid to the next. -/
theorem edge_predictor (D : Samples n m k → Law F2) (j : Fin m) :
    (model.edge P fun a z => meanSign (predictor (nullLabel P) D j a z)) =
      acceptance model P D (j + 1) - acceptance model P D j := by
  rw [acceptance, acceptance, ← Law.ex_sub]
  refine Law.ex_congr _ fun x => ?_
  rw [ex_succ_sub_ex]
  refine Law.ex_congr _ fun a => ?_
  simp only [Law.ex_const_mul, meanSign_predictor, Law.ex_sub,
    ex_question model P x j a _ fun seen => (D seen).pr (· = 1)]

/-- The steps add up to the advantage, so one of them is large. -/
theorem exists_edge {D : Samples n m k → Law F2} {ε : ℝ} (pos : 0 < m)
    (advantage : m * ε ≤ nullAdvantage (model.hypergraph n m k) P D) :
    ∃ j, ε ≤ |model.edge P fun a z => meanSign (predictor (nullLabel P) D j a z)| := by
  refine (exists_le_of_sum_le (s := univ) (f := fun _ => ε) ⟨⟨0, pos⟩, mem_univ _⟩ ?_).imp fun _ => And.right
  calc ∑ _j : Fin m, ε = m * ε := by simp
    _ ≤ |acceptance model P D m - acceptance model P D 0| := advantage.trans_eq (nullAdvantage_eq model P D)
    _ = |∑ j : Fin m, (acceptance model P D (j + 1) - acceptance model P D j)| := by
        rw [← sum_range_sub, sum_range]
    _ ≤ _ := by simpa only [edge_predictor] using abs_sum_le_sum_abs _ _

end Hybrid

/-- **Lemma 5.2.** If `D_L` has advantage `m b ^ (-L / 2)`, then one of its predictors has an edge of `b ^ (-L / 2)`. -/
theorem exists_predictor {model : Positions} {P : Predicate k} {t b L : ℕ} {D : Samples n m k → Law F2} (pos : 0 < m)
    (advantage : m * (b : ℝ) ^ (-(L : ℝ) / 2) ≤ nullAdvantage (model.hypergraph n m k) P (rejectCovers t L D)) :
    ∃ j, IsPredictor model P t b L fun a z => meanSign (predictor (nullLabel P) (rejectCovers t L D) j a z) := by
  obtain ⟨j, edge⟩ := Hybrid.exists_edge model P pos advantage
  refine ⟨j, { vanishes := fun a z cover => ?_, norm_le := ?_, edge := ?_ }⟩
  · have rejected (y : F2) (fresh : Str m) : rejectCovers t L D (question j a z y fresh) = .pure 0 :=
      ite_eq_right (mt Hybrid.girthAbove_of_question cover)
    simp only [meanSign_predictor, rejected, sub_self, Law.ex_const]
  · exact Law.ex_le_const _ fun _ => Law.ex_le_const _ fun _ => Law.ex_le_const _ fun _ =>
      (sq_le_one_iff_abs_le_one _).2 (abs_meanSign_le _)
  · calc 1 / (b : ℝ) ^ L = ((b : ℝ) ^ (-(L : ℝ) / 2)) ^ 2 := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul b.cast_nonneg, Nat.cast_ofNat, div_mul_cancel₀ _ two_ne_zero,
            Real.rpow_neg b.cast_nonneg, Real.rpow_natCast, one_div]
      _ ≤ _ := (pow_le_pow_left₀ (Real.rpow_nonneg b.cast_nonneg _) edge 2).trans_eq (sq_abs _)

end SparseSearchToDecision
