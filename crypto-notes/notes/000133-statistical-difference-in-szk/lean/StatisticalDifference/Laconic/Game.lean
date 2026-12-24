import StatisticalDifference.Laconic.Density
import Shared.Cryptography.Efficient

/-!
# One question and a short answer

Given the verifier's question, each possible reply has a bias, which says how likely it is to be accepted. The best prover picks
the largest, so its success is the average of a continuous function of these biases. And for a mixture `λ` of the verifier's
decisions, the average of `φ (A_λ θ)` is an entropy difference.
-/

noncomputable section
namespace StatisticalDifference
open Complexity Cryptography Finset

/-- The paper's `g`: the chance that the best reply is accepted, if the replies have the biases `x`. -/
def best {κ : Type} [Fintype κ] [Nonempty κ] (x : κ → ℝ) : ℝ := (1 + univ.sup' univ_nonempty x) / 2

theorem continuous_best {κ : Type} [Fintype κ] [Nonempty κ] : Continuous (best (κ := κ)) :=
  ((Continuous.finset_sup'_apply _ fun a _ => continuous_apply a).const_add 1).div_const 2

namespace Game
variable (V : Verifier) {k : ℕ} (short : V.answerLength ≤ k)

/-- The verifier's question, as a function of its coins. -/
def question (r : Str V.coins) : Str V.questionLength := V.ask (r, [])

/-- Its decision on the reply `a`, which is 1 if it accepts and -1 if it rejects. -/
def decision (a : Str V.answerLength) (r : Str V.coins) : ℤ := if V.accepts (r, [(question V r, a)]) then 1 else -1

/-- The replies are named by the strings of `k` bits. -/
def reply (a : Str k) : Str V.answerLength := fun i => a (Fin.castLE short i)

theorem reply_surjective : Function.Surjective (reply V short) := fun a =>
  ⟨fun i => if h : i.val < V.answerLength then a ⟨i, h⟩ else 0, funext fun i => dite_eq_left i.2⟩

/-- The bias of each reply, given the question `s`. -/
def biasesGiven (s : Str V.questionLength) (a : Str k) : ℝ :=
  ((unif (Str V.coins)).cond (question V · = s)).ex fun r => decision V (reply V short a) r

/-- The distribution of the vector `θ` of biases. -/
def biases : Law (Str k → ℝ) := (law (question V)).map (biasesGiven V short)

theorem decision_mem_cube (r : Str V.coins) :
    (fun a => (decision V (reply V short a) r : ℝ)) ∈ Set.Icc (-1) 1 := mem_cube.2 fun a => by
  dsimp only [decision]
  split_ifs <;> simp

theorem biases_mem_cube (x : Str k → ℝ) (h : x ∈ (biases V short).support) : x ∈ Set.Icc (-1) 1 := by
  obtain ⟨s, -, rfl⟩ := Law.mem_support_map.1 h
  exact mem_cube.2 fun a => Law.abs_ex_le_const _ fun r => mem_cube.1 (decision_mem_cube V short r) a

/-! ## The best prover -/

theorem acceptance_eq (once : V.rounds = 1) (P : V.Prover) : V.acceptance P = (law (question V)).ex fun s =>
    (P [] s).ex fun a => (1 + ((unif (Str V.coins)).cond (question V · = s)).ex fun r => decision V a r) / 2 := calc
  V.acceptance P = (unif (Str V.coins)).ex fun r => (P [] (question V r)).ex fun a => (1 + decision V a r) / 2 := by
    rw [Verifier.acceptance, Verifier.view, once, Law.pr_eq]
    refine Law.ex_congr (unif _) fun r => Law.ex_congr (P [] (question V r)) fun a => ?_
    change (if V.accepts (r, [(question V r, a)]) then 1 else 0 : ℝ) = _
    rw [decision]
    split_ifs <;> norm_num
  _ = _ := by
    rw [← (unif _).ex_ex_cond (question V) fun s r => (P [] s).ex fun a => (1 + decision V a r) / 2]
    refine Law.ex_congr (law (question V)) fun s => ?_
    rw [Law.ex_comm]
    simp only [Law.ex_div_const, Law.ex_add, Law.ex_const]

theorem acceptance_le (once : V.rounds = 1) (P : V.Prover) : V.acceptance P ≤ (biases V short).ex best := by
  rw [acceptance_eq V once]
  refine Law.ex_mono (law (question V)) fun s => Law.ex_le_const _ fun a => ?_
  obtain ⟨a, rfl⟩ := reply_surjective V short a
  exact div_le_div_of_nonneg_right (add_le_add le_rfl (le_sup' (biasesGiven V short s) (mem_univ a))) zero_le_two

theorem exists_acceptance_eq (once : V.rounds = 1) : ∃ P, V.acceptance P = (biases V short).ex best := by
  choose a _ largest using fun s => exists_mem_eq_sup' univ_nonempty (biasesGiven V short s)
  refine ⟨fun _ s => .pure (reply V short (a s)), ?_⟩
  rw [acceptance_eq V once]
  exact Law.ex_congr (law (question V)) fun s => congrArg (fun x : ℝ => (1 + x) / 2) (largest s).symm

/-! ## Mixtures of decisions -/

/-- The numerator of the bias that the mixture has, once the verifier's coins are fixed. -/
def mixed (m : Mixture (Str k)) (r : Str V.coins) : ℤ :=
  m.numerators.1 + ∑ a, m.numerators.2 a * decision V (reply V short a) r

theorem mixed_div (m : Mixture (Str k)) (r : Str V.coins) :
    (mixed V short m r : ℝ) / 2 ^ m.exponent = m.form fun a => decision V (reply V short a) r := by
  simp [mixed, Mixture.form, affine]

/-- The paper's `Z_λ`: the mixed decision, together with the question. -/
def experiment (m : Mixture (Str k)) : Law (F2 × Str V.questionLength) :=
  withBit (unif (Str V.coins)) (question V) fun r => mixed V short m r / 2 ^ m.exponent

/-- The mixture that is a fair coin. -/
def fair (k : ℕ) : Mixture (Str k) := ⟨(0, fun _ => 0), 0, by simp⟩

theorem ex_φ_form (m : Mixture (Str k)) :
    ((biases V short).ex fun x => φ (m.form x)) = (experiment V short (fair k)).entropy - (experiment V short m).entropy := by
  have zero (x) : (fair k).form x = 0 := by simp [fair, Mixture.form, affine]
  simp only [experiment, mixed_div, zero]
  rw [← ex_φ_condEx _ _ fun r => m.abs_form_le (decision_mem_cube V short r)]
  refine Law.ex_congr (unif _) fun r => congrArg φ ?_
  simp only [Law.condEx, Mixture.form, affine, biasesGiven, Law.ex_div_const, Law.ex_add, Law.ex_const, Law.ex_sum,
    Law.ex_const_mul]

variable {ι : Type} [Coded ι] {V : ι → Verifier} (short : ∀ x, (V x).answerLength ≤ k)

theorem psample_experiment (hV : Verifier.IsEfficient V) (m : Mixture (Str k)) :
    PSample enc fun x => experiment (V x) (short x) m := by
  have coins := hV.coins.ptime
  have answer := hV.answerLength.ptime
  have asked : PTime (ext enc fun x => Str (V x).coins) fun p => question (V p.1) p.2 :=
    Efficient.call hV.ask (by ptime) (by ptime)
  have sum (s : Finset (Str k)) : PTime (ext enc fun x => Str (V x).coins) fun p =>
      ∑ a ∈ s, m.numerators.2 a * decision (V p.1) (reply (V p.1) (short p.1) a) p.2 := by
    induction s using Finset.induction_on with
    | empty => exact .const (0 : ℤ)
    | insert a s new ih =>
      have decided : PTime (ext enc fun x => Str (V x).coins) fun p => decision (V p.1) (reply (V p.1) (short p.1) a) p.2 := by
        unfold decision reply
        ptime [Efficient.call hV.accepts]
      simp only [sum_insert new]
      ptime
  have numerator : PTime (ext enc fun x => Str (V x).coins) fun p => mixed (V p.1) (short p.1) m p.2 := by
    specialize sum univ
    unfold mixed
    ptime
  have bit := psample_biasedBit numerator (.const m.exponent) fun p => by
    have le := (abs_le.1 (m.abs_form_le (decision_mem_cube (V p.1) (short p.1) p.2))).2
    rw [← mixed_div, div_le_one (by positivity)] at le
    exact_mod_cast le
  exact (PSample.unif (.cube coins)).bind (bit.map (f := fun p b => (b, question (V p.1) p.2)) (PTime.var.pair asked.weaken))

theorem pentropy_ex_φ_form (hV : Verifier.IsEfficient V) (m : Mixture (Str k)) :
    PEntropy enc fun x => (biases (V x) (short x)).ex fun θ => φ (m.form θ) :=
  .intro (psample_experiment short hV (fair k)) (psample_experiment short hV m) fun _ => ex_φ_form ..

end Game
end StatisticalDifference
