import QuantumOracleQueries.Background.QuantumSampling
import QuantumOracleQueries.Definitions.Classes
import Shared.Complexity.Classes.Amplification
import Shared.Complexity.Classes.OracleCalculus
import Shared.Cryptography.Approximate.Permutations
import Shared.Probability.Concentration.Hoeffding

/-!
# Estimating the probabilities of a quantum computer, if `PromiseBQP ⊆ PromiseBPP`

This is the end of Step 1 in the proof of Theorem 6.1(b). By repeated runs, a quantum computer tells whether a probability is at
least `(j + 1) / q` or at most `j / q`. If `PromiseBQP ⊆ PromiseBPP`, so does a classical computer. At most one `j` violates the
promise, so the answer for a random `j` is a bit with nearly the right probability.
-/

noncomputable section
namespace QuantumOracleQueries
open Finset Matrix Complexity Cryptography Shared.Quantum

namespace Estimation

/-- Except with probability `δ`, the random bit `answer` is `true` if `yes` holds and `false` if `no` holds. -/
structure Decides (answer : Law Bool) (δ : ℝ) (yes no : Prop) : Prop where
  accepts : yes → 1 - δ ≤ answer.pr (· = true)
  rejects : no → answer.pr (· = true) ≤ δ

/-- Such an answer is rarely wrong. -/
theorem Decides.pr_wrong_le {answer : Law Bool} {δ : ℝ} {yes no : Prop} (h : Decides answer δ yes no) (hδ : 0 ≤ δ) :
    (answer.pr fun b => ¬((yes → b = true) ∧ (no → ¬b = true))) ≤ δ * 2 := by
  have missed : (answer.pr fun b => yes ∧ ¬b = true) ≤ δ := by
    by_cases promise : yes
    · simp only [promise, true_and, Law.pr_not]; linarith [h.accepts promise]
    · simpa [promise]
  have false_alarm : (answer.pr fun b => no ∧ b = true) ≤ δ := by
    by_cases promise : no
    · simpa only [promise, true_and] using h.rejects promise
    · simpa [promise]
  exact (answer.pr_le_add fun _ => by tauto).trans ((add_le_add missed false_alarm).trans_eq (mul_two δ).symm)

/-! ## Repetition -/

/-- Draw `2 q² t` bits from `μ`, and say whether the fraction of ones is at least `(j + 1/2) / q`. -/
def vote (μ : Law Bool) (j q t : ℕ) : Law Bool :=
  (μ.iid (Fin (2 * q ^ 2 * t))).map fun bits => decide ((2 * j + 1) * q * t ≤ #{i | bits i = true})

/-- By Hoeffding's inequality, the vote tells a probability of at least `(j + 1) / q` from one of at most `j / q`. -/
theorem vote_decides (μ : Law Bool) (j : ℕ) {q : ℕ} (hq : 0 < q) (t : ℕ) :
    Decides (vote μ j q t) (1 / 2 ^ t) ((j + 1) / q ≤ μ.pr (· = true)) (μ.pr (· = true) ≤ j / q) := by
  have hq' : (0 : ℝ) < q := Nat.cast_pos.2 hq
  have gap : (0 : ℝ) ≤ 1 / (2 * q) := by positivity
  have samples : (#(univ : Finset (Fin (2 * q ^ 2 * t))) : ℝ) = 2 * q ^ 2 * t := by simp
  have tail : Real.exp (-(2 * (2 * q ^ 2 * t) * (1 / (2 * q)) ^ 2)) ≤ 1 / 2 ^ t := by
    rw [show (2 * (2 * q ^ 2 * t) * (1 / (2 * q)) ^ 2 : ℝ) = t * 1 by field_simp, Real.exp_neg, Real.exp_nat_mul, ← one_div]
    gcongr
    exact Real.exp_one_gt_two.le
  refine ⟨fun high => ?_, fun low => ?_⟩
  · have rare := Law.hoeffding_count_lower (fun _ : Fin (2 * q ^ 2 * t) => μ) univ (fun _ b => b = true) (fun _ _ => high) gap
    rw [samples, show (2 * q ^ 2 * t * ((j + 1) / q - 1 / (2 * q)) : ℝ) = ((2 * j + 1) * q * t : ℕ) by
      push_cast; field_simp; ring] at rare
    rw [sub_le_comm, ← Law.pr_not, vote, Law.pr_map]
    exact (Law.pr_mono _ fun _ h => Nat.cast_le.2 (not_le.1 fun le => h (decide_eq_true le)).le).trans (rare.trans tail)
  · have rare := Law.hoeffding_count_upper (fun _ : Fin (2 * q ^ 2 * t) => μ) univ (fun _ b => b = true) (fun _ _ => low) gap
    rw [samples, show (2 * q ^ 2 * t * (j / q + 1 / (2 * q)) : ℝ) = ((2 * j + 1) * q * t : ℕ) by
      push_cast; field_simp] at rare
    rw [vote, Law.pr_map]
    exact (Law.pr_mono _ fun _ h => Nat.cast_le.2 (of_decide_eq_true h)).trans (rare.trans tail)

/-- If answer number `j` compares `x` with `j` and `j + 1`, then about `x` of the answers are positive. -/
theorem count_positive_answers {answer : ℕ → Law Bool} {x δ : ℝ} (hx : 0 ≤ x) (hδ : 0 ≤ δ)
    (h : ∀ j : ℕ, Decides (answer j) δ (j + 1 ≤ x) (x ≤ j)) (q : ℕ) :
    ∑ j ∈ range q, (answer j).pr (· = true) ∈ Set.Icc (min (x - 1) q - q * δ) (min (x + 1) q + q * δ) := by
  induction q with
  | zero => exact ⟨by simp, by simp; linarith⟩
  | succ q ih =>
    obtain ⟨lower, upper⟩ := ih
    rw [sum_range_succ, Nat.cast_succ]
    constructor
    · by_cases below : q + 1 ≤ x
      · rw [min_eq_right (by linarith)] at lower
        linarith [(h q).accepts below, min_le_right (x - 1) (q + 1)]
      · rw [min_eq_left (by linarith)] at lower
        linarith [(answer q).pr_nonneg (· = true), min_le_left (x - 1) (q + 1)]
    · by_cases above : x ≤ q
      · linarith [(h q).rejects above, min_le_min (le_refl (x + 1)) (show (q : ℝ) ≤ q + 1 by linarith)]
      · rw [min_eq_right (by linarith)]
        linarith [(answer q).pr_le_one (· = true), min_le_right (x + 1) q]

/-- So the answer for a random threshold is `true` with nearly the probability that was tested. -/
theorem close_random_answer {answer : ℕ → Law Bool} {μ : Law Bool} {q : ℕ} [NeZero q] {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ j : ℕ, Decides (answer j) δ ((j + 1) / q ≤ μ.pr (· = true)) (μ.pr (· = true) ≤ j / q)) :
    Close (1 / q + δ) ((unif (Fin q)).bind fun j => answer j) μ := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.2 (NeZero.pos q)
  have le_q : μ.pr (· = true) * q ≤ q := mul_le_of_le_one_left hq.le (μ.pr_le_one _)
  obtain ⟨lower, upper⟩ := count_positive_answers (answer := answer) (mul_nonneg (μ.pr_nonneg (· = true)) hq.le) hδ
    (fun j => ⟨fun yes => (h j).accepts ((div_le_iff₀ hq).2 yes), fun no => (h j).rejects ((le_div_iff₀ hq).2 no)⟩) q
  have near : |((unif (Fin q)).bind fun j => answer j).pr (· = true) - μ.pr (· = true)| ≤ 1 / q + δ := by
    rw [Law.pr_bind, ex_unif, Fin.sum_univ_eq_sum_range fun j => (answer j).pr (· = true), Fintype.card_fin,
      div_sub' hq.ne', abs_div, abs_of_pos hq, div_le_iff₀ hq, add_mul, one_div_mul_cancel hq.ne', abs_le]
    rw [min_eq_left (by linarith)] at lower
    constructor <;> linarith [min_le_left (μ.pr (· = true) * q + 1) q]
  have other (ν : Law Bool) : ν.pr (· = false) = 1 - ν.pr (· = true) := (ν.pr_congr (by simp)).trans (ν.pr_not _)
  refine close_of_sum_abs ?_
  rw [Fintype.sum_bool, other, other, sub_sub_sub_cancel_left, abs_sub_comm (μ.pr _)]
  linarith

end Estimation

/-! ## Replacing the quantum computer -/

open Estimation

variable {α : Type} {e : α → Tree} {μ : α → Law Bool}

/-- A quantum algorithm for coded inputs can be extended to all bit strings. -/
theorem QSample.exists_program_on_strings (h : QSample e μ) : ∃ P : QProgram Empty (List Bool) fun _ => Bool,
    P.IsPolyTime ∧ ∀ a E, P.prob Empty.elim (encode (e a)) E = (μ a).pr E := by
  obtain ⟨P, hqubits, hcode, houtput, correct⟩ := h
  have empty : Recognized (enc : Tree → Tree) fun _ => Empty := .of_listed (.const Empty)
  obtain ⟨qubits, hqubits, same_qubits⟩ := hqubits.exists_on_trees 0
  obtain ⟨code, hcode, same_code⟩ := hcode.exists_on_trees [] (.list ((Recognized.nat.sum empty).prod (.list .nat)))
  obtain ⟨output, houtput, same_output⟩ := houtput.exists_on_trees false
  obtain ⟨read, hread, read_encode⟩ : ∃ read : List Bool → Tree, PTime enc read ∧ ∀ t, read (encode t) = t :=
    ⟨fun x => (ofPrefix Tree x).getD .nil, by ptime, by simp⟩
  refine ⟨⟨fun x => qubits (read x), fun x => code (read x), fun x z => output (enc (read x, z))⟩,
    ⟨(hqubits.pull read hread).polyTime, (hcode.pull read hread).polyTime,
      (houtput.pull _ ((hread.pull _ PTime.self.fst).pair PTime.self.snd)).polyTime⟩, fun a E => ?_⟩
  have same {P' : QProgram Empty (List Bool) fun _ => Bool} {x : List Bool} (qubits : P'.qubits x = P.qubits a)
      (code : P'.code x = P.code a) (output : P'.output x = P.output a) : P'.prob Empty.elim x E = (μ a).pr E := by
    rw [correct, QProgram.prob, QProgram.prob, qubits, code, output]
  refine same ?_ ?_ ?_ <;> simp only [read_encode]
  exacts [same_qubits a, same_code a, funext fun z => same_output ⟨a, z⟩]

/-- If `PromiseBQP ⊆ PromiseBPP`, a classical computer tells whether a quantum one accepts with probability at least 2/3 or at
most 1/3. This is the only place where that hypothesis is applied. -/
theorem QSample.exists_classical_test (collapse : PromiseBQP ⊆ PromiseBPP) (h : QSample e μ) :
    ∃ test : α → Law Bool, PSample e test ∧
      ∀ a, Decides (test a) (1 / 3) (2 / 3 ≤ (μ a).pr (· = true)) ((μ a).pr (· = true) ≤ 1 / 3) := by
  classical
  obtain ⟨P, hP, same⟩ := h.exists_program_on_strings
  let problem : Problem := ⟨{x | 2 / 3 ≤ P.prob Empty.elim x (· = true)}, {x | P.prob Empty.elim x (· = true) ≤ 1 / 3},
    fun _ yes no => absurd (le_trans (α := ℝ) yes no) (by norm_num)⟩
  obtain ⟨V, c, hV, yes, no⟩ : problem ∈ PromiseBPP := collapse ⟨P, hP, fun _ h => h, fun _ h => h⟩
  have input : PTime e fun a => encode (e a) := PTime.encode PTree.self
  have bit : PSample e fun _ => unif Bool :=
    (PSample.law (f := fun _ (b : F2) => decide (b = 1)) (by ptime) (by ptime)).congr fun _ => (law_bijective (by decide)).symm
  refine ⟨_, (bit.iid (.fin (input.codeLength.poly c))).map (f := fun a r => decide ((encode (e a), List.ofFn r) ∈ V))
    (.decide (hV.call (by ptime))), fun a => ?_⟩
  rw [← same, ← unif_fun]
  constructor <;> intro promise <;> simp only [Law.pr_map, decide_eq_true_eq]
  · exact le_trans (by norm_num) ((yes _ promise).trans_eq (coinProb_eq_pr _ _))
  · exact (coinProb_eq_pr _ _).ge.trans (no _ promise)

/-- **The threshold test.** If `PromiseBQP ⊆ PromiseBPP`, a classical computer tells whether a quantum one accepts with
probability at least `(j + 1) / q` or at most `j / q`, with exponentially small error. -/
theorem QApprox.exists_threshold_test (collapse : PromiseBQP ⊆ PromiseBPP) (h : QApprox e μ) {j q t : α → ℕ} (hj : PTime e j)
    (hq : PTime e q) (ht : PTime e t) :
    ∃ test : α → Law Bool, PSample e test ∧ ∀ a, 0 < q a →
      Decides (test a) (1 / 2 ^ t a) ((j a + 1) / q a ≤ (μ a).pr (· = true)) ((μ a).pr (· = true) ≤ j a / q a) := by
  -- The quantum computer votes to open a constant gap. The classical one imitates it, and votes again to lower the error.
  have repeated : QApprox e fun a => vote (μ a) (j a) (q a) 2 := (h.iid (by ptime)).map (by ptime)
  obtain ⟨quantum, hquantum, close⟩ := repeated.exists_sample (.const 11)
  obtain ⟨test, htest, agrees⟩ := hquantum.exists_classical_test collapse
  refine ⟨fun a => vote (test a) 1 3 (t a), (htest.iid (by ptime)).map (by ptime), fun a pos => ?_⟩
  have first := vote_decides (μ a) (j a) pos 2
  have last := vote_decides (test a) 1 (q := 3) (by norm_num) (t a)
  have near := abs_le.1 (close a (· = true))
  push_cast at near last
  exact ⟨fun yes => last.accepts (by linarith [(agrees a).accepts (by linarith [first.accepts yes])]),
    fun no => last.rejects ((agrees a).rejects (by linarith [first.rejects no]))⟩

/-- **If `PromiseBQP ⊆ PromiseBPP`, a classical computer can sample any bit that a quantum one can,** to any inverse polynomial
precision. -/
theorem QApprox.exists_classical_bit (collapse : PromiseBQP ⊆ PromiseBPP) (h : QApprox e μ) {D : α → ℕ} (hD : PTime e D) :
    ∃ ν : α → Law Bool, PSample e ν ∧ ∀ a, Close (1 / (D a + 1)) (ν a) (μ a) := by
  -- A third of the error each for the spacing of the thresholds, the test, and the choice of a threshold with fair coins.
  obtain ⟨test, htest, decides⟩ := (h.pull (e' := ext e fun _ => ℕ) _ ptree_ext).exists_threshold_test collapse
    (q := fun p => 3 * D p.1 + 3) (t := fun p => 3 * D p.1 + 3) .var (by ptime) (by ptime)
  have random : PApprox e fun a => (unif (Fin (3 * D a + 2 + 1))).bind fun j => test ⟨a, j⟩ :=
    (PApprox.unif (.fin (by ptime))).bind (PSample.approx htest⟪fun p => ⟨p.1, p.2.val⟩⟫)
  obtain ⟨ν, hν, close⟩ := random.exists_sample (k := fun a => 3 * D a + 3) (by ptime)
  refine ⟨ν, hν, fun a => ((close a).trans (close_random_answer (answer := fun j => test ⟨a, j⟩) (δ := 1 / 2 ^ (3 * D a + 3))
    (by positivity) fun j => decides ⟨a, j⟩ (Nat.succ_pos _))).mono ?_⟩
  have small : (1 / 2 ^ (3 * D a + 3) : ℝ) ≤ 1 / (3 * D a + 2 + 1 : ℕ) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.lt_two_pow_self.le)
  have third : (1 / (D a + 1) : ℝ) = 3 * (1 / (3 * D a + 2 + 1 : ℕ)) := by push_cast; field_simp; ring
  linarith

end QuantumOracleQueries
