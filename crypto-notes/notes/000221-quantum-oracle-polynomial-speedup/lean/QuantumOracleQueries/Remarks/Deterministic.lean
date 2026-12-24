import QuantumOracleQueries.RandomOracle
import QuantumOracleQueries.Statements.Remarks

/-!
# BQP against P relative to a random oracle

Bennett and Gill observed that a machine with a random oracle needs no coins. It can read them off the oracle, at strings that
are longer than its queries. If its error is exponentially small, then by the Borel–Cantelli lemma these coins mislead it on
only finitely many inputs. So Corollary 8.1 holds with `P` in place of `BPP`.
-/

noncomputable section
namespace QuantumOracleQueries
open Complexity

/-- `m` coins, which are the oracle's answers to strings of more than `L` zeros. -/
def coinsFrom (oracle : List Bool → Bool) (L m : ℕ) : List Bool :=
  List.ofFn fun j : Fin m => oracle (List.replicate (L + 1 + j) false)

/-- The coins `r` give the test an outcome that has probability at most `δ`. -/
def Unlucky (m : ℕ) (δ : ℝ) (test : List Bool → Bool) (r : List Bool) : Prop := coinProb m (test · = test r) ≤ δ

/-- There are two outcomes, so coins are unlucky with probability at most `2 δ`. -/
theorem coinProb_unlucky (m : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (test : List Bool → Bool) : coinProb m (Unlucky m δ test) ≤ 2 * δ := by
  have outcome (b : Bool) : coinProb m (fun r => test r = b ∧ coinProb m (test · = b) ≤ δ) ≤ δ := by
    by_cases rare : coinProb m (test · = b) ≤ δ
    · exact (coinProb_mono fun _ _ h => h.1).trans rare
    · exact (coinProb_eq_zero fun _ h => rare h.2).trans_le hδ
  refine le_trans (coinProb_mono fun r _ unlucky => ?_)
    (coinProb_or_le.trans ((add_le_add (outcome false) (outcome true)).trans_eq (two_mul δ).symm))
  unfold Unlucky at unlucky
  cases h : test r <;> simpa [h] using unlucky

namespace RandomizedMachine
variable {M : RandomizedMachine} {L : List Bool → ℕ}

/-- Coins from beyond the machine's reach are independent of its oracle, so they are rarely unlucky. -/
theorem StaysWithin.rarely_unlucky (within : M.StaysWithin L) (x : List Bool) {δ : ℝ} (hδ : 0 ≤ δ) :
    randomLanguage.real {O | Unlucky (M.coins x) δ (fun r => M.test.run O.boolIndicator (x, r))
      (coinsFrom O.boolIndicator (L x) (M.coins x))} ≤ 2 * δ := by
  have distinct : Function.Injective
      (Sum.elim Subtype.val (fun j => List.replicate (L x + 1 + j) false) : ShortString (L x) ⊕ Fin (M.coins x) → List Bool) :=
    Subtype.val_injective.sumElim (fun i j same => Fin.ext (by simpa using congrArg List.length same))
      fun w j same => by have := w.2; rw [same, List.length_replicate] at this; omega
  refine le_trans ?_ ((randomLanguage_table distinct fun t =>
    Unlucky (M.coins x) δ (fun r => M.test.run (oracleOfTable (t ∘ .inl)) (x, r)) (List.ofFn (t ∘ .inr))).trans_le ?_)
  · refine MeasureTheory.measureReal_mono fun O (unlucky : Unlucky ..) => unlucky.trans' (coinProb_mono fun r hr same => ?_)
    exact (within _ x r hr).symm.trans (same.trans (within O.boolIndicator x _ List.length_ofFn))
  · rw [unif_fun, Law.iid, Law.pi_sumElim, Law.pr_bind]
    refine Law.ex_le_const _ fun table => ?_
    have := coinProb_unlucky (M.coins x) hδ fun r => M.test.run (oracleOfTable table) (x, r)
    rwa [coinProb_eq_pr, unif_fun] at this

/-- For almost every oracle, what a given machine solves with exponentially small error can be solved without coins. -/
theorem almostSurely_derandomized (M : RandomizedMachine) : ∀ᵐ O ∂randomLanguage, ∀ A : Problem,
    (∀ x, ErrsAtMost A (1 / 2 ^ (2 * x.length + 1)) x (M.acceptance O.boolIndicator x)) → A.SeparatedIn (PWith {O}) := by
  obtain ⟨L, hL, within⟩ := M.exists_staysWithin
  have rare (x : List Bool) := (within.rarely_unlucky x (δ := 1 / 2 ^ (2 * x.length + 1)) (by positivity)).trans_eq
    (c := 1 / 4 ^ x.length) (by rw [pow_succ, pow_mul]; norm_num; ring)
  refine (almostSurely_long_inputs rare).mono fun O ⟨N, lucky⟩ A solves => ?_
  have coins : OTime enc (fun x => coinsFrom O.boolIndicator (L x) (M.coins x)) fun _ => O.boolIndicator :=
    (OTime.map (f := fun x (j : Fin (M.coins x)) => O.boolIndicator (List.replicate (L x + 1 + j) false))
      M.coins_polyTime.ptime.finRange (OTime.ask (O := fun _ => O.boolIndicator) (by ptime))).congr fun _ => List.ofFn_eq_map
  have guess := pIn_of_oTime (coins.bind (fun x r => M.test.run O.boolIndicator (x, r)) (M.test_polyTime.oTime (by ptime)))
  refine ⟨_, pIn_hardwire guess .self N A.yes, fun x yes => ?_, fun x no => ?_⟩ <;> split_ifs with short
  · exact yes
  · by_contra rejects
    refine lucky x (not_lt.1 short) ?_
    simp only [Unlucky, Bool.eq_false_iff.2 rejects, ← Bool.not_eq_true, coinProb_not]
    exact sub_le_comm.1 ((solves x).1 yes)
  · exact fun yes => A.disjoint x yes no
  · refine fun accepts => lucky x (not_lt.1 short) ?_
    simp only [Unlucky, accepts]
    exact (solves x).2 no

end RandomizedMachine

/-- **Bennett and Gill:** `BPP = P` relative to almost every oracle. -/
theorem almostSurely_bpp_eq_p : ∀ᵐ O ∂randomLanguage, ∀ L : Lang, .ofSet L ∈ PromiseBPPWith O ↔ L ∈ PWith {O} := by
  refine (MeasureTheory.ae_all_iff.2 RandomizedMachine.almostSurely_derandomized).mono fun O derandomized L => ?_
  rw [mem_iff_pIn (C := PWith {O}), ← PromiseProblem.separatedIn_ofSet]
  refine ⟨fun h => ?_, fun h => mem_promiseBPPWith.2 h.inBP⟩
  obtain ⟨M, solves⟩ := exists_randomizedMachine h (t := fun x => 2 * x.length + 1) (by ptime)
  exact derandomized M _ solves

/-- **A random oracle separates `BQP` from `P` only if `PromiseBQP ⊈ PromiseBPP`.** -/
theorem random_oracle_collapse_to_p : RandomOracleCollapseToP := fun collapse =>
  ((random_oracle_collapse collapse).and almostSurely_bpp_eq_p).mono fun O ⟨simulated, derandomized⟩ => Set.ext fun L =>
    ⟨fun h => (derandomized L).1 (simulated h), fun h => promiseBPPWith_subset_promiseBQPWith O ((derandomized L).2 h)⟩

end QuantumOracleQueries
