import QuantumOracleQueries.RandomOracle.Machines
import Shared.Cryptography.EfficientIndependence

/-!
# A random oracle does not help a probabilistic machine with a fixed problem

This is the argument of Bennett and Gill. If one machine solves the problem for a set of oracles that is not null, then it does
so with probability 90% once finitely many answers are fixed. A machine without an oracle can hardwire these and sample the rest.
It samples a function of limited independence, which saves it from remembering its answers.
-/

noncomputable section
namespace QuantumOracleQueries
open Complexity Cryptography

/-- A machine with `k` queries, each of which reads one entry of a table, cannot tell a `k`-wise uniform table from a random
one. -/
theorem run_of_kWiseUniform {In Q X Y : Type} [Finite X] [Finite Y] [Nonempty Y] (M : OracleAlgorithm In Q Bool Bool) (x : In)
    (entry : Q → X) (decode : Q → Y → Bool) {μ : Law (X → Y)} (h : μ.KWiseUniform (M.rounds x)) :
    (μ.map fun t => M.run (fun q => decode q (t (entry q))) x) =
      law fun t : X → Y => M.run (fun q => decode q (t (entry q))) x := by
  have tree (k : ℕ) :
      ∃ D : QueryAlg X Y (List Bool), D.AtMost k ∧ ∀ t, D.run t = M.answers (fun q => decode q (t (entry q))) x k := by
    induction k with
    | zero => exact ⟨.ret [], by simp, fun _ => rfl⟩
    | succ k ih =>
      obtain ⟨D, few, run⟩ := ih
      exact ⟨D.bind fun l => .ask (entry (M.query x l)) fun y => .ret (l ++ [decode (M.query x l) y]),
        few.bind (by simp), by simp [run, OracleAlgorithm.answers]⟩
  obtain ⟨D, few, run⟩ := tree (M.rounds x)
  have same := sub_eq_zero.1 (abs_nonpos_iff.1 (queryIndist_of_kWiseUniform h (D.map (M.output x)) (few.map _)))
  simp only [QueryAlg.run_map, run] at same
  rw [law, Law.map_eq_coin, Law.map_eq_coin]
  exact congrArg coin same

section
variable (fixed : Finset (List Bool)) (value : List Bool → Bool)

/-- The oracle whose answers are given by `value` on the strings in `fixed`, and by a table elsewhere. -/
def fill {L : ℕ} (table : ShortString L → Bool) : List Bool → Bool :=
  oracleOfTable fun w => if w.1 ∈ fixed then value w.1 else table w

/-- The output of an oracle machine, for a random oracle with finitely many fixed answers, can be sampled in polynomial time. -/
theorem psample_run_fill {α In : Type} [Coded In] {e : α → Tree} {M : OracleAlgorithm In (List Bool) Bool Bool}
    {x : α → In} {L : α → ℕ} (hM : M.IsPolyTime) (hx : PTime e x) (hL : PTime e L) :
    PSample e fun a => law fun table : ShortString (L a) → Bool => M.run (fill fixed value table) (x a) := by
  obtain ⟨s, hash, hs, hhash, uniform⟩ := exists_ptime_kWiseUniform (Q := fun a => ShortString (L a))
    ((Bounded.const Bool).list hL.pbound) (hM.rounds.ptime.pull x hx) (.const 1)
  -- The fixed answers are hardwired as two finite sets of strings.
  obtain ⟨members, hardwired⟩ : ∃ members : Finset (List Bool),
      ∀ w b, (if w ∈ fixed then value w else b) = if w ∈ fixed then decide (w ∈ members) else b :=
    ⟨fixed.filter (value ·), fun w b => by by_cases h : w ∈ fixed <;> simp [h]⟩
  have run : PTime (ext e fun a => Str (s a)) fun p => M.run (fill fixed value fun w => F2.toBool (hash p.1 p.2 w 0)) (x p.1) :=
    (hM.oTime hx.weaken).ptime (by simp only [fill, oracleOfTable, hardwired]; ptime)
  refine (PSample.law (f := fun a seed => M.run (fill fixed value fun w => F2.toBool (hash a seed w 0)) (x a)) (by ptime)
    run).congr fun a => ?_
  let bits : (ShortString (L a) → Str 1) ≃ (ShortString (L a) → Bool) :=
    ⟨fun t w => F2.toBool (t w 0), fun t w _ => F2.ofBool (t w),
      fun t => by ext w i; simp [Subsingleton.elim i 0], fun _ => by simp⟩
  exact (law_equiv bits _).symm.trans (run_of_kWiseUniform M (x a) (cutOff (L a))
    (fun w (y : Str 1) => if w.take (L a) ∈ fixed then value (w.take (L a)) else F2.toBool (y 0)) (uniform a)).symm

/-- So a machine without an oracle can accept with the average probability over these oracles. -/
theorem RandomizedMachine.acceptsWithCoins_average (M : RandomizedMachine) {L : List Bool → ℕ} (hL : PTime enc L) :
    AcceptsWithCoins P fun x => (unif (ShortString (L x) → Bool)).ex fun table => M.acceptance (fill fixed value table) x := by
  have hcoins := M.coins_polyTime.ptime
  have draw := PSample.bind (e := enc) (μ := fun x => unif (Str (M.coins x)))
    (f := fun x r => law fun table : ShortString (L x) → Bool =>
      M.test.run (fill fixed value table) (x, .ofFn fun i => F2.toBool (r i)))
    (by ptime) (psample_run_fill fixed value M.test_polyTime (by ptime) (by ptime))
  refine (AcceptsWithCoins.of_sample (test := fun _ b => b = true) draw (pIn_P.2 (by ptime))).congr fun x => ?_
  simp only [acceptance, coinProb_eq_pr_str]
  exact Law.ex_comm ..

end

/-- Error 1/3 for 90% of the oracles is error at most 1/3 + 1/10 ≤ 4/9 on average. -/
theorem errsAtMost_ex {Ω : Type} {μ : Law Ω} {A : Problem} {x : List Bool} {p : Ω → ℝ} (nonneg : ∀ ω, 0 ≤ p ω)
    (le_one : ∀ ω, p ω ≤ 1) (most : 9 / 10 ≤ μ.pr fun ω => ErrsAtMost A (1 / 3) x (p ω)) : ErrsAtMost A (4 / 9) x (μ.ex p) := by
  have average {error : Ω → ℝ} (le_one : ∀ ω, error ω ≤ 1) (small : ∀ ω, ErrsAtMost A (1 / 3) x (p ω) → error ω ≤ 1 / 3) :
      μ.ex error ≤ 4 / 9 := by
    have := μ.ex_le_add_pr (bad := fun ω => ¬ErrsAtMost A (1 / 3) x (p ω)) (by norm_num) le_one fun ω h => small ω (not_not.1 h)
    rw [Law.pr_not] at this
    linarith
  refine ⟨fun yes => ?_, fun no => average le_one fun _ h => h.2 no⟩
  have := average (error := fun ω => 1 - p ω) (fun ω => by linarith [nonneg ω]) fun ω h => by linarith [h.1 yes]
  rw [Law.ex_sub, Law.ex_const] at this
  linarith

/-- **For almost every oracle, a given machine fails to solve a problem that is not in `PromiseBPP`.** -/
theorem RandomizedMachine.almostSurely_fails (M : RandomizedMachine) {A : Problem} (hard : A ∉ PromiseBPP) :
    ∀ᵐ O ∂randomLanguage, ¬∀ x, ErrsAtMost A (1 / 3) x (M.acceptance O.boolIndicator x) := by
  obtain ⟨L, hL, within⟩ := M.exists_staysWithin
  refine almostSurely_not_of_sparse (event := fun oracle => ∀ x, ErrsAtMost A (1 / 3) x (M.acceptance oracle x)) (p := 9 / 10)
    (by unfold ErrsAtMost; fun_prop) (by norm_num) fun fixed value => ?_
  -- Sampling the rest of the oracle does not solve `A`. So on some input the machine is right for at most 90% of the samples.
  obtain ⟨x, often_wrong⟩ : ∃ x, ((unif (ShortString (L x) → Bool)).pr fun table =>
      ErrsAtMost A (1 / 3) x (M.acceptance (fill fixed value table) x)) ≤ 9 / 10 := by
    by_contra! mostly_right
    exact hard (PromiseProblem.inBPP_iff.2 ((M.acceptsWithCoins_average fixed value hL).inBP 0 fun x _ =>
      errsAtMost_ex (fun _ => coinProb_nonneg) (fun _ => coinProb_le_one) (mostly_right x).le))
  rw [← randomLanguage_table Subtype.val_injective] at often_wrong
  exact often_wrong.trans' (MeasureTheory.measureReal_mono fun O solves =>
    (within.acceptance_eq (fixed.piecewise value O.boolIndicator) x).substr (p := ErrsAtMost A (1 / 3) x) (solves x))

end QuantumOracleQueries
