import EKEM.Costs.Test.Runs
import EKEM.Costs.Test.Embedding
import EKEM.ChosenCiphertexts.Test
import EKEM.Machine.Feasible

/-! # Step 6: the number of steps of the test

The test embeds a key (`Embedding`), generates the others (`Keys`), and runs the attacker `m` times (`Runs`). A key or a
query takes at most `T₀` steps (`Answers`, `Marks`, `Host`). -/

noncomputable section
namespace EKEM
open Complexity Test
set_option synthInstance.maxSize 2048

variable {A : Program Query} {c : Computer} {U T Q m : ℕ}

theorem Simulation.atLeastOnce_bounds (S : Simulation U) (i : Fin U) :
    0 ≤ atLeastOnce m (S.caught A T i) ∧ atLeastOnce m (S.caught A T i) ≤ 1 := by
  obtain ⟨nonneg, le⟩ : 0 ≤ S.caught A T i ∧ S.caught A T i ≤ 1 :=
    (A.caughtFrom_bounds (fun _ _ _ h => ⟨i, h⟩) ..).imp_right (·.trans_eq (Shared.Quantum.normSq_ket _))
  exact ⟨sub_nonneg.2 (pow_le_one₀ (by linarith) (by linarith)), sub_le_self _ (pow_nonneg (by linarith) _)⟩

theorem coin_mass_true (μ : Law Bool) : coin (μ.mass true) = μ := (μ.map_eq_coin id).symm

/-- Over three random oracles, the result of the runs is that of the test. -/
theorem Test.law_result {a : Advice U} {i : Fin U} {length : ∀ j, (a.seed j).length = 512} (e : Start a.pattern) :
    (((randomOracle maxQuery).iid (Fin 3)).bind fun O => (⟨O 0, O 1, O 2, e⟩ : Situation a i length).result A T m) =
      coin (if e.ok then a.acceptance A T m i e.first (source e.key) else 0) := by
  have mass (x : Situation a i length) :
      (x.result A T m).mass true = if x.ok then atLeastOnce m (x.fixed.sim.caught A T i) else 0 := by
    refine (ex_coin (x.fixed.sim.atLeastOnce_bounds i).1 (x.fixed.sim.atLeastOnce_bounds i).2 _).trans ?_
    cases x.ok <;> simp
  rw [← coin_mass_true (Law.bind _ _)]
  refine congrArg coin (((randomOracle maxQuery).iid (Fin 3)).ex_congr (fun _ => mass _) |>.trans ?_)
  cases ok : e.ok
  · refine (Law.ex_congr _ fun O => ite_eq_right fun all => ?_).trans (Law.ex_const _ 0)
    simpa [Situation.key, ok] using of_decide_eq_true all i
  · rw [ite_eq_left rfl, Law.iid, Law.pi_finCons, Law.pi_finCons, Law.pi_finCons, Law.pi_of_isEmpty _ Fin.elim0]
    refine (randomOracle _).ex_congr fun H => (randomOracle _).ex_congr fun f =>
      (randomOracle _).ex_congr fun fresh => ?_
    rw [Situation.simulation_eq (⟨H, f, fresh, e⟩ : Situation a i length) ok, apply_ite (Option.elim · _ _)]
    rfl

/-- The test, after a check that its four codes are self-dual. -/
def checkedTest (A : Program Query) (t m : ℕ) (i : Fin U) (X : Square) : Law Bool :=
  (randomAdvice U).bind fun a => coin ((checkedEmbed (a.seed i) X).elim 0 fun e =>
    a.acceptance A t m i e.first e.source)

theorem hybrid_bind_checkedTest (l : Fin 3) (i : Fin U) :
    (hybrid l).bind (checkedTest A T m i) = (hybrid l).bind (test A T m i) :=
  Law.ext' fun _ => (hybrid l).ex_congr_support fun X h => by
    simp only [checkedTest, test, checkedEmbed, ite_eq_left (isSelfDual_of_mem_hybrid h)]

/-- **Step 6.** The test is feasible, and classical if the attacker is. -/
theorem feasible_checkedTest (runs : c.Runs A) (fits : A.QueriesFit maxQuery) (few : U ≤ 2 ^ 32)
    (steps : A.CostsAtMost (fun _ => 1) T) (asked : A.CostsAtMost queries Q) (hm : 1 ≤ m) (i : Fin U) :
    Feasible c (checkedTest A T m i) (m * (T + Q * T₀) + U * T₀ + 2 ^ 58) := by
  refine Feasible.advice _ fun a ha => ?_
  have length (j) : (a.seed j).length = 512 := by
    simp only [randomAdvice, randomString, law, Law.mem_support_bind, Law.mem_support_map, Law.mem_support_pi] at ha
    obtain ⟨seed, each, _, -, _, -, _, -, rfl⟩ := ha
    obtain ⟨_, -, eq⟩ := each j
    exact (congrArg List.length eq).symm.trans List.length_ofFn
  have never (h : ∀ X e, checkedEmbed (a.seed i) X = some e → a.acceptance A T m i e.first e.source = 0) :
      Feasible c (fun X => coin ((checkedEmbed (a.seed i) X).elim 0 fun e => a.acceptance A T m i e.first e.source))
        (m * (T + Q * T₀) + U * T₀ + 2 ^ 58) := by
    refine ((Feasible.of_straight (.const false)).congr fun X => ?_).mono (le_trans (by add_up) (Nat.le_add_left _ _))
    rw [← coin_zero]
    cases eq : checkedEmbed (a.seed i) X
    exacts [rfl, congrArg coin (h X _ eq).symm]
  obtain rfl | hQ := Q.eq_zero_or_pos
  · refine never fun X e _ => ?_
    have zero (o : Option (Simulation U)) : o.elim (0 : ℝ) (fun _ => 0) = 0 := by cases o <;> rfl
    simp [Advice.acceptance, atLeastOnce, Simulation.caught, Program.caught, A.caughtFrom_of_no_queries asked, zero]
  obtain ⟨g, hg, embeds⟩ := straight_embed (length i)
  obtain empty | ⟨⟨spare⟩⟩ := isEmpty_or_nonempty (FirstCode × Key)
  · refine never fun X e eq => ?_
    obtain ⟨v, -⟩ := Option.map_eq_some_iff.1 ((embeds X).trans eq)
    exact empty.elim v
  have planted := ((straight_plant a.pattern).comp (.free fun p : FirstCode × Key => p.1)).pair (.free Prod.snd)
  have start := Start.straight (pattern := a.pattern)
    (fun o : Option (FirstCode × Key) => ⟨o.isSome, (o.getD spare).1, (o.getD spare).2⟩)
    (((Straight.free fun o => o.isSome).pair (planted.comp (straight_getD spare))).congr fun _ => rfl)
  have results : Oracular c _ (m * (T + Q * T₀) + U * T₀ + 2 ^ 40) := ⟨Fin 3, inferInstance,
    fun O e => (⟨O 0, O 1, O 2, e⟩ : Situation a i length).result A T m,
    le_trans (by simp) (Nat.le_add_left (2 ^ 40) _), fun e => (law_result e).symm,
    fun name short => Situation.samples_result runs fits few steps asked hQ hm ⟨spare.2.1⟩ short⟩
  refine ((results.feasible.comp (.of_straight (start.comp hg))).congr fun X => ?_).mono ?_
  · rw [← embeds X]
    cases g X <;> rfl
  · rw [Nat.add_left_comm]
    exact Nat.add_le_add_left (by add_up [len_subtype, len_publicKey] using [len_start]) _

end EKEM
