import RangeAvoidance.HardLanguage
import RangeAvoidance.Oracles.Outputs
import RangeAvoidance.Smart

/-!
# Relative to the oracle of Proposition 5.2, smart access does not solve range avoidance

A smart solution would give a hard language, as in Corollary 1.2, that is decided with smart access.
-/

noncomputable section

namespace RangeAvoidance

open Complexity Filter

/-- A run whose questions satisfy the promise is the same with every consistent oracle. -/
theorem answers_eq_of_smart {X Q Y : Type} {P : PromiseProblem Q} {M : OracleAlgorithm X Q Bool Y} {O O' : Q → Bool} {x : X}
    (hO : P.SolvedBy O) (hO' : P.SolvedBy O') (smart : ∀ k < M.rounds x, M.query x (M.answers O x k) ∈ P.yes ∪ P.no)
    {k : ℕ} (hk : k ≤ M.rounds x) : M.answers O' x k = M.answers O x k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [OracleAlgorithm.answers, OracleAlgorithm.answers, ih (by omega)]
    rcases smart k hk with yes | no
    · rw [hO.1 _ yes, hO'.1 _ yes]
    · rw [hO.2 _ no, hO'.2 _ no]

/-- **Section 5.2, for machines.** -/
theorem no_smart_machine : NoSmartMachine := by
  obtain ⟨A, small⟩ := Smart.exists_oracle_small_circuits (j := 0) (advice := fun _ => 0) fun _ _ => Nat.zero_le _
  refine ⟨A, fun M hM => by_contra fun good => ?_⟩
  simp only [not_exists, not_forall, not_and, not_not, exists_prop] at good
  choose O hO misses smart using good
  obtain ⟨C, hC, run⟩ := (evaluates_truthTable A (e := (enc : ℕ × ℕ → Tree)) (m := Prod.fst) (n := Prod.snd)
    (by ptime) (by ptime)).exists_instance (A := fun _ => A)
  let G (m n : ℕ) : OracleInstance := ⟨n - 1, C (m, n)⟩
  -- This machine reads one entry of the truth table that `M` names.
  let M' : OracleAlgorithm (List Bool × List Bool × ℕ) OracleVerifier Bool Bool :=
    ⟨fun p => M.rounds (G p.1.length p.2.2), fun p => M.query (G p.1.length p.2.2),
      fun p l => entry p.1 p.2.2 (M.output (G p.1.length p.2.2) l)⟩
  have hM' : M'.IsPolyTime := by
    have input : PTree enc fun p : List Bool × List Bool × ℕ => enc (G p.1.length p.2.2) :=
      hC.pull (fun p : List Bool × List Bool × ℕ => (p.1.length, p.2.2)) (show PTime enc _ by ptime)
    have args : PTree (ext (enc : List Bool × List Bool × ℕ → Tree) fun _ => List Bool) fun p =>
        ext (enc : OracleInstance → Tree) (fun _ => List Bool) ⟨G p.1.1.length p.1.2.2, p.2⟩ :=
      (input.pull Sigma.fst ptree_ext).node PTime.var
    refine isPolyTime_of_ptime (hM.rounds.ptime.pull _ input) ((ptime_query hM).pull _ args) ?_
    exact (show PTime (ext (ext (enc : List Bool × List Bool × ℕ → Tree) fun _ => List Bool) fun _ => List F2)
      fun p => entry p.1.1.1 p.1.1.2.2 p.2 by unfold entry; ptime).subst
        (f := fun (p : Σ _ : List Bool × List Bool × ℕ, List Bool) y => entry p.1.1 p.1.2.2 y) ((ptime_output hM).pull _ args)
  have same (O' p k) : M'.answers O' p k = M.answers O' (G p.1.length p.2.2) k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [OracleAlgorithm.answers, OracleAlgorithm.answers, ih]
  let y (m : ℕ) := M.run (O (G m (2 ^ m))) (G m (2 ^ m))
  let L : Lang := {x | entry x (2 ^ x.length) (y x.length) = true}
  obtain ⟨c, easy⟩ := small L (mem_ESmart_of_reducesTo (oracleCircuitProblem_reduces A) hM' fun m => ⟨[], rfl, by
    rintro O' hO' x rfl
    have agree {k} := answers_eq_of_smart (k := k) (hO _) hO' (smart (G x.length (2 ^ x.length)))
    refine ⟨?_, fun k hk => ?_⟩
    · rw [boolIndicator_setOf fun x : List Bool => entry x (2 ^ x.length) (y x.length), OracleAlgorithm.run, same, agree le_rfl]
      rfl
    · rw [same, agree hk.le]
      exact smart _ k hk⟩)
  have slow := (tendsto_pow_const_div_const_pow_of_one_lt 5 one_lt_two).eventually (gt_mem_nhds one_pos)
  obtain ⟨m, ⟨⟨D, eval, allowed, size⟩, slow⟩, large⟩ := ((easy.and slow).and (eventually_ge_atTop (640000 + c))).exists
  have lt : m ^ 5 ≤ 2 ^ m := by exact_mod_cast ((div_lt_one (by positivity)).1 slow).le
  refine hard_of_misses (L := L) (y := y m) (by omega) (run (m, 2 ^ m) () ▸ misses (G m (2 ^ m))) (fun x eq => eq ▸ Iff.rfl)
    ⟨D, eval, allowed, size.trans ((Nat.le_div_iff_mul_le (by omega)).2 (le_trans ?_ lt))⟩
  calc c * m ^ (0 + 3) * m ≤ m * m ^ (0 + 3) * m := by gcongr; omega
    _ = m ^ 5 := by ring

end RangeAvoidance
