import RamLinearTime.Automata

/-!
# Tests of the definitions

`log*` and the word length are what the paper says. Deterministic linear time is not crippled: it contains a problem that calls for
random access. There is an `NLIN`-hard language, so Corollary 1.2 is not about an empty class. Some incomplete automata can be reduced
and some cannot, the verifier of Theorem 1.3 has fewer steps than a long computation, and a stale value fails a test.
-/

namespace RamLinearTime

open AdditionRAM OnAdditionRAM
open Complexity.WordRAM (Machine)

theorem logStar_tower (k : ℕ) : logStar (tower k) = k :=
  le_antisymm (logStar_le_iff.2 le_rfl) (tower_strictMono.le_iff_le.1 (le_tower_logStar _))

theorem logStar_examples : logStar 2 = 1 ∧ logStar 65536 = 4 ∧ logStar 65537 = 5 := by
  have four : tower 4 = 65536 := by simp [tower_succ]
  exact ⟨by simpa [tower_succ] using logStar_tower 1, four ▸ logStar_tower 4,
    le_antisymm (logStar_le_iff.2 (four.ge.trans_lt (tower_strictMono (Nat.lt_succ_self 4)))) (lt_logStar_iff.2 (by omega))⟩

theorem wordLength_eq (M : Machine) (x : Input) : M.wordLength x.entries = (M.factor + 1) * (x.length.log2 + 1) := by
  rw [Machine.wordLength, x.scale_eq]

/-- There are inputs of every length from 2 on. -/
theorem exists_input {n : ℕ} (two : 2 ≤ n) : ∃ x : Input, x.length = n :=
  ⟨⟨List.replicate n 0, by simpa using two, by simp; omega⟩, List.length_replicate⟩

/-! ## Element distinctness -/

/-- For each entry `a`, add the mark in cell `a + n` to register 5, and set the mark. -/
def countRepeats : Block :=
  .instr (.const 2 1) ;; .untilEq 1 0
    (.instr (.load 3 1) ;; .instr (.add 3 3 0) ;; .instr (.load 4 3) ;; .instr (.add 5 5 4) ;; .instr (.store 3 2) ;; .instr (.add 1 1 2))

theorem distinctness_mem_DLIN : {x | x.entries.Nodup} ∈ DLIN := by
  refine ⟨countRepeats.thenAcceptIfEq 5 6, 10, by simp [Program.Deterministic, Block.thenAcceptIfEq, countRepeats, Block.code], fun x => ?_⟩
  have two : 2 ≤ x.length := x.two_le
  refine Block.Ends.decides (yes := x.entries.Nodup) (by omega) (.seq (.const (by omega) (.untilEq
    (fun k s => s.time = 1 + 8 * k ∧ s.reg 0 = x.length ∧ s.reg 1 = k ∧ s.reg 2 = 1 ∧ s.reg 6 = 0 ∧ s.reg 5 ≤ k ∧
      (s.reg 5 = 0 ↔ (x.entries.take k).Nodup) ∧ (∀ i (_ : i < x.length), s.mem i = x.entries[i]) ∧
      ∀ a, s.mem (a + x.length) = if a ∈ x.entries.take k then 1 else 0) x.length ?_ ?_ ?_))) |>.imp_right Iff.symm
  · simp +contextual [Input.length]
  · rintro k lt ⟨t, reg, mem⟩ ⟨time, length, index, one, zero, few, repeats, input, marks⟩
    dsimp only at *
    have small : x.entries[k] < x.length := x.small _ (List.getElem_mem lt)
    have mark : mem (x.entries[k] + x.length) ≤ 1 := by rw [marks]; split <;> omega
    refine ⟨by omega, .seq <| .load ?_ <| .seq <| .add ?_ <| .seq <| .load ?_ <| .seq <| .add ?_ <| .seq <| .store <| .add ?_ ?_⟩ <;>
      simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, length, index, one, zero, input k lt, true_and] <;> try omega
    rw [List.take_succ_eq_append_getElem lt]
    generalize x.entries.take k = seen at repeats marks ⊢
    grind
  · rintro s ⟨time, length, index, -, zero, -, repeats, -⟩
    exact ⟨by omega, by dsimp only; omega, by simpa [zero] using repeats⟩

theorem easy_distinctness : Easy {x | x.entries.Nodup} := easy_of_mem_DTIME (DLIN_subset_DTIME distinctness_mem_DLIN)

/-! ## A hard language -/

deriving instance Countable for Instr

/-- The input `x`, then `k` zeros, and then the number `k`. -/
def tagged (x : Input) (k : ℕ) : Input where
  entries := x.entries ++ List.replicate k 0 ++ [k]
  two_le := x.two_le.trans (by simp)
  small := by have := x.small; grind

def tagger (k : ℕ) : Block :=
  .instr (.const 1 k) ;; .instr (.add 0 0 1) ;; .instr (.store 0 1) ;; .instr (.const 1 1) ;; .instr (.add 0 0 1)

theorem tagger_outputs (k : ℕ) (x : Input) : Program.Bounded ((tagger k).code 0) (k + 3) x 0 ∧
    (Program.run ((tagger k).code 0) x 0 ((k + 3) * x.length)).output = (tagged x k).entries := by
  have room : x.length + k + 4 ≤ (k + 3) * x.length := by nlinarith [show 2 ≤ x.length from x.two_le]
  have two : 2 ≤ x.length := x.two_le
  have ends : (tagger k).Ends 0 ((k + 3) * x.length) ⟨0, fun r => if r = 0 then x.length else 0, fun i => x.entries.getD i 0⟩
      fun s => s.time = 5 ∧ s.reg 0 = x.length + k + 1 ∧ s.mem = Function.update (x.entries.getD · 0) (x.length + k) k := by
    refine .seq <| .const ?_ <| .seq <| .add ?_ <| .seq <| .store <| .seq <| .const ?_ <| .add ?_ ?_ <;> (try simp) <;> omega
  obtain ⟨s, done, time, length, mem⟩ := ends (x := x) (placed_suffix [] _) (.start (by omega))
  change Reaches ((tagger k).code 0) x 0 _ 5 s at done
  refine ⟨(done.halts (by omega) (.tail _ (.head _))).1, ?_⟩
  rw [run_of_halted (t := s.time) (by rw [done.run]; exact .tail _ (.head _)) (by omega), done.run, Config.output]
  simp only [length, mem, tagged, Input.length]
  exact List.ext_getElem (by simp +arith) fun i _ _ => by
    simp only [List.getElem_map, List.getElem_range, Function.update_apply]
    clear * -
    grind

/-- An artificial example: the inputs that are tagged with a program and a number `K`, such that the program accepts them by a
`K`-bounded computation. -/
theorem exists_NLINHard : ∃ L, NLINHard L := by
  obtain ⟨number, inj⟩ := Countable.exists_injective_nat (Program × ℕ)
  refine ⟨{x' | ∃ p K x, x' = tagged x (number (p, K)) ∧ ∃ guesses, p.Bounded K x guesses ∧ p.Accepts x guesses}, ?_⟩
  rintro L ⟨p, K, accepts⟩
  have outputs := tagger_outputs (number (p, K))
  refine ⟨_, _, by simp [Program.Deterministic, tagger, Block.code], fun x =>
    ⟨(outputs x).1, _, (outputs x).2, fun mem => ⟨p, K, x, rfl, (accepts x).1 mem⟩, ?_⟩⟩
  rintro ⟨q, K', y, eq, guesses, -, h⟩
  obtain ⟨front, last⟩ := List.append_inj' (congrArg Input.entries eq) rfl
  cases inj (List.singleton_inj.1 last)
  obtain rfl : x = y := by cases x; cases y; simpa using front
  exact (accepts x).2 guesses h

/-! ## Incompletely specified automata -/

/-- Three states and one letter. The state 1 accepts, and the transition from 0 to 1 is given. -/
def chain (more : List (ℕ × ℕ × ℕ)) : IncompleteDFA := ⟨3, 1, 0, [1], (0, 0, 1) :: more⟩

/-- Let every transition go to the state 1. -/
theorem chain_reducesTo_two : (chain []).ReducesTo 2 := by
  let A : DFA (Fin 1) (Fin 3) := ⟨fun _ _ => 1, 0, {1}⟩
  let B : DFA (Fin 1) (Fin 2) := ⟨fun _ _ => 1, 0, {1}⟩
  have same : A.accepts = B.accepts := Set.ext fun w => by
    change A.eval w = 1 ↔ B.eval w = 1
    induction w using List.reverseRecOn <;> simp [A, B]
  exact ⟨A, B, same, rfl, fun (q : Fin 3) => by change q = 1 ↔ q.val ∈ [1]; revert q; decide,
    List.forall_mem_singleton.2 ⟨(0 : Fin 3), (0 : Fin 1), rfl⟩⟩

/-- One state cannot tell the empty word from a letter. -/
theorem chain_not_reducesTo_one : ¬ (chain []).ReducesTo 1 := by
  rintro ⟨A, B, same, start, accept, given⟩
  obtain ⟨q, a, eq⟩ := given _ (List.mem_cons_self ..)
  simp only [Prod.mk.injEq] at eq
  obtain rfl : q = A.start := Fin.ext (eq.1.symm.trans start.symm)
  have yes : [a] ∈ A.accepts := (accept (A.step A.start a)).2 (eq.2.2 ▸ List.mem_cons_self ..)
  have no : [] ∉ A.accepts := fun mem => by simpa [start, chain] using (accept A.start).1 mem
  rw [same] at yes no
  exact no (show B.eval [] ∈ B.accept from Subsingleton.elim (B.eval [a]) (B.eval []) ▸ yes)

theorem chain_conflict (k : ℕ) : ¬ (chain [(0, 0, 2)]).ReducesTo k := by
  rintro ⟨A, B, -, -, -, given⟩
  obtain ⟨q, a, eq⟩ := given (0, 0, 1) (by simp [chain])
  obtain ⟨q', a', eq'⟩ := given (0, 0, 2) (by simp [chain])
  simp only [Prod.mk.injEq] at eq eq'
  obtain rfl : q = q' := Fin.ext (eq.1.symm.trans eq'.1)
  obtain rfl : a = a' := Fin.ext (eq.2.1.symm.trans eq'.2.1)
  omega

/-- The question whether this automaton reduces to `k + 1` states, as an input. -/
def chainInput (k : Fin 2) : Input := ⟨(k + 1) :: (chain []).code, by simp [chain, IncompleteDFA.code], by revert k; decide⟩

theorem chainInput_mem : chainInput 1 ∈ AutomatonReduction ∧ chainInput 0 ∉ AutomatonReduction := by
  refine ⟨⟨_, 2, rfl, chain_reducesTo_two⟩, fun ⟨I, k, eq, reduces⟩ => chain_not_reducesTo_one ?_⟩
  obtain ⟨rfl, same⟩ := List.cons.inj eq
  rwa [IncompleteDFA.code_injective same]

/-! ## The speedup -/

/-- No program answers before its first step. So the constants `C` and `K` of `Speedup` are positive if `d ≥ 1`. -/
theorem not_outputs_zero (p : Complexity.WordRAM.Program) (w : ℕ) (x r : List ℕ) (v : ℕ) : ¬ p.Outputs w x r [v] 0 :=
  fun h => by simpa [Complexity.WordRAM.Program.run] using h.2

/-- Whatever the constants are, the verifier of `Speedup` has too little time to run a long computation. -/
theorem verifier_faster (C K : ℕ) : ∀ᶠ t : ℕ in Filter.atTop, K * ⌈(C * t / logStar t : ℝ)⌉₊ < t := by
  filter_upwards [eventually_le_logStar (K * (C + 1) + 1), Filter.eventually_gt_atTop 0] with t large pos
  change K * certificateLength C t < t
  have := Nat.mul_le_mul_left K (certificateLength_mul_le (C := C) (t := t))
  refine Nat.lt_of_mul_lt_mul_right (a := logStar t) ?_
  nlinarith [Nat.mul_le_mul_left t large]

/-- Every step adds 1 to the same cell, and goes to the state that it found there. -/
def counter : Automaton := ⟨fun _ _ => 0, fun _ _ v => v + 1, fun _ _ v => v⟩

/-- The true transcript passes. -/
theorem counter_passes : counter.Passes (fun i => ⟨i - 1, i, i⟩) 3 := by
  intro i hi j hj
  interval_cases i <;> interval_cases j <;> simp [Automaton.PairTest, counter]

/-- Step 2 names step 0 as its source, and has the value that step 0 left. The pair of steps 1 and 2 exposes it. -/
theorem counter_stale (r : Row) : counter.PairTest 0 2 ⟨0, 0, 0⟩ ⟨1, 1, 1⟩ ∧ ¬ counter.PairTest 1 2 r ⟨1, 1, 1⟩ := by
  simp [Automaton.PairTest, counter]

end RamLinearTime
