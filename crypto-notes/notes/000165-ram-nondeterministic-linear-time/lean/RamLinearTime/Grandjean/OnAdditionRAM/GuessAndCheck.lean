import RamLinearTime.Grandjean.OnAdditionRAM.Terms

/-! # The only program that we need

It guesses `O(n)` cells, and then makes a constant-time check at each of `O(n)` indices. Register 0 holds `n`, register 1 is the index
of a loop, register 2 counts the checks that fail, and register 3 is the limit of the loop. -/

namespace RamLinearTime.OnAdditionRAM

open AdditionRAM Finset

/-- `for index < K n do body` -/
def forEach (K : ℕ) (body : Block) : Block :=
  .instr (.const 1 0) ;; (Term.length.times K).block 3 ;; .untilEq 1 3 (body ;; .instr (.const 4 1) ;; .instr (.add 1 1 4))

/-- The number of steps before the round `k` of this loop, if the body takes `τ` steps. -/
def roundTime (K τ k : ℕ) : ℕ := (Term.length.times K).steps + 2 + (τ + 4) * k

variable {x : Input} {guesses reg : ℕ → ℕ} {K B N t : ℕ}

/-- The rule for `forEach`. After `k` rounds there are `failed k` failures, and the cells after the input hold `g k`. -/
theorem forEach_ends {body : Block} (τ : ℕ) (failed : ℕ → ℕ) (g : ℕ → ℕ → ℕ) (small : Scene.AtMost ⟨x, g 0, 0⟩ N) (room : K * N ≤ B)
    (start : reg 0 = x.length ∧ reg 2 = failed 0)
    (round : ∀ k < K * x.length, ∀ reg : ℕ → ℕ, reg 0 = x.length ∧ reg 1 = k ∧ reg 2 = failed k →
      body.Ends guesses B ⟨t + roundTime K τ k, reg, memory x (g k)⟩ fun s => s.time = t + roundTime K τ k + τ ∧
        s.mem = memory x (g (k + 1)) ∧ s.reg 0 = x.length ∧ s.reg 1 = k ∧ s.reg 2 = failed (k + 1) ∧ s.reg 3 = reg 3) :
    (forEach K body).Ends guesses B ⟨t, reg, memory x (g 0)⟩ fun s => s.time = t + roundTime K τ (K * x.length) ∧
      s.mem = memory x (g (K * x.length)) ∧ s.reg 0 = x.length ∧ s.reg 2 = failed (K * x.length) := by
  have weight (K : ℕ) : (Term.length.times K).weight = K := by induction K <;> simp [Term.times, Term.weight, *]
  have limit : K * x.length ≤ B := (Nat.mul_le_mul_left K small.length).trans room
  refine .seq (.const (Nat.zero_le _) (.seq (Term.ends _ small (by simp [weight, room, start]) fun reg' value kept => ?_)))
  refine .untilEq (fun k s => s.time + 1 = t + roundTime K τ k ∧ s.mem = memory x (g k) ∧
    (s.reg 0 = x.length ∧ s.reg 1 = k ∧ s.reg 2 = failed k) ∧ s.reg 3 = K * x.length) (K * x.length)
    (by simp +arith [roundTime, value, kept, start]) ?_ (by grind)
  rintro k lt s ⟨time, mem, regs, top⟩
  rw [time, mem]
  refine ⟨by omega, .seq ((round k lt s.reg regs).mono ?_)⟩
  rintro ⟨_, _, _⟩ after
  refine .seq (.const (by omega) (.add ?_ ?_)) <;> grind [roundTime, Function.update_apply]

/-- Guess the `K n` cells after the input. -/
def guessCells (K : ℕ) : Block := forEach K (.instr (.guess 4) ;; .instr (.add 5 0 1) ;; .instr (.store 5 4))

/-- What the first `k` rounds of this loop have guessed. -/
def guessed (K : ℕ) (guesses : ℕ → ℕ) (k j : ℕ) : ℕ := if j < k then guesses (roundTime K 3 j) else 0

theorem guessCells_ends (length : x.length ≤ N) (small : ∀ j, guessed K guesses (K * x.length) j ≤ N) (room : K * N + N ≤ B) :
    (guessCells K).Ends guesses B ⟨0, fun r => if r = 0 then x.length else 0, fun i => x.entries.getD i 0⟩ fun s =>
      s.time = 0 + roundTime K 3 (K * x.length) ∧ s.mem = memory x (guessed K guesses (K * x.length)) ∧
      s.reg 0 = x.length ∧ s.reg 2 = 0 := by
  have := Nat.mul_le_mul_left K length
  rw [show (fun i => x.entries.getD i 0) = memory x (guessed K guesses 0) by funext i; grind [memory, guessed]]
  refine forEach_ends 3 (fun _ => 0) (guessed K guesses) ⟨length, Nat.zero_le _, by simp [guessed]⟩ (by omega) ⟨rfl, rfl⟩
    fun k lt reg regs => ?_
  refine .seq (.guess ?_ (.seq (.add ?_ (.store ⟨rfl, funext fun j => ?_, ?_⟩))))
  · have := small k
    grind [guessed]
  all_goals grind [memory, guessed, Function.update_apply]

/-- Count the indices below `K n` at which the term `e`, whose values are 0 and 1, is 1. -/
def countFailures (K : ℕ) (e : Term) : Block := forEach K (e.block 4 ;; .instr (.add 2 2 4))

theorem countFailures_ends {e : Term} {g : ℕ → ℕ} (bit : ∀ S, e.eval S ≤ 1) (small : Scene.AtMost ⟨x, g, K * x.length⟩ N)
    (room : K * N + e.weight * N ≤ B) (start : reg 0 = x.length ∧ reg 2 = 0) :
    (countFailures K e).Ends guesses B ⟨t, reg, memory x g⟩ fun s => s.time = t + roundTime K (e.steps + 1) (K * x.length) ∧
      s.mem = memory x g ∧ s.reg 0 = x.length ∧ s.reg 2 = ∑ i ∈ range (K * x.length), e.eval ⟨x, g, i⟩ := by
  have limit : K * x.length ≤ K * N := Nat.mul_le_mul_left K small.length
  refine forEach_ends _ (fun k => ∑ i ∈ range k, e.eval ⟨x, g, i⟩) (fun _ => g) ⟨small.length, Nat.zero_le _, small.guess⟩ (by omega) start
    fun k lt reg regs => ?_
  have few : ∑ i ∈ range (k + 1), e.eval ⟨x, g, i⟩ ≤ k + 1 := (sum_le_sum fun i _ => bit _).trans_eq (by simp)
  rw [sum_range_succ] at few ⊢
  generalize ∑ i ∈ range k, e.eval ⟨x, g, i⟩ = failed at few regs ⊢
  refine .seq (e.ends (S := ⟨x, g, k⟩) ⟨small.length, lt.le.trans small.index, small.guess⟩ ?_ fun _ _ _ => .add ?_ ?_) <;>
    grind [Function.update_apply]

/-- The program. If what it guesses is `O(n)`, then its computation is bounded. -/
theorem exists_guessAndCheck {e : Term} (bit : ∀ S, e.eval S ≤ 1) (cells checks : ℕ) : ∃ p : Program, ∀ M, ∃ K, ∀ (x : Input) guesses,
    (∀ j, guessed cells guesses (cells * x.length) j ≤ M * x.length) → p.Bounded K x guesses ∧
      (p.Accepts x guesses ↔ ∀ i < checks * x.length, e.eval ⟨x, guessed cells guesses (cells * x.length), i⟩ = 0) := by
  refine ⟨(guessCells cells ;; countFailures checks e ;; .instr (.const 3 0)).thenAcceptIfEq 2 3, fun M => ?_⟩
  obtain ⟨K, hK⟩ : ∃ K, K = (cells + checks + e.weight + 1) * (M + checks + 1) +
    roundTime cells 3 cells + roundTime checks (e.steps + 1) checks + 1 := ⟨_, rfl⟩
  refine ⟨K, fun x guesses small => Block.Ends.decides (by omega) ?_⟩
  have two : 2 ≤ x.length := x.two_le
  obtain ⟨N, hN⟩ : ∃ N, N = M * x.length + checks * x.length + x.length := ⟨_, rfl⟩
  have total : K * x.length = cells * N + checks * N + e.weight * N + N +
    roundTime cells 3 cells * x.length + roundTime checks (e.steps + 1) checks * x.length + x.length := by rw [hK, hN]; ring
  have linear (K τ : ℕ) : roundTime K τ (K * x.length) ≤ roundTime K τ K * x.length := by
    rw [roundTime, roundTime, Nat.add_mul _ _ x.length, Nat.mul_assoc]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (by omega)) _
  have fits (j) : guessed cells guesses (cells * x.length) j ≤ N := (small j).trans (by omega)
  refine .seq ((guessCells_ends (by omega) fits (by omega)).mono ?_)
  rintro ⟨_, _, _⟩ ⟨rfl, rfl, regs⟩
  refine .seq ((countFailures_ends (g := guessed cells guesses (cells * x.length)) bit
    ⟨show x.length ≤ N by omega, show checks * x.length ≤ N by omega, fits⟩ (by omega) regs).mono ?_)
  rintro s ⟨time, -, -, failed⟩
  refine .const (Nat.zero_le _) ⟨?_, by simp [failed]⟩
  have := linear cells 3
  have := linear checks (e.steps + 1)
  dsimp only
  omega

/-- The members of `L`, and nothing else, have `O(n)` numbers of size `O(n)` that make a term zero at each of `K n` indices. -/
structure AdditiveChecks (L : Language) where
  term : Term
  (K M : ℕ)
  pos : 0 < K
  complete : ∀ x ∈ L, ∃ g : ℕ → ℕ, (∀ j, g j ≤ M * x.length) ∧ (∀ j, M * x.length ≤ j → g j = 0) ∧
    ∀ i < K * x.length, term.eval ⟨x, g, i⟩ = 0
  sound : ∀ x g, (∀ i < K * x.length, term.eval ⟨x, g, i⟩ = 0) → x ∈ L

/-- **Guess and check.** -/
theorem AdditiveChecks.mem_NLIN {L : Language} (checks : AdditiveChecks L) : L ∈ NLIN := by
  obtain ⟨e, K, M, -, complete, sound⟩ := checks
  have passes (S : Scene) : (Term.ifEq e (.const 0) (.const 0) (.const 1)).eval S = 0 ↔ e.eval S = 0 := by
    by_cases h : e.eval S = 0 <;> simp [h]
  obtain ⟨p, runs⟩ := exists_guessAndCheck (e := .ifEq e (.const 0) (.const 0) (.const 1)) (by grind [Term.eval]) M K
  simp only [passes] at runs
  obtain ⟨K', honest⟩ := runs M
  refine ⟨p, K', fun x => ⟨fun mem => ?_, fun guesses accepts => ?_⟩⟩
  · obtain ⟨g, small, finite, pass⟩ := complete x mem
    obtain ⟨guesses, rfl⟩ : ∃ guesses, guessed M guesses (M * x.length) = g :=
      ⟨fun t => g ((t - roundTime M 3 0) / 7), funext fun j => by simpa [guessed, roundTime] using fun le => (finite j le).symm⟩
    exact ⟨guesses, (honest x guesses small).1, (honest x guesses small).2.2 pass⟩
  · -- Whatever was guessed, some number bounds it.
    obtain ⟨_, any⟩ := runs (∑ j ∈ range (M * x.length), guesses (roundTime M 3 j))
    refine sound x _ ((any x guesses fun j => le_trans ?_ (Nat.le_mul_of_pos_right _ (Nat.two_pos.trans_le x.two_le))).2.1 accepts)
    unfold guessed
    split_ifs with lt
    exacts [single_le_sum (f := fun j => guesses (roundTime M 3 j)) (fun _ _ => Nat.zero_le _) (mem_range.2 lt), Nat.zero_le _]

end RamLinearTime.OnAdditionRAM
