import SatTimeSpace.Programs.Compiler
import SatTimeSpace.Programs.Evaluator
/-!
# Guessing an assignment

On an input of n bits, the verifier guesses the values of n variables and evaluates the formula.
-/
namespace SatTimeSpace.Programs
open RAM Function

local notation "rNext" => (13 : ℕ)
local notation "rOne" => (14 : ℕ)

/-- The value of the variable `j` is in register `j + 16`. -/
def tableLookup : Stmt :=
  rTemp ≔ .const 16 ;; rTemp ≔ .op .add rIndex rTemp ;;
  rTemp ≔ .op .or (.indirect rTemp) (.indirect rTemp)

def verifier : Stmt :=
  rCap ≔ .length ;; rNext ≔ .length ;; rOne ≔ .const 1 ;;
  .loop rNext
    (rTemp ≔ .const 16 ;; rTemp ≔ .op .add rNext rTemp ;; .indirect rTemp ≔ .guess ;;
      rNext ≔ .op .sub rNext rOne) ;;
  evaluate tableLookup

/-- The variables n, n - 1, …, 1 are guessed at the times 6, 12, …, 6 n. -/
def guessed (guesses : ℕ → Bool) (n j : ℕ) : Bool :=
  if 0 < j ∧ j ≤ n then guesses (6 * (n - j) + 6) else false

theorem exists_guesses (assignment : ℕ → Bool) (n : ℕ) :
    ∃ guesses, ∀ i < n, guessed guesses n (i + 1) = assignment i :=
  ⟨fun t => assignment (n - t / 6),
    fun i hi => (ite_eq_left (by omega)).trans (congrArg assignment (by omega))⟩

theorem looksUp_table {E : Setting} {R₀ : ℕ → ℕ} {v : ℕ → Bool} (registers : 12 ≤ E.registers)
    (bound : R₀ rCap + 16 ≤ E.bound) (table : ∀ j, R₀ (j + 16) = (v j).toNat) :
    LooksUp E tableLookup R₀ v := by
  refine ⟨3, le_rfl, fun j => (v j).toNat, fun j => Nat.mod_eq_of_lt (v j).toNat_lt,
    fun R t post caller capped => ?_⟩
  have value : R (R rIndex + 16) = (v (R rIndex)).toNat := (caller (R rIndex + 4)).trans (table _)
  have fits : 4 < E.registers ∧ 16 ≤ E.bound ∧ R rIndex + 16 ≤ E.bound ∧
      (v (R rIndex)).toNat ≤ E.bound := by
    have := (v (R rIndex)).toNat_le
    omega
  simp [tableLookup, Operation.eval, value, fits]

/-- Every path takes linear time and uses numbers of size O(n). -/
theorem runs_verifier (x : List Bool) (guesses : ℕ → Bool) :
    Runs ⟨x, guesses, x.length + 17, 11 * x.length + 256⟩ verifier (Config.initial 0).reg 0 fun R t =>
      R rAnswer = (verdict (guessed guesses x.length) x.length x).toNat ∧ t < 16 * x.length + 16 := by
  simp only [verifier, runs_seq, runs_set, named, Source.eval]
  iterate 9 refine ⟨by omega, ?_⟩
  refine .loop x.length (fun i R t => R rCap = x.length ∧ R rNext = x.length - i ∧ R rOne = 1 ∧
      t = 6 * i + 3 ∧
      ∀ j, R (j + 16) = if x.length - i < j then (guessed guesses x.length j).toNat else 0)
    ⟨rfl, rfl, rfl, rfl, fun j => ?_⟩ ?_ ?_
  · by_cases beyond : x.length < j <;>
      simp [Config.initial, guessed, beyond, fun h : x.length < j => h.not_ge]
  · rintro i hi R _ ⟨cap, next, one, rfl, table⟩
    have := (guesses (6 * i + 6)).toNat_le
    simp only [↓runs_seq, ↓runs_set, named, Source.eval, Operation.eval, update_apply,
      Nat.reduceEqDiff, ite_true, ite_false, cap, next, one, table, add_assoc, Nat.reduceAdd, true_and]
    repeat refine ⟨by omega, ?_⟩
    intro j
    by_cases new : j = x.length - i
    · rw [ite_eq_left new, ite_eq_left (by omega), guessed, ite_eq_left (by omega), show x.length - j = i by omega]
    · rw [ite_eq_right new]
      exact if_congr (by omega) rfl rfl
  · rintro R _ ⟨cap, next, -, rfl, table⟩
    refine ⟨by omega, (runs_evaluate (by simp) (by dsimp only; omega)
      (looksUp_table (v := guessed guesses x.length) (by simp) (by dsimp only; omega)
        fun j => ?_)).mono ?_⟩
    · rw [table, Nat.sub_self]
      cases j <;> rfl
    · rintro R' t ⟨answer, -, time⟩
      exact ⟨by rw [answer, cap], by dsimp only at time; omega⟩

/-- A path has only one answer. -/
theorem answer_unique {P : List Nondeterministic} {x : List Bool} {guesses : ℕ → Bool} {b b' : Bool}
    {t t' : ℕ} (h : PathAnswers P x guesses b t) (h' : PathAnswers P x guesses b' t') : b = b' := by
  wlog later : t ≤ t' generalizing t t' b b'
  · exact (this h' h (by omega)).symm
  unfold PathAnswers at h h'
  have stays : path P x guesses t' = path P x guesses t := by
    clear h'
    induction t', later using Nat.le_induction with
    | base => rfl
    | succ t' _ ih => simp only [path, ih, h, Instruction.exec]
  simpa [stays, h] using h'

/-- The strings that the scanner accepts for some guessed assignment. -/
def verified : Language Bool := {x | ∃ guesses, verdict (guessed guesses x.length) x.length x}

theorem verified_mem_ntime : verified ∈ NTIME fun n => n := by
  refine ⟨verifier.nondeterministic, 16, fun x => ?_⟩
  have answers := fun guesses => (runs_verifier x guesses).on_path.1
  refine ⟨fun guesses => ⟨_, answers guesses⟩, fun guesses t r => ?_,
    fun ⟨guesses, yes⟩ => ⟨guesses, _, yes ▸ answers guesses⟩,
    fun ⟨guesses, _, accepts⟩ => ⟨guesses, answer_unique (answers guesses) accepts⟩⟩
  calc _ ≤ 11 * x.length + 256 := (runs_verifier x guesses).on_path.2 t r
    _ < 2 ^ 15 * (x.length + 2) := by omega
    _ ≤ (x.length + 2) ^ 15 * (x.length + 2) := by gcongr; omega

end SatTimeSpace.Programs
