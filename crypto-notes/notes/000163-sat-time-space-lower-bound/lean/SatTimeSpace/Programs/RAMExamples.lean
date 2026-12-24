import SatTimeSpace.Statements
import SatTimeSpace.Programs.Compiler
import Shared.LinearAlgebra.GrowthTactic
/-!
# Two small tasks for the RAM: palindromes, and a local reduction
-/
namespace SatTimeSpace.Programs
open RAM Function

local notation "rAnswer" => (0 : ℕ)
local notation "rLeft" => (2 : ℕ)
local notation "rRight" => (3 : ℕ)
local notation "rFirst" => (4 : ℕ)
local notation "rSecond" => (5 : ℕ)
local notation "rOne" => (6 : ℕ)

/-- Both use seven registers and numbers up to n + 2. -/
theorem logarithmic_space (n : ℕ) : n + 2 < 2 ^ (Nat.log 2 n + 7) := by
  have := Nat.lt_pow_succ_log_self (b := 2) (by decide) n
  rw [pow_succ] at this
  rw [pow_add]
  omega

/-! ## Palindromes -/

def palindrome : Stmt :=
  rOne ≔ .const 1 ;; rAnswer ≔ .const 1 ;; rRight ≔ .length ;;
  .loop rRight
    (rRight ≔ .op .sub rRight rOne ;; rFirst ≔ .read rLeft ;; rSecond ≔ .read rRight ;;
      rFirst ≔ .op .xor rFirst rSecond ;; rAnswer ≔ .op .sub rAnswer rFirst ;;
      rLeft ≔ .op .add rLeft rOne)

theorem runs_palindrome (x : List Bool) :
    Runs ⟨x, fun _ => false, 7, x.length + 2⟩ palindrome (Config.initial 0).reg 0 fun R t =>
      R rAnswer = (decide (x.reverse = x)).toNat ∧ t < 8 * x.length + 5 := by
  simp only [palindrome, runs_seq, runs_set, named, Source.eval]
  iterate 9 refine ⟨by omega, ?_⟩
  refine .loop x.length (fun i R t => R rOne = 1 ∧ R rLeft = i ∧ R rRight = x.length - i ∧
    R rAnswer = (decide (x.reverse.take i = x.take i)).toNat ∧ t = 8 * i + 3)
    ⟨rfl, rfl, rfl, rfl, rfl⟩ ?_ ?_
  · rintro i hi R _ ⟨one, left, right, answer, rfl⟩
    have mirror : x.length - i - 1 < x.length := by omega
    have longer : x.reverse.take (i + 1) = x.take (i + 1) ↔
        x.reverse.take i = x.take i ∧ x[x.length - i - 1] = x[i] := by
      rw [List.take_succ_eq_append_getElem hi, List.take_succ_eq_append_getElem (by simpa using hi),
        List.append_singleton_inj, List.getElem_reverse]
      simp only [Nat.sub_right_comm]
    have compare : ∀ sofar a b : Bool, sofar.toNat ≤ 1 ∧ a.toNat ≤ 1 ∧ b.toNat ≤ 1 ∧
        a.toNat ^^^ b.toNat ≤ 1 ∧
        sofar.toNat - (a.toNat ^^^ b.toNat) = (sofar && decide (b = a)).toNat := by
      decide
    have := compare (x.reverse.take i = x.take i) x[i] x[x.length - i - 1]
    simp only [↓runs_seq, ↓runs_set, named, Source.eval, Operation.eval, update_apply, Nat.reduceEqDiff,
      ite_true, ite_false, one, left, right, answer, List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem mirror, Option.elim_some, longer, Bool.decide_and, true_and]
    omega
  · rintro R _ ⟨-, -, right, answer, rfl⟩
    exact ⟨by omega, by simpa [List.take_of_length_le] using answer, by omega⟩

theorem _root_.SatTimeSpace.ram_has_random_access : RAMHasRandomAccess := by
  intro c hc ε hε
  obtain ⟨n₀, within⟩ : ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ((8 * n + 5 : ℕ) : ℝ) ≤ (n : ℝ) ^ c ∧ ((Nat.log 2 n + 7 : ℕ) : ℝ) ≤ (n : ℝ) ^ ε := by growth
  refine ⟨palindrome.deterministic, n₀, fun x b correct long =>
    ⟨_, _, (within _ long).1, (within _ long).2, ?_⟩⟩
  obtain rfl : b = decide (x.reverse = x) := Bool.eq_iff_iff.2 (by simpa using correct)
  exact (runs_palindrome x).answers (by omega) (logarithmic_space _)

/-! ## Keeping the first half of the input -/

def halfLength : Stmt := rAnswer ≔ .length ;; rFirst ≔ .const 2 ;; rAnswer ≔ .op .div rAnswer rFirst

def sameBit : Stmt := rAnswer ≔ .read rAnswer

theorem length_fixedWidth {la : ℕ} {φ : ProofSystems.CNF ℕ} (h : IsFixedSize la φ) :
    (fixedWidth la φ).length = 2 ^ la * (3 * (la + 1)) := by
  obtain ⟨clauses, three⟩ := h
  rw [← clauses, fixedWidth]
  clear clauses
  induction φ with
  | nil => simp
  | cons C φ ih =>
    rw [List.forall_mem_cons] at three
    rw [List.flatten_cons, List.flatMap_append, List.length_append, ih three.2, List.length_cons,
      add_one_mul, add_comm]
    simp [binary, three.1.1]
    omega

theorem _root_.SatTimeSpace.reduction_example : ReductionExample := by
  refine ⟨fun x => x.take (x.length / 2), halfLength.deterministic, sameBit.deterministic,
    fun n => Nat.log 2 n + 7, 2, ⟨7, fun n => Nat.add_le_add_right (Nat.le_self_pow (by decide) _) 7⟩,
    fun x b asked long => ?_⟩
  have half : (x.take (x.length / 2)).length = x.length / 2 := List.length_take_of_le (by omega)
  have returns : ∀ {p : Stmt} {a v : ℕ}, a ≤ x.length →
      Runs ⟨x, fun _ => false, 7, x.length + 2⟩ p (Config.initial a).reg 0 (fun R t => R 0 = v ∧ t < 7) →
      Returns p.deterministic x a v (Nat.log 2 x.length + 7) := fun {p a v} small runs =>
    ((runs.mono fun _ _ h => ⟨h.1, Nat.lt_add_left _ h.2⟩).on_ram (by omega) (by omega)
      (logarithmic_space _)).imp_left fun halts => ⟨_, halts⟩
  dsimp only
  refine ⟨?_, by rw [half, mul_add]; omega, by rw [half, mul_add]; omega, returns (by omega) ?_,
    fun i hi => returns (by omega) ?_⟩
  · obtain ⟨la, φ, ψ, first, second, rfl, answer, -⟩ := asked
    refine ⟨la, φ, first, List.take_left' ?_, answer⟩
    rw [List.length_append, length_fixedWidth first, length_fixedWidth second]
    omega
  · simp [halfLength, Operation.eval]
    omega
  · have inside : i < x.length := by omega
    have := x[i].toNat_le
    simp [sameBit, Config.initial, inside]
    omega

end SatTimeSpace.Programs
