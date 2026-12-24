import SatTimeSpace.Programs.Compiler
import SatTimeSpace.Programs.Evaluator
/-!
# Trying all assignments

A text of n bits names only variables up to 2^n. An assignment to them is the binary expansion of a
counter.
-/
namespace SatTimeSpace.Programs
open RAM Function

local notation "rAssignment" => (13 : ℕ)
local notation "rOne" => (14 : ℕ)
local notation "rFound" => (15 : ℕ)

def search : Stmt :=
  rOne ≔ .const 1 ;; rCap ≔ .length ;; rCap ≔ .op .shl rOne rCap ;;
  rAssignment ≔ .op .add rCap rOne ;; rAssignment ≔ .op .shl rOne rAssignment ;;
  .loop rAssignment
    (rAssignment ≔ .op .sub rAssignment rOne ;; evaluate (rTemp ≔ .op .shr rAssignment rIndex) ;;
      rFound ≔ .op .or rFound rAnswer) ;;
  rAnswer ≔ .op .or rFound rFound

theorem looksUp_counter {E : Setting} {R₀ : ℕ → ℕ} (registers : 12 ≤ E.registers)
    (bound : R₀ rAssignment ≤ E.bound) :
    LooksUp E (rTemp ≔ .op .shr rAssignment rIndex) R₀ (R₀ rAssignment).testBit := by
  refine ⟨1, by decide, fun j => R₀ rAssignment >>> j,
    fun j => by simp only [Nat.toNat_testBit, Nat.shiftRight_eq_div_pow], fun R t post caller _ => ?_⟩
  have same : R rAssignment = R₀ rAssignment := caller 1
  simp [Operation.eval, same, (Nat.shiftRight_le _ _).trans bound, show 4 < E.registers by omega]

theorem runs_search (x : List Bool) {cap N : ℕ} (hcap : 2 ^ x.length = cap) (hN : 2 ^ (cap + 1) = N) :
    Runs ⟨x, fun _ => false, 16, N + 10 * cap + x.length + 256⟩ search (Config.initial 0).reg 0 fun R t =>
      R rAnswer = ((List.range N).any fun i => verdict (N - i - 1).testBit cap x).toNat ∧
        t < N * (10 * x.length + 15) + 8 := by
  simp only [search, runs_seq, runs_set, named, Source.eval, Operation.eval, update_apply,
    Nat.reduceEqDiff, ite_true, ite_false, Nat.one_shiftLeft, hcap, hN]
  iterate 15 refine ⟨by omega, ?_⟩
  refine .loop N (fun i R t => R rCap = cap ∧ R rAssignment = N - i ∧ R rOne = 1 ∧
      R rFound = ((List.range i).any fun i => verdict (N - i - 1).testBit cap x).toNat ∧
      t ≤ i * (10 * x.length + 15) + 5) ⟨rfl, rfl, rfl, rfl, by omega⟩ ?_ ?_
  · rintro i hi R t ⟨cap, counter, one, found, time⟩
    simp only [runs_seq, runs_set, named, Source.eval, Operation.eval]
    iterate 4 refine ⟨by omega, ?_⟩
    refine (runs_evaluate (by simp) (by simp; omega) (looksUp_counter (by simp) (by simp; omega))).mono ?_
    rintro R' t' ⟨answer, caller, time'⟩
    have kept : R' rCap = R rCap ∧ R' rAssignment = R rAssignment - R rOne ∧ R' rOne = R rOne ∧
      R' rFound = R rFound := ⟨caller 0, caller 1, caller 2, caller 3⟩
    have bits : ∀ (b : Bool) (n : ℕ), b.toNat ≤ n + 256 := fun b _ => b.toNat_le.trans (by omega)
    dsimp only at time'
    simp [kept, answer, cap, counter, one, found, toNat_or, bits, List.range_succ, add_one_mul]
    omega
  · rintro R t ⟨-, counter, -, found, time⟩
    have := found ▸ Bool.toNat_le _
    simp only [Nat.or_self, update_apply, ite_true, ← found, true_and]
    omega

/-- The search says whether the scanner accepts for some value of the counter. -/
theorem search_answers : ∃ T s : ℕ → ℕ, ∀ x b,
    (b = true ↔ ∃ a < 2 ^ (2 ^ x.length + 1), verdict (Nat.testBit a) (2 ^ x.length) x) →
      RAM.Answers search.deterministic x b (T x.length) (s x.length) := by
  refine ⟨fun n => 2 ^ (2 ^ n + 1) * (10 * n + 15) + 8, fun n => 2 ^ (2 ^ n + 1) + 10 * 2 ^ n + n + 256,
    fun x b correct => ?_⟩
  refine ((runs_search x rfl rfl).mono fun R t ⟨answer, time⟩ => ⟨?_, time⟩).answers
    (Nat.lt_add_left _ (by decide)) Nat.lt_two_pow_self
  generalize 2 ^ (2 ^ x.length + 1) = N at correct answer
  refine answer.trans (congrArg _ (Bool.eq_iff_iff.2 ?_))
  simp only [correct, List.any_eq_true, List.mem_range]
  exact ⟨fun ⟨i, _, yes⟩ => ⟨_, by omega, yes⟩,
    fun ⟨a, _, yes⟩ => ⟨N - a - 1, by omega, by rwa [show N - (N - a - 1) - 1 = a by omega]⟩⟩

end SatTimeSpace.Programs
