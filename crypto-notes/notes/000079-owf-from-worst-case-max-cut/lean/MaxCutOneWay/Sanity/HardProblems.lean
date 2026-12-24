import MaxCutOneWay.Background.Exponential
import MerklePuzzles.Models.Writing
import Shared.Complexity.Boolean.Counting
import Shared.Complexity.Circuit.Boolean
import Shared.Complexity.Circuit.Bridge

/-!
# Some problems are as hard as the theorems assume

In each model, some question about `N`-bit strings needs exponential time at all large lengths. For circuits this is
Shannon's counting argument. For programs it is diagonalization, which would fail if programs could get advice.
-/

noncomputable section
namespace MaxCutOneWay
open MerklePuzzles Complexity Filter Exponential

/-! ## Circuits -/

/-- To decide a Boolean function is to compute it by a circuit in the usual sense. -/
theorem hasCirc_of_solvedWithoutCoins {N : ℕ} {f : BitString N → Bool} {S : ℝ}
    (h : (Problem.decide fun x => f x = true).SolvedWithoutCoins S) : HasCirc f ⌊S⌋₊ := by
  obtain ⟨circuit, small, solves⟩ := h
  have reading : IsProj (wires : BitString N → _) := .pi fun i => by
    have lt : i.val < N := i.2.trans_eq (Nat.mul_one N)
    have bit (x : BitString N) : wires x i = x ⟨i, lt⟩ := (bitAt_fin (wires x) i).symm.trans (bitAt_bitString x ⟨i, lt⟩)
    simpa only [bit] using IsProj.apply _
  have same : f = fun x => circuit (wires x) ⟨0, Nat.one_pos⟩ := funext fun x => by
    obtain ⟨y, answer, correct⟩ := solves x trivial
    exact (Bool.eq_iff_iff.2 correct).symm.trans (congrFun answer ⟨0, Nat.one_pos⟩).symm
  exact (congrArg (HasCirc · _) same).mpr ((IsProj.apply _).comp_circ (small.comp_proj reading))

/-- Some function of `N` bits needs `2 ^ N / (2 N)` gates. -/
theorem exists_hard_for_circuits {γ : ℝ} (lt : γ < 1) :
    ∃ yes : ∀ N, BitString N → Prop, HardForCircuits (fun N => .decide (yes N)) (exponential γ) := by
  have shannon (N : ℕ) : ∃ f : BitString N → Bool, 8 ≤ N → ¬ HasCirc f (2 ^ N / (2 * N)) := by
    by_cases large : 8 ≤ N
    · simpa [large, hasCirc_iff_inSize] using exists_hard_function (ι := Fin N) (by simpa using large)
    · exact ⟨fun _ => true, fun h => (large h).elim⟩
  choose f hard using shannon
  refine ⟨fun N x => f N x = true, ?_⟩
  filter_upwards [eventually_ge_atTop 8, (Grows.infer (f := fun N => 2 * N) (b := 0)).le (1 - γ) (sub_pos.2 lt)]
    with N large absorbed solved
  refine hard N large ((hasCirc_of_solvedWithoutCoins solved).mono ?_)
  have pos := (exponential_pos γ N).le
  rw [Nat.le_div_iff_mul_le (by omega), ← Nat.cast_le (α := ℝ), Nat.cast_mul]
  refine (mul_le_mul (Nat.floor_le pos) absorbed (Nat.cast_nonneg _) pos).trans_eq ?_
  rw [scale_rpow, ← exponential_add, add_sub_cancel, ← scale_rpow, Real.rpow_one]
  rfl

/-! ## Programs -/

open WordRAM (Machine)

deriving instance Countable for WordRAM.Op, WordRAM.Instr, Machine

/-- On the string whose only 1 is at the place `i`, contradict the program number `i`. -/
theorem exists_hard_for_programs (n : ℕ → ℕ) (T : ℕ → ℝ) :
    ∃ yes : ∀ N, BitString N → Prop, HardForPrograms n (fun N => .decide (yes N)) T := by
  have : Nonempty Machine := ⟨[], 0⟩
  obtain ⟨machine, all⟩ := exists_surjective_nat Machine
  let Accepts (M : Machine) (N : ℕ) (x : BitString N) : Prop :=
    2 / 3 ≤ (M.program.outputLaw (M.wordLength (N :: n N :: cells x)) (N :: n N :: cells x) ⌊T N⌋₊).pr (· = cells true)
  refine ⟨fun N x => ∃ i, x i = true ∧ ¬ Accepts (machine i) N x, fun (A : ∀ N, BitString N → Law Bool) ⟨M, runs⟩ => ?_⟩
  obtain ⟨i, rfl⟩ := all M
  filter_upwards [runs, eventually_gt_atTop i] with N runs lt solves
  let x : BitString N := fun j => j = ⟨i, lt⟩
  have accepts : Accepts (machine i) N x ↔ 2 / 3 ≤ (A N x).pr (· = true) :=
    iff_of_eq (congrArg (2 / 3 ≤ ·) ((congrArg (Law.pr · (· = cells true)) (runs x).2).trans
      ((A N x).pr_congr (E := fun b => cells b = cells true) (by decide))))
  have right : 2 / 3 ≤ (A N x).pr fun b => b = true ↔ ¬ Accepts (machine i) N x :=
    (solves x trivial).trans_eq ((A N x).pr_congr fun b => iff_congr .rfl (by simp [x]))
  by_cases h : Accepts (machine i) N x
  · simp only [h, not_true, iff_false] at right
    linarith [accepts.1 h, (A N x).pr_not (· = true)]
  · simp only [h, not_false_iff, iff_true] at right
    exact h (accepts.2 right)

end MaxCutOneWay
