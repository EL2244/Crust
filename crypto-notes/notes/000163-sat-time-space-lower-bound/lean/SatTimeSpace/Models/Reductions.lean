import SatTimeSpace.Definitions.Classes
import SatTimeSpace.Models.RAM
import SatTimeSpace.Models.Bounds
/-!
# Local reductions

A local reduction followed by a program is itself a program, of another model. That model can be
simulated if the first can, by one process for all reductions. So one ε serves for all the problems
that a given problem reduces to.
-/
namespace SatTimeSpace
open Filter RAM

/-- A program is run on a string `y` whose length and bits are computed by two RAMs. Their time and
space count as space. -/
def Model.afterReduction (M : Model) : Model where
  Program := M.Program × List Instruction × List Instruction
  Answers := fun (P, length, bit) x b T s => ∃ (y : List Bool) (s₁ s₂ : ℕ), s₁ ≤ s ∧ s₂ ≤ s ∧
    Returns length x 0 y.length s₁ ∧ (∀ i (h : i < y.length), Returns bit x i y[i].toNat s₁) ∧
    M.Answers P y b T s₂

/-- A RAM whose time is bounded in unary takes polynomially many steps. -/
theorem RAM.returns_smallSpace :
    SmallSpace fun (p : List InstructionCode × Unary × ℕ × ℕ) X v _ =>
      ∃ (P : List Instruction) (x : List Bool) (a s S : ℕ), s ≤ S ∧
        p = (P.map Instruction.code, ⟨S⟩, x.length, a) ∧ X = bitAt x ∧ Returns P x a v s := by
  refine universal.reduce (fun p => p) (fun _ y => y.2) (fun p => p.2.1.val) (by pt) (by pt) (by pt) ?_
  rintro _ _ v T ⟨P, x, a, s, S, room, rfl, rfl, ⟨b, halts⟩, value, space⟩
  exact ⟨(b, v), s, ⟨P, x, a, s, S, room, rfl, rfl, halts, value, space⟩, rfl, le_add_left room⟩

theorem Model.Simulable.afterReduction {M : Model} (simulable : M.Simulable) :
    M.afterReduction.Simulable := by
  obtain ⟨δ, _, _, code, simulation⟩ := simulable
  -- The parameter: the three programs, the space, and the length of `x`.
  let α := (δ × List InstructionCode × List InstructionCode) × Unary × ℕ
  have findLength := returns_smallSpace.comp (fun p : α => (p.1.2.1, p.2.1, p.2.2, 0)) (by pt)
  have program := simulation.comp (fun p : α × ℕ => (p.1.1.1, p.1.2.1, p.2)) (by pt)
  -- A position beyond the end of `y` goes to the program that halts at once.
  have findBit := (returns_smallSpace.comp (fun p : (α × ℕ) × ℕ =>
    if p.2 < p.1.2 then (p.1.1.1.2.2, p.1.1.2.1, p.1.1.2.2, p.2)
    else ([Instruction.halt false].map Instruction.code, p.1.1.2.1, p.1.1.2.2, 0)) (by pt)).map
    (fun v => decide (v = 1)) (by pt)
  refine ⟨_, _, inferInstance,
    fun P => (code P.1, P.2.1.map Instruction.code, P.2.2.map Instruction.code),
    (findLength.bind (program.subroutine findBit)).mono ?_⟩
  rintro _ _ b T ⟨⟨P, length, bit⟩, x, s, S, room, rfl, rfl, y, s₁, s₂, h₁, h₂, hlength, hbit, answers⟩
  refine ⟨y.length, ⟨length, x, 0, s₁, S, by omega, rfl, rfl, hlength⟩, bitAt y,
    ⟨P, y, s₂, S, by omega, rfl, rfl, answers⟩, fun i => ?_⟩
  by_cases inside : i < y.length
  · exact ⟨_, ⟨bit, x, i, s₁, S, by omega, ite_eq_left inside, rfl, hbit i inside⟩, by simp [bitAt, inside]⟩
  · refine ⟨0, ⟨[.halt false], x, 0, 0, S, by omega, ite_eq_right inside, rfl, ⟨false, rfl⟩, rfl, ?_⟩,
      by simp [bitAt, inside]⟩
    simp [run, Config.initial, Config.InSpace]

/-- A reduction costs arbitrarily little in the two exponents. -/
theorem ReducesLocally.solvesIn {M : Model} {A B : Problem} {c ε δ : ℝ} (reduces : ReducesLocally A B)
    (solves : M.SolvesIn B c ε) (hc : 0 ≤ c) (hε : 0 < ε) (hδ : 1 < δ) :
    M.afterReduction.SolvesIn A (δ * c) (δ * ε) := by
  obtain ⟨f, length, bit, polylog, n₁, bounded, reduces⟩ := reduces
  obtain ⟨P, n₀, solves⟩ := solves
  obtain ⟨n₂, small⟩ := eventually_atTop.1 <| (eventually_polylog_le bounded (sub_pos.2 hδ)).and <|
    (eventually_polylog_le bounded (mul_pos (one_pos.trans hδ) hε)).and
      (eventually_polylog_le (f := fun n => n₀ * polylog n + 1) (by fun_prop) one_pos)
  refine ⟨(P, length, bit), n₁ + n₂, fun x b asked long => ?_⟩
  obtain ⟨correct, almostLinear, quasiLinear, hlength, hbit⟩ := reduces x b asked (by omega)
  obtain ⟨factor, space, large⟩ := small x.length (by omega)
  rw [Real.rpow_one, Nat.cast_le] at large
  obtain ⟨T, s, hT, hs, answers⟩ := solves (f x) b correct
    (Nat.lt_of_mul_lt_mul_right (large.trans almostLinear)).le
  have positive : (0 : ℝ) < x.length := by exact_mod_cast (by omega : 0 < x.length)
  have grows : ((f x).length : ℝ) ≤ (x.length : ℝ) ^ δ := calc
    ((f x).length : ℝ) ≤ x.length * polylog x.length := by exact_mod_cast quasiLinear
    _ ≤ x.length * (x.length : ℝ) ^ (δ - 1) := by gcongr
    _ = _ := by rw [Real.rpow_sub_one positive.ne']; field_simp
  have power : ∀ a : ℝ, 0 ≤ a → ((f x).length : ℝ) ^ a ≤ (x.length : ℝ) ^ (δ * a) := fun a ha => by
    rw [Real.rpow_mul positive.le]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) grows ha
  refine ⟨T, max (polylog x.length) s, hT.trans (power c hc), ?_,
    f x, _, s, le_max_left _ _, le_max_right _ _, hlength, hbit, answers⟩
  rw [Nat.cast_max]
  exact max_le space (hs.trans (power ε hε.le))

end SatTimeSpace
