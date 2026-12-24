import NashFromLpn.Line.Sink

/-! # The definitions, tried on the smallest games and lines -/

noncomputable section
namespace NashFromLpn
open Complexity Cryptography Matrix

/-! ## Matching pennies -/

/-- The row player wins if the two choices agree, and the column player wins if they differ. -/
abbrev pennies : Game where
  m := 2
  n := 2
  A := !![1, 0; 0, 1]
  B := !![0, 1; 1, 0]
  nonempty := by decide
  payoffs i j := by fin_cases i <;> fin_cases j <;> simp

/-- Tossing fair coins is an exact equilibrium. -/
theorem pennies_fair : pennies.IsEquilibrium 0 ⟨![1 / 2, 1 / 2], ![1 / 2, 1 / 2]⟩ := by
  have fair : (![1 / 2, 1 / 2] : Fin 2 → ℚ) ∈ stdSimplex ℚ (Fin 2) :=
    ⟨fun i => by fin_cases i <;> simp, by norm_num [Fin.sum_univ_two]⟩
  refine ⟨⟨fair, fair⟩, fun x mixed => ?_, fun y mixed => ?_⟩ <;>
  · have total := mixed.2
    simp [dotProduct, mulVec, Fin.sum_univ_two] at total ⊢
    linarith

/-- If both always choose the first option, then the column player gains 1 by deviating. -/
theorem pennies_pure {ε : ℚ} (below : ε < 1) : ¬pennies.IsEquilibrium ε ⟨![1, 0], ![1, 0]⟩ := fun h => by
  have gain := h.column ![0, 1] ⟨fun i => by fin_cases i <;> simp, by simp [Fin.sum_univ_two]⟩
  simp [dotProduct, mulVec, Fin.sum_univ_two] at gain
  linarith

/-! ## Two vertices -/

/-- The vertex 0 names 1 as its successor, and the meter shows 1 and 2. If `joined`, then 1 names 0 as its predecessor. -/
abbrev twoVertices (joined : Bool) : MeteredLine where
  n := 1
  succ := ⟨0, nofun, nofun, nofun, fun _ => .inr (.inl 1)⟩
  pred := ⟨0, nofun, nofun, nofun, fun i => if joined then .inr (.inl 0) else .inl i⟩
  source := ⟨by cases joined <;> rfl, fun h => one_ne_zero (congrFun h 0)⟩
  meterCircuit := ⟨1, fun _ a _ => a + 1, fun _ => .inl 0, fun _ => .inl 0, ![.inr (.inr 0), .inl 0]⟩
  start := by simp [num, Fin.sum_univ_two, Netlist.run, Gates.run, Gates.value.eq_1, ZMod.val_one]

private theorem meter_zero (joined : Bool) : (twoVertices joined).meter 0 = 1 :=
  congrArg (min · 2) (twoVertices joined).start

private theorem meter_one (joined : Bool) : (twoVertices joined).meter 1 = 2 := by
  simp [MeteredLine.meter, num, Fin.sum_univ_two, Netlist.run, Gates.run, Gates.value.eq_1, ZMod.val_one,
    CharTwo.add_self_eq_zero]

/-- With the edge, this is a single line. -/
theorem joined_isSingleLine : (twoVertices true).IsSingleLine := by
  refine ⟨fun u => if u = 0 then 0 else 1, 1, rfl, fun u le => ?_, fun u lt => ?_, rfl, fun y other => ?_⟩
  · interval_cases u
    exacts [meter_zero true, meter_one true]
  · interval_cases u
    exact ⟨rfl, rfl⟩
  · have both : ∀ y : Str 1, y = 0 ∨ y = 1 := by decide
    exact ((both y).elim (other 0 zero_le_one) (other 1 le_rfl)).elim

/-- Without it, both vertices are solutions, and the instance is not a single line. -/
theorem not_joined_isSingleLine : ¬(twoVertices false).IsSingleLine := fun ⟨x, t, line⟩ => by
  have only := sink_is_only_solution _ x t line
  have first := (only 0).1 (.inl (.inl fun h => one_ne_zero (congrFun h 0)))
  have second := (only 1).1 (.inr (.inr (.inl ⟨by rw [meter_one]; decide, fun h =>
    absurd ((meter_one false).symm.trans (h.trans (congrArg (· + 1) (meter_one false)))) (by decide)⟩)))
  exact zero_ne_one (congrFun (first.trans second.symm) 0)

/-! ## Local search -/

/-- Every instance has a solution, namely a string of the highest value. -/
theorem LocalSearch.exists_isOptimum (I : LocalSearch) : ∃ x, I.IsOptimum x :=
  (Finite.exists_max fun x => num (I.value.run x)).imp fun _ best => best _

end NashFromLpn
