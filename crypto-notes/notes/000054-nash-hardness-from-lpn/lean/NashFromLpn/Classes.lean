import NashFromLpn.Statements
import Shared.Complexity.PolyTime.Circuit.Netlist
import Shared.Complexity.PolyTime.Tactic
import Shared.Cryptography.Noise.Sampling

/-!
# End-of-Metered-Line lies in PPAD ∩ PLS

This is an observation of Hubáček and Yogev. Forgetting the meter leaves an instance of End-of-Line. Forgetting the predecessors
leaves an instance of local search, in which one climbs toward higher readings of the meter.
-/

noncomputable section
namespace NashFromLpn
open Complexity Cryptography

namespace MeteredLine

section
variable {α : Type} {e : α → Tree} {I : α → MeteredLine} {x : ∀ a, Str (I a).n} (hI : PTime e I) (hx : PTime e x)
include hI hx

private theorem btime_meter : BTime e fun a => (I a).meter (x a) :=
  .minNat (Noise.btime_num (by polytime) (by polytime)) (by polytime)

/-- To check a solution, look at the vertex and at its two neighbors. -/
private theorem pdec_isSolution : PDec e fun a => (I a).IsSolution (x a) := by
  have here := btime_meter hI hx
  have next := btime_meter (x := fun a => (I a).succ.run (x a)) hI (by polytime)
  have previous := btime_meter (x := fun a => (I a).pred.run (x a)) hI (by polytime)
  have const (k : ℕ) : BTime e fun _ => k := PTime.btime (.const k)
  have nonzero : PDec e fun a => x a ≠ 0 := by polytime
  have loose : PDec e fun a => (I a).IsEnd (x a) := by polytime
  have restart := nonzero.and (PDec.eqBinary here (const 1))
  have forward := (PDec.ltBinary (const 0) here).and (PDec.neBinary next (here.addNat (const 1)))
  have backward := (PDec.ltBinary (const 1) here).and (PDec.neBinary previous (here.subNat (const 1)))
  exact loose.or (restart.or (forward.or backward))

end

theorem checkable : Checkable IsSolution :=
  PDec.polyDecidable <|
    pdec_isSolution (e := enc) (I := fun p : Σ I : MeteredLine, Str I.n => p.1) (x := fun p => p.2) (by ptime) (by ptime)

theorem inPPAD : InPPAD IsSolution :=
  ⟨checkable, toLine, fun _ x => x, by polytime, by unfold Efficient; polytime, fun _ _ => .inl⟩

/-- A vertex with the reading 0 has the source as a better neighbor. At any other local optimum the meter fails to go up. -/
theorem inPLS : InPLS IsSolution := by
  obtain ⟨neighbor, written, run⟩ := PTime.exists_netlist (e := enc)
    (f := fun (I : MeteredLine) x => if I.meterCircuit.run x = 0 then 0 else I.succ.run x) (by polytime) (by polytime)
      (by polytime)
  refine ⟨checkable, fun I => ⟨I.n, I.n + 1, neighbor I, I.meterCircuit⟩, fun _ x => x, by polytime,
    by unfold Efficient; polytime, fun I (x : Str I.n) optimum => ?_⟩
  have zero : num (0 : Str (I.n + 1)) = 0 := by simp [num]
  simp only [LocalSearch.IsOptimum, run] at optimum
  split_ifs at optimum with off_line
  · simp [I.start, off_line, zero] at optimum
  · have := num_injective.ne off_line
    have := Nat.two_pow_pos I.n
    exact .inr (.inr (.inl (by simp only [meter]; omega)))

end MeteredLine

theorem metered_line_in_ppad_and_pls : MeteredLineInPPADAndPLS := ⟨MeteredLine.inPPAD, MeteredLine.inPLS⟩

end NashFromLpn
