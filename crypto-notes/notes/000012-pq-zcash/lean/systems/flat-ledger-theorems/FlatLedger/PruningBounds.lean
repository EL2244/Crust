import FlatLedger.Statements
/-! The bounds of the pruned validator are exact, and prune_agree covers a change of branch that keeps the timing. -/
set_option maxRecDepth 100000
namespace FlatLedger.Toy
open Par Tm
def early {P : Par Tm} (δ a b c : ℕ) (s : St Tm) (o : Op P) : St Tm × Bool := let u := s.step δ o
  ({u.1 with held := u.1.held.filter fun x => u.1.hi + 1 + a < (P.era x.1 + 1) * P.E + P.γ + P.Λ + δ
             roots := u.1.roots.filter fun x => u.1.hi + b < x.1 + P.Λ + δ
             fronts := u.1.fronts.filter fun x => u.1.hi + c ≤ x.1 + δ}, u.2)
def fm (br l a b : ℕ) : P.Form := ⟨⟨2, 0, [br], [z 1], [], 0, 0⟩, l, 1, z 2, fun i => a + i, fun i => if P.pb l then b + i else 0⟩
def skip : Op P := .apply [] fun _ => true
def put (g : P.Form) : Op P := .apply [g] fun _ => true
def differ (a b c : ℕ) (ops : List (Op P)) : Prop := verdicts (early 1 a b c) P.st0 ops ≠ verdicts (fullStep 1) (0, 0, []) ops
theorem differ_of {a b c ops} (h : verdicts (early 1 a b c) P.st0 ops ≠ verdicts (St.step 1) P.st0 ops) : differ a b c ops :=
  fun e => h (e.trans (MainResults.prune_agree 1 ops).1.symm)
def twice : List (Op P) := put (fm 0 0 10 20) :: List.replicate 6 skip ++ [.undo, put (fm 0 4 10 30)]
theorem names : differ 1 0 0 twice := differ_of (by decide +kernel)
theorem roots : differ 0 1 0 (List.replicate 7 skip ++ [.undo, put (fm 0 4 10 30)]) := differ_of (by decide +kernel)
theorem fronts : differ 0 0 1 [put (fm 0 0 10 20), skip, .undo, skip, .apply [fm 0 2 30 40] fun xs => xs.all (·.rt = root [⟨0, fm 0 0 10 20⟩])] :=
  differ_of (by decide +kernel)
theorem control : verdicts (early 1 0 0 0) P.st0 twice = List.replicate 8 true ++ [false] := by decide +kernel
/-- Branch 0 dies at height 6, and branch 1 starts there with a larger capacity. -/
abbrev P2 : Par Tm := {P with cap := fun r _ _ => if r = [0] then some 0 else some 2, ok := fun t s => s.rest = [if t < 6 then 0 else 1]}
def fm2 (br l a b : ℕ) : P2.Form := ⟨⟨2, 0, [br], [z 1], [], 0, 0⟩, l, 1, z 2, fun i => a + i, fun i => if P.pb l then b + i else 0⟩
/-- A version of branch 0; at 6 the old branch is refused, a name from before the start is refused, a new one passes; an undo revives branch 0. -/
theorem two_branches : verdicts (fullStep 2) (0, 0, []) (.apply [fm2 0 0 10 20] (fun _ => true) :: List.replicate 5 (.apply [] fun _ => true) ++
    ([fm2 0 4 30 40, fm2 1 4 10 40, fm2 1 4 30 40].map fun g => .apply [g] fun _ => true) ++ [.undo, .undo, .apply [fm2 0 4 30 40] fun _ => true]) =
    List.replicate 6 true ++ [false, false, true, true, true, true] :=
  (MainResults.prune_agree 2 _).1.symm.trans (by decide +kernel)
end FlatLedger.Toy
