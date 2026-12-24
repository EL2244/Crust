import Ledger.Toy
/-! On the toy chain at δ = 1, each bound of the pruned validator is exact: with names, roots, frontiers or mints dropped one block early, the verdicts leave those of the full validator. -/
set_option maxRecDepth 100000
namespace WitnessLedger.Toy
open Par Tm
/-- St.step, and then drop (a, b, c, d) blocks early. -/
def early (δ a b c d : ℕ) (s : St P) (o : Op P) : St P × Bool := let u := s.step δ o
  ({u.1 with held := u.1.held.filter fun x => u.1.hi + 1 + a < (P.era x.1 + 1) * P.E + P.γ + P.Λ + δ
             roots := u.1.roots.filter fun x => u.1.hi + b < x.1 + P.Λ + δ
             fronts := u.1.fronts.filter fun x => u.1.hi + c ≤ x.1 + δ
             ms := u.1.ms.filter fun x => u.1.hi + d ≤ x.t + P.mat + δ}, u.2)
def fm (l a b : ℕ) : P.Form := ⟨⟨0, 2, 1, 0, [], [1], [z 1], []⟩, l, 1, z 2, fun i => a + i, fun i => if P.pb l then b + i else 0, []⟩
def skip : Op P := .apply [] [] fun _ => true
def put (g : P.Form) : Op P := .apply [g] [] fun _ => true
/-- The root that the statement shows is the one at anchor l on a chain with one mint in block t. -/
def sees (l t : ℕ) : Op P := .apply [fm l 70 80] [] fun xs => xs.all fun x => num x.rt == num (root (P := P) [] (minted t mint) l)
def differ (a b c d : ℕ) (ops : List (Op P)) : Prop := verdicts (early 1 a b c d) P.st0 ops ≠ verdicts (fullStep 1) (0, 0, [], []) ops
theorem differ_of {a b c d ops} (h : verdicts (early 1 a b c d) P.st0 ops ≠ verdicts (St.step 1) P.st0 ops) : differ a b c d ops :=
  fun e => h (e.trans (same_verdicts 1 ops _ _ _ (rep0 1)).symm)
/-- A name of epoch 0 is shown again in block 6, after an undo from length 7: a double spend is accepted. -/
def twice : List (Op P) := put (fm 0 10 20) :: List.replicate 6 skip ++ [.undo, put (fm 4 10 30)]
theorem names : differ 1 0 0 0 twice := differ_of (by decide +kernel)
theorem twice_mined : verdicts (early 1 1 0 0 0) P.st0 twice = List.replicate 9 true := by decide +kernel
theorem roots : differ 0 1 0 0 (List.replicate 7 skip ++ [.undo, put (fm 4 10 30)]) := differ_of (by decide +kernel)
theorem fronts : differ 0 0 1 0 [.apply [] mint fun _ => true, skip, skip, .undo, skip, sees 3 0] := differ_of (by decide +kernel)
theorem mints : differ 0 0 0 1 [.apply [] mint fun _ => true, skip, .undo, skip, sees 2 0] := differ_of (by decide +kernel)
/-- With no shift nothing changes, and the double spend is refused. -/
theorem control : verdicts (early 1 0 0 0 0) P.st0 twice = List.replicate 8 true ++ [false] := by decide +kernel
end WitnessLedger.Toy
#print axioms WitnessLedger.Toy.names
#print axioms WitnessLedger.Toy.mints
