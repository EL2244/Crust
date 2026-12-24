import PrunedLedger.StepBox
/-! Definitions for the box result for one side: any chains, Corrupt, view, cache, repeated nullifiers. -/
namespace PrunedLedger.M
variable {U : Nat} (P : Rows) (T : Table) (S' : Scheme Nat) (dc : Nat)
/-- at the end the adversary names a box -/
inductive Adv1 (U : Nat) | out (b : Bx) | ask (c : Call) (k : Nat → Adv1 U) | move (m : Move U) (k : Reply → Adv1 U)
def zOf : Move U → List Nat | .plan _ _ (.fresh i) => [i] | _ => []
def Plain (used : List Nat) : Move U → Prop
  | .job .. | .jobS .. | .press _ | .steal _ => False | .plan _ _ z => ∃ i ∉ used, z = .fresh i | _ => True
/-- no job, request or Steal; each plan has a new z -/
def Adv1.Free : Adv1 U → List Nat → Prop
  | .out _, _ => True | .ask _ k, u => ∀ v, (k v).Free u | .move m k, u => Plain u m ∧ ∀ r, (k r).Free (zOf m ++ u)
def Bx.note (b : Bx) : Move U → Reply → Bx
  | .release p .., .form Y an => { b with rel := (p, Y, an) :: b.rel }
  | .plan .., .words os => { b with ots := os ++ b.ots } | _, _ => b
def askA : List Call → (Hash Nat → Adv U) → Adv U
  | [], k => k fun _ _ => 0
  | c :: D, k => .ask c fun v => askA D fun H => k fun t a => if (t, a) = c then v else H t a
/-- b is reached from the true releases and ot with no break, and a chain derived from it holds a form that is no
copy, with a released descriptor or a word that is neither 0 nor a listed answer -/
def Won (t : Bx) (H : Hash Nat) (b : Bx) : Prop := b.rel ⊆ t.rel ∧ b.ots ⊆ t.ots ∧ Clean H b.L ∧ Reach P T S' dc H b ∧
  ∃ c ch, Derived P T (on H b.L) b c ch ∧ ∃ x ∈ forms ch, (∃ w ∈ x.2.eff.A ++ x.2.shows ++ [x.2.cms],
    w ∈ t.rel.flatMap (·.2.1.eff.A) ∨ w ∉ 0 :: b.L.map (·.val H)) ∧ ¬ Copy b x.2
open Classical in
/-- the adversary as an Adv; t keeps the releases and the ot -/
noncomputable def Adv1.run : Adv1 U → Bx → Adv U
  | .out b, t => askA b.L fun H => .out (Won P T S' dc t H b)
  | .ask c k, t => .ask c fun v => (k v).run t | .move m k, t => .move m fun r => (k r).run (t.note m r)
end PrunedLedger.M
