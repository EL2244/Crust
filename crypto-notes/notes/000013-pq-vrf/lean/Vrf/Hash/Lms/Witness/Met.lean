import Vrf.Hash.Lms.Main
import Vrf.Hash.ChainTree.Witness.Met
/-! # Two accepted signatures with different values of K exist under a hash with collisions -/
noncomputable section
namespace Vrf.Hash.Lms.Witness
open Classical Common Vrf.Hash.ChainTree.Witness
variable {Sg Msg : Type} (s : Shape)
/-- Steps keep their value, K is the end of the first chain, and all else is 0. -/
def flat : Point s.p Sg Msg → Node | .step _ _ _ _ x => x | .pub _ _ y => y ⟨0, s.hp.1⟩ | _ => 0
theorem extract_flat (id q) (msg : Sg) (x p) : extractI s (flat (Msg := Msg) s) id q (msg, 0, fun _ => x, p) = x :=
  (congrFun (each_id _) _).trans ((walkI_const _root_.id ..).trans (congrFun (Function.iterate_id _) x))
/-- Under this hash each value is the K of an accepted signature, at each shape and leaf. -/
theorem twice (Sg Msg : Type) (s : Shape) (q) (m : Msg) (msg : Sg) (x) : let π : Proof s Sg := (msg, 0, fun _ => x, List.replicate s.h 0)
    verify s (M := Id) (flat s) 0 q m π ≠ none ∧ extract s (M := Id) (flat (Msg := Msg) s) (Table.Key.salt 0) q π = x :=
  ⟨fun n => (nomatch n.symm.trans ((verify_some s (flat s) (pk := 0) (q := q) (m := m) (π := (msg, 0, fun _ => x, List.replicate s.h 0))).2
    ⟨List.length_replicate, climb_zero (fun _ _ _ _ => rfl) .., rfl⟩)), extract_flat ..⟩
end Vrf.Hash.Lms.Witness
