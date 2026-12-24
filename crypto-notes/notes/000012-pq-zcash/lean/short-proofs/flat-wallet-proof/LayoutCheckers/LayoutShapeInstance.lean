import LayoutCheckers.DumpClosedTheorems
import ConcreteInstances
/-! Every layout has a shape whose table is the one read off it, at the sizes of the test circuit. -/
set_option autoImplicit false
namespace LayoutChecks
open TowerField CompiledCircuits SampledLists SampledLists.BuiltInstances SampledLists.BuiltInstances.Concrete SampledLists.MaskedFront
/-- the hypothesis on the shape in on_iid and on_file, for any layout, public words and places of the cells -/
theorem layout_shape {X : Type} (b : ByteArray) (sel : Bool) (Cn hc : ℕ) (xs : X → ℕ → K)
    (cl : Cube hc × Fin (parse b).RD → Fin 64 → Option ((Fin 174 × Fin (2 ^ 5) × Fin 9) × I128)) :
    ∃ (a : Aux K128 (Fin 174 × Fin (2 ^ 5) × Fin 9) sel (parse b).NI hc)
      (S : Shape F32 K128 (GG sel) (Fin (parse b).RD) (Fin 64) (Fin 64) (Fin 174) X I128 (parse b).NI hc 5 9),
      S.cl = cl ∧ ∀ st, S.τ st = tabOf b _ a Cn (xs st) := by
  obtain ⟨a⟩ := aux_ex (E := K128) (Pp := Fin 174 × Fin (2 ^ 5) × Fin 9) (sel := sel) (hc := hc) (rankK hF hK) (parse b).NI
  obtain ⟨S⟩ := shape_ex (G := Unit) (Row := Unit) (Z := Unit) (X := X) (l := 0) (hc := 0) (m := 5) (n := 9) hF hK
    (by norm_num) (4 : Fin 174)
  exact ⟨a, shapeOf a xs { S with τ0 := tabOf b _ a Cn 0, pub := 0, cl := cl } Cn, rfl, fun _ => rfl⟩
end LayoutChecks
#print axioms LayoutChecks.layout_shape
