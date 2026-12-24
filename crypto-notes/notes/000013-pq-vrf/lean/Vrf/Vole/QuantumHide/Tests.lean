import Vrf.Vole.QuantumHide.Witness
/-! # Tests that a simulator makes itself: a key of 128 bits with one wire -/
noncomputable section
namespace Vrf.Vole.QHide
open Classical Common Gadget Fintype Witness
abbrev Key := Bits (Fin 128)
abbrev wired := G.lean (Fin 128) Unit Empty (Bits (Fin 136)) 8 4
/-- The offset is the key s, and the wire is the product of its first two bits. The statement zero has no constraint on the key. -/
abbrev gate : Rel G.K (Fin 128 ⊕ Unit) Empty := plain (St := Key) (NQ := Option (Fin 128)) (NH := Empty)
  (fun s k x => k.elim (x (.inr ()) - x (.inl 0) * x (.inl 1)) fun k => if s = 0 then 0 else x (.inl k) - algebraMap F2 G.K (s k)) fun _ => nofun
def wires (δ : Key) : Bits wired.Wit := Sum.elim δ fun _ => δ 0 * δ 1
theorem gate_holds (s : Key) (a) (w : Bits wired.Wit) : gate.Holds (s, a) w ↔ w = wires (w ∘ .inl) ∧ (s = 0 ∨ w ∘ .inl = s) := by
  have inj := (algebraMap F2 G.K).injective
  refine ⟨fun h => ⟨funext fun | .inl _ => rfl | .inr () => inj ((sub_eq_zero.1 ((h nofun).1 .none)).trans (map_mul ..).symm),
    or_iff_not_imp_left.2 fun n => funext fun k => inj (sub_eq_zero.1 ((if_neg n).symm.trans ((h nofun).1 (some k))))⟩,
    fun ⟨a, b⟩ _ => ⟨fun | .none => sub_eq_zero.2 ((congrArg _ (congrFun a (.inr ()))).trans (map_mul ..)) | some k => ?_, fun _ _ => nofun⟩⟩
  show ite _ _ _ = _
  split
  · rfl
  · next n => exact sub_eq_zero.2 (congrArg (algebraMap F2 G.K) (congrFun (b.resolve_left n) k))
/-- The premises of TestsPublic hold at each nonzero key, though the cut is not one to one and the statement zero has two witnesses. A
test then passes just at the key. -/
theorem tests_met (s : Key) (hs : s ≠ 0) (Z : Type) (V : Z → Type) :
    let wit : Wits (S := wired) gate fun _ : Empty => Unit := fun s : Key => pure (if s = 0 then .none else some (wires s, (), fun _ _ => ()))
    wit.Valid ∧ (∀ a w, gate.Holds (s, a) w → wires (wired.cut w) = w) ∧
    (∀ a w w', gate.Holds (s, a) w → gate.Holds (s, a) w' → wired.cut w = wired.cut w') ∧ ¬ Function.Injective wired.cut ∧
    (∀ a, gate.Holds ((0 : Key), a) (wires 0) ∧ gate.Holds ((0 : Key), a) (wires 1)) ∧
    ∀ δ, wit.answer (V := V) (.test s δ) = pure (if s = δ then some (wires s) else .none) := by
  refine ⟨fun s => ⟨trivial, fun y hy => ?_⟩, fun a w h => ((gate_holds ..).1 h).1.symm, fun a w w' h h' =>
    (((gate_holds ..).1 h).2.resolve_left hs).trans (((gate_holds ..).1 h').2.resolve_left hs).symm,
    fun i => zero_ne_one (congrFun (@i 0 (Sum.elim 0 1) rfl) (.inr ())), fun a => ⟨(gate_holds ..).2 ⟨rfl, .inl rfl⟩, (gate_holds ..).2 ⟨rfl, .inl rfl⟩⟩,
    fun δ => ?_⟩
  · obtain ⟨n, e⟩ := Option.ite_none_left_eq_some.1 hy
    cases e; exact ⟨(gate_holds ..).2 ⟨rfl, .inr rfl⟩, fun _ => n⟩
  · simp only [Wits.answer, if_neg hs]; rfl
end Vrf.Vole.QHide
