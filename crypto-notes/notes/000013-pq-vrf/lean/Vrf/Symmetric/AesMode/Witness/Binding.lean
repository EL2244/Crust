import Vrf.Symmetric.AesMode.Proof.Game
import Vrf.Symmetric.AesSum.Witness.Binding
/-! # The key that binds is the key of this function -/
noncomputable section
namespace Vrf.Symmetric.AesMode.Witness
open Classical Common Vrf.Core Setting
open Vrf.Math (Bits)

/-- The two values of the public key. -/
def Pair : Prop := ∀ (C : Setting) g E k s, fixed (tables g E) (C.pair k s) = .pure
  (E (.inr (C.base s false).1) ((C.base s false).2 + k) + k, E (.inr (C.base s true).1) ((C.base s true).2 + k) + k)
/-- Blocks and the cipher keys of the public key have 128 bits. Call i has the cipher key a s i and the offset b s i. -/
@[reducible] def bound (A In : Type) [Fintype A] [Nonempty A] {S : Type} [Fintype S] [Nonempty S] (a b : S → Fin 2 → Bits 128) :
    Setting :=
  { X := Bits 128, A, A' := Bits 128, Seed := S, In, xor := fun x => funext fun i => CharTwo.add_self_eq_zero (x i),
    base s i := (a s (if i then 1 else 0), b s (if i then 1 else 0)) }
/-- Keys.modeKey says that two keys give the two values. -/
def SameKey : Prop := ∀ (A In S : Type) [Fintype A] [Nonempty A] [Fintype S] [Nonempty S] (a b : S → Fin 2 → Bits 128) g E s
  (y : Fin 2 → Bits 128), Keys.modeKey (fun x => E (.inr x)) (a s) (b s) y ↔
    Keys.Twice fun k => fixed (tables g E) ((bound A In a b).pair k s) = .pure (y 0, y 1)
theorem keys : Pair ∧ SameKey := ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ a b _ E s y => iff_of_eq (congrArg Keys.Twice (funext fun k =>
  propext (Iff.trans (by simp [Fin.forall_fin_two, add_comm k])
    (AesSum.Witness.pure_iff (a := (E (.inr (a s 0)) (b s 0 + k) + k, E (.inr (a s 1)) (b s 1 + k) + k))).symm)))⟩
end Vrf.Symmetric.AesMode.Witness
