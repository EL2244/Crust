import Vrf.Symmetric.Pins.Main
/-! # The cases of the pins occur -/
noncomputable section
namespace Vrf.Symmetric.Pins.Witness
open Classical Common Vrf.Core Function
open Vole (val)

abbrev Bit : Unit → Type := fun _ => Bool
/-- The key is a bit, the public key reads a hashed bit d, the keys in O d open it, and the value is the key plus a hashed bit. -/
@[reducible] def coin (O : Bool → Bool → Prop) : Frame Bit Bit Bool Bool :=
  ⟨Bool, Bool, Bool, Bool, Bool, Bool, Unit, (false, ·) <$> left (call ()), id, fun _ => left (call ()), fun _ _ => call (),
    fun _ _ _ => pure (), fun _ => O, xor, fun _ k => pure k, fun _ _ => trivial, fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ => trivial⟩
/-- The proof is the witness. -/
def told {S : Type} (rel : S → Bool → Prop) : Nizk.System rel Bit Bool Bool :=
  { prove := fun _ w => pure (some w), verify := fun s w => pure (rel s w), once := False, σ := Unit, start := (), set := fun _ _ => none,
    simulate := fun _ u => pure (none, u), secret := id, guess := fun _ _ => [], extract := fun _ _ w => some w }
/-- A claim on some frame on bits, with a proof system, a table and a statement. -/
def Some (C : (F : Frame Bit Bit Bool Bool) → ((c : Unit ⊕ Unit) → Two Bit Bit c) → F.PK → F.In → F.Val → Prop) : Prop :=
  ∃ (F : Frame Bit Bit Bool Bool) (rel : F.St → Bool → Prop) (_ : Nizk.System rel Bit Bool Bool) (g pk x y : _), C F g pk x y
/-- A public key has one opening that gives the stated value, or none, or two with different values. -/
def Openings : Prop :=
  (Some fun F g pk x y => ∃ k, let s := stated F g pk x y; F.opens pk s.d k ∧ ¬ val g (F.twice pk) ∧ y = F.fn k s.h) ∧
  (Some fun F g pk x y => ∀ k, ¬ F.opens pk (stated F g pk x y).d k) ∧
  Some fun F g pk x y => ∃ k k', let s := stated F g pk x y; F.opens pk s.d k ∧ F.opens pk s.d k' ∧ F.fn k s.h ≠ F.fn k' s.h
theorem openings : Openings :=
  let g : (c : Unit ⊕ Unit) → Two Bit Bit c := fun | .inl _ | .inr _ => true
  ⟨⟨coin Eq, _, told fun _ _ => True, g, false, false, false, true, rfl, fun ⟨_, _, n, a, b⟩ => n (congrArg xor (a.symm.trans b)), rfl⟩,
    ⟨coin fun _ _ => False, _, told fun _ _ => True, g, false, false, false, fun _ => id⟩,
    coin fun _ _ => True, _, told fun _ _ => True, g, false, false, false, false, true, trivial, trivial, by decide⟩
/-- An input and a value in the games on its key, for one owner and for a crowd of one. -/
def entry : (coin Eq).keyed.values.guessing.Entry := true
def out : (coin Eq).keyed.values.guessing.Out := true
def crowdOut : ((coin Eq).keyed.crowd 1).values.guessing.Out := true
/-- A function under a key has two inputs, two public keys and two values, and its key generation gives one public key. -/
theorem keyed_met : ∃ C : Keyed (Unit ⊕ Unit) (Two Bit Bit) Bool, (∃ x x' : C.In, x' ≠ x) ∧ (∃ y y' : C.Val, y' ≠ y) ∧
    (∃ (pk : Fin 1 → C.PK) (p : C.PK), Injective pk ∧ ∀ j, pk j ≠ p) ∧ ∃ p, Leaves (·.1 = p) C.keygen :=
  ⟨(coin Eq).keyed, ⟨false, true, by decide⟩, ⟨false, true, by decide⟩, ⟨fun _ => false, true, injective_of_subsingleton _, fun _ => Bool.false_ne_true⟩,
    false, fun _ => rfl⟩
end Vrf.Symmetric.Pins.Witness
