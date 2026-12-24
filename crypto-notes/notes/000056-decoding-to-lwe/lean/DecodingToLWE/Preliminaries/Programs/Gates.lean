import DecodingToLWE.Preliminaries.Programs.Wire

/-! # Gates

The primitives of a reduction are arbitrary maps between small sets, even randomized ones. As in Section 6.1, a circuit looks
them up in a table. In particular they include arithmetic with a polynomial modulus. -/

noncomputable section
namespace DecodingToLWE
open Classical
open Fintype (card)

/-- Randomized gates from at most two cells to one cell, with at most `L` possible inputs and outputs. -/
def gates (L : ℕ) : Prims := fun X Y _ _ _ c =>
  Finite X ∧ Finite Y ∧ Nat.card X ≤ L ∧ Nat.card Y ≤ L ∧ cells X ≤ 2 ∧ cells Y ≤ 1 ∧ 1 ≤ c

namespace Gates
variable {L L₀ c : ℕ} {X Y : Type} [Layout X] [Layout Y]

theorem larger {f : X → Law Y} (h : L₀ ≤ L) : gates L₀ X Y f c → gates L X Y f c
  | ⟨finiteX, finiteY, inputs, outputs, rest⟩ => ⟨finiteX, finiteY, inputs.trans h, outputs.trans h, rest⟩

theorem mono {f : X → Law Y} (p : Prog (gates L₀) f c) (h : L₀ ≤ L) : Prog (gates L) f c :=
  (Within.of_prims (B := gates L₀) (B' := gates L) fun _ _ _ _ _ _ => larger h).lift p

section
variable {A A' C : Type} [Fintype A] [Fintype A'] [Fintype C]

theorem prog (f : A → Law C) (inputs : card A ≤ L) (outputs : card C ≤ L) : Prog (gates L) f 1 :=
  .prim ⟨inferInstance, inferInstance, by rwa [Nat.card_eq_fintype_card], by rwa [Nat.card_eq_fintype_card], by simp, le_rfl,
    le_rfl⟩

theorem fn (f : A → C) (inputs : card A ≤ L) (outputs : card C ≤ L) : Fn (gates L) f 1 := prog _ inputs outputs

theorem fn₂ (f : A × A' → C) (inputs : card A * card A' ≤ L) (outputs : card C ≤ L) : Fn (gates L) f 1 :=
  .prim ⟨inferInstance, inferInstance, by rwa [Nat.card_eq_fintype_card, Fintype.card_prod], by rwa [Nat.card_eq_fintype_card],
    le_rfl, le_rfl, le_rfl⟩

end

theorem le_of_sq {q : ℕ} (h : q ^ 2 ≤ L) : q ≤ L := (Nat.le_self_pow two_ne_zero q).trans h

theorem ring (R : Type) [Ring R] [Fintype R] (h : card R ^ 2 ≤ L) (two : 2 ≤ L) : Arith (gates L) R :=
  have inputs : card R * card R ≤ L := sq (card R) ▸ h
  have outputs := le_of_sq h
  ⟨fn₂ _ inputs outputs, fn₂ _ inputs outputs, fn₂ _ inputs outputs, fn₂ _ inputs (by simpa using two)⟩

theorem group (G : Type) [AddCommGroup G] [Fintype G] (h : card G ^ 2 ≤ L) (pos : 1 ≤ c) : Adds G (gates L) c :=
  have inputs : card G * card G ≤ L := sq (card G) ▸ h
  Adds.le ⟨fn₂ _ inputs (le_of_sq h), fn₂ _ inputs (le_of_sq h), le_rfl⟩ pos

theorem arith (q : ℕ) [NeZero q] (h : q ^ 2 ≤ L) (two : 2 ≤ L) : Arith (gates L) (ZMod q) := ring _ (by rwa [ZMod.card]) two

theorem bits (h : 4 ≤ L) : Arith (gates L) (ZMod 2) := arith 2 h (by omega)

theorem adds (q : ℕ) [NeZero q] (h : q ^ 2 ≤ L) (pos : 1 ≤ c) : Adds (ZMod q) (gates L) c := group _ (by rwa [ZMod.card]) pos

theorem addsVec (r : Type) [Fintype r] (q : ℕ) [NeZero q] (h : q ^ 2 ≤ L) (size : 2 * card r ≤ c) :
    Adds (r → ZMod q) (gates L) c := ((adds q h le_rfl).array r).le (by omega)

theorem fnMod {a b : ℕ} [NeZero a] [NeZero b] (f : ZMod a → ZMod b) (ha : a ≤ L) (hb : b ≤ L) (pos : 1 ≤ c) : Fn (gates L) f c :=
  (fn f (by rwa [ZMod.card]) (by rwa [ZMod.card])).le pos

end Gates
end DecodingToLWE
