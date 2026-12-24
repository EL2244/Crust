import PolynomialFactoring.Arithmetic.Coordinates

/-!
# The fields of the theorem

Elsewhere the fields are arbitrary effective ones. Here they are the integers modulo `p`, written in binary. The codes
that the algorithm works with are then the strings of `Definitions.lean`.
-/

noncomputable section

namespace PolynomialFactoring

open Complexity Polynomial

namespace BinaryResidues

/-- A residue is coded by its least representative, in binary. -/
scoped instance (priority := high) {p : ℕ} [NeZero p] : Coded (ZMod p) :=
  .comap (fun x : ZMod p => Binary.mk x.val) fun _ _ h => ZMod.val_injective p (Binary.mk.inj h)

end BinaryResidues

open BinaryResidues

section Codes

variable {p : ℕ} [NeZero p] {h : (ZMod p)[X]}

theorem enc_map_eq {β γ : Type} [Coded β] [Coded γ] {write : β → γ} (same : ∀ b, enc (write b) = enc b) (l : List β) :
    enc (l.map write) = enc l :=
  congrArg Tree.ofList (by rw [List.map_map]; exact List.map_congr_left fun b _ => same b)

theorem enc_writeModP (g : (ZMod p)[X]) : enc (writeModP g) = enc g :=
  enc_map_eq (write := fun c : ZMod p => Binary.mk c.val) (fun _ => rfl) g.coeffList

theorem enc_writeElement (monic : h.Monic) (x : AdjoinRoot h) : enc (writeElement monic x) = enc x :=
  (enc_writeModP _).trans (congrArg enc (remainder_eq monic x).symm)

theorem enc_writePolynomial (monic : h.Monic) (f : (AdjoinRoot h)[X]) : enc (writePolynomial monic f) = enc f :=
  enc_map_eq (enc_writeElement monic) f.coeffList

end Codes

section PrimeFields

variable {α : Type} {e : α → Tree} {p : α → ℕ} [∀ a, Fact (p a).Prime]

/-- The integers modulo a prime that is given in binary are effective. -/
theorem Effective.zmod (hp : BTime e p) : Effective e fun a => ZMod (p a) := by
  have bounded : Bounded e fun a => ZMod (p a) :=
    let ⟨b, hb, le⟩ := SmallIf.le_binary hp
    ⟨b, hb, fun a x => le a ⟨x.val⟩ x.val_lt.le⟩
  have pair := PTime.var (e := e) (ι := fun a => ZMod (p a) × ZMod (p a))
  have left : BTime (ext e fun a => ZMod (p a) × ZMod (p a)) fun x => x.2.1.val := pair.fst
  have right : BTime (ext e fun a => ZMod (p a) × ZMod (p a)) fun x => x.2.2.val := pair.snd
  have cast {n : α → ℕ} (hn : BTime e n) : PTime e fun a => (n a : ZMod (p a)) :=
    (hn.modNat hp).congr fun a => ZMod.val_natCast (p a) (n a)
  refine ⟨fun _ => inferInstance, hp.congr fun a => by rw [Nat.card_eq_fintype_card, ZMod.card],
    ⟨bounded, (cast (.const 0)).congr (by simp), ?_⟩, ⟨bounded, (cast (.const 1)).congr (by simp), ?_⟩,
    (cast (hp.subNat (.const 1))).congr fun a => by simp [Nat.cast_sub (Fact.out : (p a).Prime).one_le]⟩
  · exact ((left.addNat right).modNat hp.weaken).congr fun x => ZMod.val_add x.2.1 x.2.2
  · exact ((left.mulNat right).modNat hp.weaken).congr fun x => ZMod.val_mul x.2.1 x.2.2

end PrimeFields

end PolynomialFactoring
