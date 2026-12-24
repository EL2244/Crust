import QuantumSponge.Definitions.Circuits

/-! # One hash function, or a few

The circuits are built once, for a fixed number of sponges that share a permutation. A single sponge is the main case. -/

noncomputable section
namespace QuantumSponge.Circuit
open Shared.Quantum

/-- The hash functions that circuits may query. A message is a bit string for one member, and a kind of gate is a member and a width. -/
class Family : Type 1 where
  (Member Message Kind : Type)
  [fintype : Fintype Member]
  message : Message ≃ Member × List Bit
  kind : Kind ≃ Member × ℕ

export Family (Member Message)

namespace Family

@[reducible] def single : Family where
  Member := Unit
  Message := List Bit
  Kind := ℕ
  message := (Equiv.punitProd _).symm
  kind := (Equiv.punitProd _).symm

@[reducible] def indexedBy (ι : Type) [Fintype ι] : Family where
  Member := ι
  Message := ι × List Bit
  Kind := ι × ℕ
  message := .refl _
  kind := .refl _

variable [Family]

instance : Fintype Member := fintype

abbrev size : ℕ := Fintype.card Member

/-- The random oracle of the member `g`. -/
def oracle (H : Hash Message) (g : Member) : Hash (List Bit) := fun x => H (message.symm (g, x.1), x.2)

/-- The hash gates, if the member `g` has hashes of `d g` bits. -/
def gate (d : Member → ℕ∞) (H : Hash Message) (a : Kind) : Op (HashQubits (kind a).2 → Bool) :=
  hashGate (d (kind a).1) (oracle H (kind a).1) (kind a).2

end Family

/-- The lengths of the hashes, for each choice of the parameters. -/
class Lengths [Family] (P : Type) : Type where
  hashLength : P → Member → ℕ∞

export Lengths (hashLength)

end QuantumSponge.Circuit
