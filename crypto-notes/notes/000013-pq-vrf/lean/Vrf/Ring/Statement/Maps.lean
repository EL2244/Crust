import Vrf.Ring.Statement.Circuit
/-! # The maps "in" and "out" of the Ascon mode (proofs.md, section 3) -/
namespace Vrf.Ring
open Vrf.Ascon

/-- Keys of 160 bits, as a group. -/
abbrev KeyBits := Lane (ZMod 2) × Lane (ZMod 2) × (Fin 32 → ZMod 2)
def KeyBits.key (k : KeyBits) : Key (ZMod 2) := ⟨k.1, k.2.1, k.2.2⟩
def inMap : KeyBits →+ State (ZMod 2) := .mk' (fun k => k.key.in) fun a b => by
  ext i j; fin_cases i <;> simp [Key.in, KeyBits.key, inLanes, half]; split_ifs <;> simp
def outMap : KeyBits →+ State (ZMod 2) := .mk' (fun k => k.key.out) fun a b => by
  simp only [Key.out, ← lin_add]; congr 1; ext i j; fin_cases i <;> simp [KeyBits.key, outLanes]
/-- "in" is injective on 160 bits, "out" has a kernel of 2^32 keys, and F is the mode of section 3 on Ascon's permutation. -/
def MapsFit : Prop := Fintype.card KeyBits = 2 ^ 160 ∧ Fintype.card (State (ZMod 2)) = 2 ^ 320 ∧
  Function.Injective inMap ∧ Nat.card outMap.ker = 2 ^ 32 ∧ ∀ k h, asconF k.key h = P (h + inMap k) + outMap k

end Vrf.Ring
