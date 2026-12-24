import Vrf.Symmetric.AesSum.Proof.Game
import Vrf.Symmetric.Keys.Statement.Calls
/-! # The key that binds is the key of this function -/
noncomputable section
namespace Vrf.Symmetric.AesSum.Witness
open Classical Common Vrf.Core Setting
open Vrf.Math (Bits)

/-- The oracles of Keys.SumKey: an ideal cipher on 128 bits, and the hash c of seeds as a side oracle that reads a draw of τ. -/
@[reducible] def bound {Ω S : Type} [Fintype S] [Nonempty S] (In : Type) (τ : PMF Ω) (c : Ω → S → Bits 128) : Setting where
  Q := (Bits 128 × Bool × Bits 128) ⊕ S
  R := Two (fun _ => Bits 128) fun _ => Bits 128
  Ω := (Bits 128 → Equiv.Perm (Bits 128)) × Ω
  K := Bits 128
  X := Bits 128
  Seed := S
  In := In
  xor := fun x => funext fun i => CharTwo.add_self_eq_zero (x i)
  τ := Keys.pair (Keys.ciphers _ _) τ
  tab := Keys.tabs Keys.cipher c
  enc k x := left (call (R := fun _ => Bits 128) (k, true, x))
  base s := right (call (R := fun _ => Bits 128) s)
  one := Pi.single 0 1
  step := by simp
  plain := ⟨fun _ _ _ => trivial, fun _ _ => trivial⟩
/-- The two blocks are E_k(c) and E_k(c + 1), and Keys.sumKey says that two keys give them. -/
def SameKey : Prop := ∀ (Ω S In : Type) [Fintype S] [Nonempty S] (τ : PMF Ω) (c : Ω → S → Bits 128) E w g,
  let C := bound In τ c; let G := both (C.tab (E, w)) g
  (∀ k s, fixed G (C.pair call (C.aes k) s) = .pure (E k (c w s), E k (c w s + Pi.single 0 1))) ∧
  ∀ pk : C.PK, Keys.sumKey c E w pk ↔ Keys.Twice fun k => fixed G (C.pair call (C.aes k) pk.1) = .pure pk.2
theorem pure_iff {α : Type} {a b : α} : PMF.pure a = PMF.pure b ↔ a = b :=
  ⟨fun h => (PMF.mem_support_pure_iff _ _).1 (h ▸ (PMF.mem_support_pure_iff _ _).2 rfl), congrArg _⟩
theorem sameKey : SameKey := fun _ _ _ _ _ _ c E w _ => ⟨fun _ _ => rfl, fun pk => iff_of_eq (congrArg Keys.Twice (funext fun k =>
  propext (Prod.ext_iff.symm.trans (pure_iff (a := (E k (c w pk.1), E k (c w pk.1 + Pi.single 0 1)))).symm)))⟩
end Vrf.Symmetric.AesSum.Witness
