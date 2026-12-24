import NumberPartitioning.Background.Coefficients
import Shared.Complexity.PolyTime
import Shared.Complexity.PolyTime.Circuit.Netlist

/-!
# Large residues and coefficients, on machines and in circuits

A machine and a circuit both write these numbers in binary, and one writing can be turned into the other in polynomial time.
So an algorithm that takes polynomial time on such data has circuits of polynomial size (`PTime.hasCirc`).
-/

noncomputable section
namespace NumberPartitioning
open Complexity Cryptography

/-! ## The two writings -/

section
variable {X Y : Type} [Bits X] [Bits Y] {K : ℕ}

/-- The wrapper `Binary` makes no difference to a circuit. -/
instance : Bits (Binary X) := Bits.comap Binary.val

instance [Coded (Idx X)] : Coded (Idx (Binary X)) := ‹Coded (Idx X)›

@[fun_prop] theorem isProj_binaryMk {f : Y → X} (hf : IsProj f) : IsProj fun y => Binary.mk (f y) := hf
@[fun_prop] theorem isProj_binaryVal {f : Y → Binary X} (hf : IsProj f) : IsProj fun y => (f y).val := hf

/-- A machine writes a coefficient as an integer in binary. -/
instance : Coded (Coeff K) := .comap (fun x : Coeff K => Binary.mk x.val) fun _ _ h => Coeff.ext (Binary.mk.inj h)

instance : Coded (Idx (Coeff K)) := inferInstanceAs (Coded (Fin (Nat.clog 2 (2 * K + 1))))

end

universe u
variable {α : Type u} {e : α → Tree} {n k q K : α → ℕ}

/-! ## Computing with coefficients -/

@[ptime] theorem btime_coeffVal {x : ∀ a, Coeff (K a)} (hx : PTime e x) : BTime e fun a => (x a).val := hx

theorem ptime_of_coeffVal {x : ∀ a, Coeff (K a)} (hx : BTime e fun a => (x a).val) : PTime e x := hx

@[ptime] theorem ptime_coeffZero : PTime e fun a => (0 : Coeff (K a)) := ptime_of_coeffVal (.const (0 : ℤ))

@[ptime] theorem ptime_coeffNeg {x : ∀ a, Coeff (K a)} (hx : PTime e x) : PTime e fun a => -x a :=
  ptime_of_coeffVal (btime_coeffVal hx).negInt

@[ptime] theorem ptime_coeffOfInt {z : α → ℤ} (hK : BTime e K) (hz : BTime e z) : PTime e fun a => Coeff.ofInt (K a) (z a) :=
  have fits := (PDec.leBinaryInt hK.natCastInt.negInt hz).and (PDec.leBinaryInt hz hK.natCastInt)
  ptime_of_coeffVal <| (BTime.ite fits hz (.const 0)).congr fun a => by unfold Coeff.ofInt; split_ifs <;> rfl

@[ptime] theorem bounded_coeff (hK : BTime e K) : Bounded e fun a => Coeff (K a) := by
  have sign : SmallIf e fun _ (_ : Bool) => True := .of_bounded (.const Bool)
  obtain ⟨b, hb, le⟩ := sign.prod (SmallIf.le_binary hK)
  refine ⟨b, hb, fun a x => ?_⟩
  have small : x.val.natAbs ≤ K a := by have := x.bounded; omega
  exact le a (decide (x.val < 0), .mk x.val.natAbs) ⟨trivial, small⟩

/-! ## Between numbers and their digits -/

theorem ptime_binaryDigit (hn : BTime e n) (hk : PTime e k) : PTime e fun a => ((n a / 2 ^ k a : ℕ) : F2) :=
  PTime.natCastBinary (q := fun _ => 2) (.const 2) (hn.div_two_pow hk)

theorem btime_of_binaryDigits (hk : PTime e k) (lt : ∀ a, n a < 2 ^ k a)
    (table : PTime e fun a (i : Fin (k a)) => ((n a / 2 ^ i.val : ℕ) : F2)) : BTime e n := by
  have read {T : ∀ a, Fin (k a) → F2} (hT : PTime e T) :
      PTime (ext e fun _ => ℕ) fun p => decide (∃ i : Fin (k p.1), i.val = p.2 ∧ (T p.1 i).val = 1) := by ptime
  refine .of_testBit hk lt ((read table).congr fun ⟨a, j⟩ => ?_)
  simp only [Nat.testBit_eq_decide_div_mod_eq, ZMod.val_natCast, decide_eq_decide]
  refine ⟨fun one => ⟨⟨j, lt_of_not_ge fun ge => ?_⟩, rfl, one⟩, fun ⟨i, same, one⟩ => same ▸ one⟩
  rw [Nat.div_eq_of_lt ((lt a).trans_le (Nat.pow_le_pow_right two_pos ge))] at one
  omega

@[ptime] theorem pspace_binaryZMod [∀ a, NeZero (q a)] (hq : BTime e q) : PSpace e fun a => Binary (ZMod (q a)) := by
  have length : PTime e fun a => Nat.clog 2 (q a) := (BTime.const 2).clog hq
  refine ⟨Listed.fin length, ?_, ?_⟩
  · exact ptime_binaryDigit (e := ext e fun a => Binary (ZMod (q a)) × Fin (Nat.clog 2 (q a))) (n := fun p => p.2.1.val.val)
      (k := fun p => p.2.2.val) PTree.self.snd.fst PTree.self.snd.snd
  · exact btime_of_binaryDigits (e := fun p : Σ a, Binary (ZMod (q a)) => .node (e p.1) (enc (bits p.2)))
      (n := fun p => p.2.val.val) (length.pull Sigma.fst PTree.self.fst)
      (fun p => p.2.val.val_lt.trans_le (Nat.le_pow_clog one_lt_two _)) PTree.self.snd

@[ptime] theorem pspace_coeff (hK : BTime e K) : PSpace e fun a => Coeff (K a) := by
  have length : PTime e fun a => Nat.clog 2 (2 * K a + 1) :=
    (BTime.const 2).clog (((BTime.const 2).mulNat hK).addNat (.const 1))
  refine ⟨Listed.fin length, ?_, ?_⟩
  · have value : BTime (ext e fun a => Coeff (K a) × Fin (Nat.clog 2 (2 * K a + 1))) fun p => p.2.1.val := PTree.self.snd.fst
    have place : PTime (ext e fun a => Coeff (K a) × Fin (Nat.clog 2 (2 * K a + 1))) fun p => p.2.2.val := PTree.self.snd.snd
    have digit := ptime_binaryDigit (value.addInt hK.weaken.natCastInt).toNat place
    exact digit
  · let code (p : Σ a, Coeff (K a)) : Tree := .node (e p.1) (enc (bits p.2))
    have shifted : BTime code fun p => (p.2.val + K p.1).toNat :=
      btime_of_binaryDigits (length.pull Sigma.fst PTree.self.fst)
        (fun p => (Coeff.equivFin _ p.2).2.trans_le (Nat.le_pow_clog one_lt_two _)) PTree.self.snd
    exact ptime_of_coeffVal (e := code) (x := fun p => p.2) <|
      .of_sub shifted (hK.pull Sigma.fst PTree.self.fst) fun p => by have := p.2.bounded; omega

end NumberPartitioning
