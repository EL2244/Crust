import Mathlib
import Shared.Complexity.PolyTime.Binary.Int
import Shared.Complexity.PolyTime.Calculus.Matrix

/-! Arithmetic modulo a number that is given in binary. -/

noncomputable section

namespace Complexity

universe u v

variable {α : Type u} {e : α → Tree} {ι : α → Type} [∀ a, Coded (ι a)] {n q : α → ℕ} {z : α → ℤ}
  {s : ∀ a, Finset (ι a)}

/-- The code that writes the elements of `R` itself in binary. With it as a local instance, `PTime` means `BTime`, and
the rules for rings, matrices and linear algebra apply. -/
@[reducible] def Binary.code (R : Type) [Coded (Binary R)] : Coded R := .comap Binary.mk fun _ _ => Binary.mk.inj

section
variable [∀ a, NeZero (q a)] {x y : ∀ a, ZMod (q a)}

@[ptime] theorem BTime.zmodVal (hx : BTime e x) : BTime e fun a => (x a).val := hx
theorem BTime.of_val (hx : BTime e fun a => (x a).val) : BTime e x := hx
@[ptime] theorem BTime.natCastZMod (hq : BTime e q) (hn : BTime e n) : BTime e fun a => (n a : ZMod (q a)) :=
  .of_val ((hn.modNat hq).congr fun _ => ZMod.val_natCast ..)
@[ptime] theorem BTime.intCastZMod (hq : BTime e q) (hz : BTime e z) : BTime e fun a => (z a : ZMod (q a)) :=
  .of_val ((hz.emodInt hq.natCastInt).toNat.congr fun a => by rw [← ZMod.val_intCast, Int.toNat_natCast])
@[ptime] theorem BTime.zeroZMod : BTime e fun a => (0 : ZMod (q a)) := .of_val ((BTime.const 0).congr fun _ => ZMod.val_zero)
@[ptime] theorem BTime.oneZMod (hq : BTime e q) : BTime e fun a => (1 : ZMod (q a)) :=
  (hq.natCastZMod (.const 1)).congr fun _ => Nat.cast_one.symm
@[ptime] theorem BTime.addZMod (hq : BTime e q) (hx : BTime e x) (hy : BTime e y) : BTime e fun a => x a + y a :=
  (hq.natCastZMod (hx.zmodVal.addNat hy.zmodVal)).congr fun _ => by simp
@[ptime] theorem BTime.mulZMod (hq : BTime e q) (hx : BTime e x) (hy : BTime e y) : BTime e fun a => x a * y a :=
  (hq.natCastZMod (hx.zmodVal.mulNat hy.zmodVal)).congr fun _ => by simp
@[ptime] theorem BTime.negZMod (hq : BTime e q) (hx : BTime e x) : BTime e fun a => -x a :=
  (hq.intCastZMod hx.zmodVal.natCastInt.negInt).congr fun _ => by simp
@[ptime] theorem BTime.subZMod (hq : BTime e q) (hx : BTime e x) (hy : BTime e y) : BTime e fun a => x a - y a :=
  (hq.addZMod hx (hq.negZMod hy)).congr fun _ => sub_eq_add_neg ..
@[ptime] theorem BTime.powZMod (hq : BTime e q) (hx : BTime e x) (hn : BTime e n) : BTime e fun a => x a ^ n a :=
  (hq.natCastZMod (hx.zmodVal.powMod hn hq fun _ => Nat.pos_of_ne_zero (NeZero.ne _))).congr fun _ => by simp
@[ptime] theorem BTime.sumZMod {f : ∀ a, ι a → ZMod (q a)} (hq : BTime e q) (hs : PTime e s)
    (hf : BTime (ext e ι) fun p => f p.1 p.2) : BTime e fun a => ∑ i ∈ s a, f a i :=
  (hq.natCastZMod (.sumNat (f := fun a i => (f a i).val) hs hf)).congr fun _ => by simp
@[ptime] theorem BTime.prodZMod {f : ∀ a, ι a → ZMod (q a)} (hq : BTime e q) (hs : PTime e s)
    (hf : BTime (ext e ι) fun p => f p.1 p.2) : BTime e fun a => ∏ i ∈ s a, f a i :=
  (hq.natCastZMod (.prodNat (f := fun a i => (f a i).val) hs hf)).congr fun _ => by simp

/-! ## Between unary and binary, for a small modulus -/

@[polytime] theorem PTime.btimeZMod (hx : PTime e x) : BTime e x := .of_val hx.zmodVal.btime
theorem BTime.ptimeZMod (hx : BTime e x) (hq : PBound e q) : PTime e x :=
  .of_val (hx.zmodVal.ptime (hq.of_le fun a => (x a).val_lt.le))
@[polytime] theorem PTime.natCastBinary (hq : PTime e q) (hn : BTime e n) : PTime e fun a => (n a : ZMod (q a)) :=
  (hq.btime.natCastZMod hn).ptimeZMod hq.pbound
@[polytime] theorem PTime.intCastBinary (hq : PTime e q) (hz : BTime e z) : PTime e fun a => (z a : ZMod (q a)) :=
  (hq.btime.intCastZMod hz).ptimeZMod hq.pbound

/-! ## The ring with the binary code -/

theorem Bounded.binaryCode (hq : BTime e q) : @Bounded α e (fun a => ZMod (q a)) fun _ => Binary.code _ :=
  let ⟨b, hb, le⟩ := SmallIf.le_binary hq
  ⟨b, hb, fun a x => le a ⟨x.val⟩ x.val_lt.le⟩
@[ptime] theorem Bounded.binaryZMod (hq : BTime e q) : Bounded e fun a => Binary (ZMod (q a)) :=
  let ⟨b, hb, le⟩ := Bounded.binaryCode hq
  ⟨b, hb, fun a x => le a x.val⟩
theorem PAdd.binaryCode (hq : BTime e q) : @PAdd α e (fun a => ZMod (q a)) (fun _ => Binary.code _) _ :=
  letI : ∀ a, Coded (ZMod (q a)) := fun _ => Binary.code _
  ⟨.binaryCode hq, BTime.zeroZMod, BTime.addZMod (q := fun p : Σ a, ZMod (q a) × ZMod (q a) => q p.1)
    (x := fun p => p.2.1) (y := fun p => p.2.2) hq.weaken PTree.self.snd.fst PTree.self.snd.snd⟩
theorem PMul.binaryCode (hq : BTime e q) : @PMul α e (fun a => ZMod (q a)) (fun _ => Binary.code _) _ :=
  letI : ∀ a, Coded (ZMod (q a)) := fun _ => Binary.code _
  ⟨.binaryCode hq, hq.oneZMod, BTime.mulZMod (q := fun p : Σ a, ZMod (q a) × ZMod (q a) => q p.1)
    (x := fun p => p.2.1) (y := fun p => p.2.2) hq.weaken PTree.self.snd.fst PTree.self.snd.snd⟩
theorem PNeg.binaryCode (hq : BTime e q) : @PNeg α e (fun a => ZMod (q a)) (fun _ => Binary.code _) _ :=
  letI : ∀ a, Coded (ZMod (q a)) := fun _ => Binary.code _
  ⟨BTime.negZMod (q := fun p : Σ a, ZMod (q a) => q p.1) (x := fun p => p.2) hq.weaken PTree.self.snd⟩
end

/-! ## A prime modulus -/

variable [∀ a, Fact (q a).Prime] {x y : ∀ a, ZMod (q a)}

@[ptime] theorem BTime.invZMod (hq : BTime e q) (hx : BTime e x) : BTime e fun a => (x a)⁻¹ := by
  obtain ⟨s, hs, h⟩ := (hx.zmodVal.euclid hq fun a => (Fact.out : (q a).Prime).pos).2
  refine (BTime.ite (.eqBinary hx .zeroZMod) .zeroZMod (hq.natCastZMod hs)).congr fun a => ?_
  split_ifs with zero
  · rw [zero, inv_zero]
  · have coprime : Nat.gcd (x a).val (q a) = 1 := ((Fact.out : (q a).Prime).coprime_iff_not_dvd.2 fun dvd =>
      zero ((ZMod.val_eq_zero _).1 (Nat.eq_zero_of_dvd_of_lt dvd (x a).val_lt))).symm
    exact inv_eq_of_mul_eq_one_left (by simpa [coprime] using h a)
@[ptime] theorem BTime.divZMod (hq : BTime e q) (hx : BTime e x) (hy : BTime e y) : BTime e fun a => x a / y a :=
  (hq.mulZMod hx (hq.invZMod hy)).congr fun _ => div_eq_mul_inv ..

theorem PField.binaryCode (hq : BTime e q) : @PField α e (fun a => ZMod (q a)) (fun _ => Binary.code _) _ :=
  letI : ∀ a, Coded (ZMod (q a)) := fun _ => Binary.code _
  ⟨.binaryCode hq, .binaryCode hq, .binaryCode hq,
    BTime.invZMod (q := fun p : Σ a, ZMod (q a) => q p.1) (x := fun p => p.2) hq.weaken PTree.self.snd⟩

end Complexity
