import Shared.Complexity.Classes.Recognized
import Shared.Complexity.PolyTime.Binary.ZMod

/-! # Recognizing the codes of integers and of numbers in binary -/

noncomputable section

namespace Complexity.Recognized

universe u

variable {α : Type u} {e : α → Tree} {β γ : α → Type} [∀ a, Coded (β a)] [∀ a, Coded (γ a)]

/-- A type that is coded through a map `φ` with a computed left inverse `ψ`. -/
theorem of_retraction (h : Recognized e β) (φ : ∀ a, γ a → β a) (ψ : ∀ a, β a → γ a) (same : ∀ a x, enc x = enc (φ a x))
    (hψ : PTime (ext e β) fun p => ψ p.1 p.2) (inverse : ∀ a x, ψ a (φ a x) = x) : Recognized e γ :=
  of_reader (fun a t => (ofCode (β a) t).map fun b => ψ a b) (by ptime) fun a x => by simp [same, inverse]

@[ptime] theorem int : Recognized e fun _ => ℤ :=
  of_retraction (β := fun _ => ℕ × ℕ) (by ptime) (fun _ z => (z.toNat, (-z).toNat)) (fun _ p => (p.1 : ℤ) - p.2)
    (fun _ _ => rfl) (by ptime) fun _ z => by dsimp only; omega

@[ptime] theorem binaryNat : Recognized e fun _ => Binary ℕ := by
  have digit (l : List Bool) (i : ℕ) : (BitVec.ofBoolListLE l).toNat.testBit i = l.getD i false :=
    BitVec.getLsbD_ofBoolListLE
  have value : BTime (ext e fun _ => List Bool) fun p => (BitVec.ofBoolListLE p.2).toNat :=
    .of_testBit PTime.var.length (fun _ => BitVec.isLt _) (by simp only [digit]; ptime)
  refine of_retraction (β := fun _ => List Bool) (by ptime) (fun _ n => (List.range (n.val.log2 + 1)).map n.val.testBit)
    (fun _ l => ⟨(BitVec.ofBoolListLE l).toNat⟩) (fun _ _ => rfl) value fun _ n =>
    Binary.ext (Nat.eq_of_testBit_eq fun i => (digit ..).trans ?_)
  by_cases h : i < n.val.log2 + 1
  · simp [h]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using h), Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right Nat.two_pos (Nat.le_of_not_lt h)))]
    rfl

@[ptime] theorem binaryInt : Recognized e fun _ => Binary ℤ :=
  of_retraction (β := fun _ => Bool × Binary ℕ) (by ptime) (fun _ z => (decide (z.val < 0), ⟨z.val.natAbs⟩))
    (fun _ p => if p.1 = true then ⟨-(p.2.val : ℤ)⟩ else ⟨(p.2.val : ℤ)⟩) (fun _ _ => rfl) (by ptime) fun _ z => by
      simp only [decide_eq_true_eq]
      split <;> exact Binary.ext (by dsimp only; omega)

@[ptime] theorem binaryRat : Recognized e fun _ => Binary ℚ :=
  of_retraction (β := fun _ => Binary ℤ × Binary ℕ) (by ptime) (fun _ q => (⟨q.val.num⟩, ⟨q.val.den⟩))
    (fun _ p => ⟨mkRat p.1.val p.2.val⟩) (fun _ _ => rfl) (by ptime) fun _ q => Binary.ext (Rat.mkRat_self q.val)

@[ptime] theorem binaryFin {n : α → ℕ} (hn : BTime e n) : Recognized e fun a => Binary (Fin (n a)) :=
  of_codes (β := fun a => {x : Binary ℕ // x.val < n a}) (binaryNat.subtype (PDec.ltBinary (by ptime) (by ptime)))
    (fun _ x => ⟨⟨x.val.val⟩, x.val.isLt⟩) (fun _ _ => rfl) fun _ x => ⟨⟨⟨x.1.val, x.2⟩⟩, rfl⟩

@[ptime] theorem binaryZMod {q : α → ℕ} [∀ a, NeZero (q a)] (hq : BTime e q) : Recognized e fun a => Binary (ZMod (q a)) :=
  of_retraction binaryNat (fun _ x => ⟨x.val.val⟩) (fun a n => ⟨(n.val : ZMod (q a))⟩) (fun _ _ => rfl) (by ptime)
    fun _ x => Binary.ext (ZMod.natCast_zmod_val x.val)

end Complexity.Recognized
