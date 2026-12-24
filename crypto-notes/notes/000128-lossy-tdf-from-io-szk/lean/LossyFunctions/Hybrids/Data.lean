import LossyFunctions.Hybrids.Scales
import LossyFunctions.Definitions
import Shared.Cryptography.Spaces

/-!
# Types made of bits, and their lengths
-/

noncomputable section
namespace LossyFunctions
open Complexity Cryptography Filter Function Regime

open Classical in
/-- A truth value is one bit, so that a test is a function like any other. -/
scoped instance : Bits Prop := ⟨Unit, fun _ p => if p then 1 else 0⟩

/-- A nonempty type whose elements are determined by their bits. -/
class Data (α : Type) [Bits α] : Prop where
  faithful : Faithful α
  nonempty : Nonempty α

/-- Every pattern of bits occurs, so fair coins give a uniform element. -/
class Coins (α : Type) [Bits α] : Prop extends Data α where
  surjective : Surjective (bits : α → Idx α → F2)

attribute [instance 50] Data.faithful Data.nonempty

section
variable {α β ι : Type} [Bits α] [Bits β]

instance (priority := 50) Data.finite [Data α] : Finite α := Finite.of_injective _ (Faithful.inj (α := α))

instance : Data Prop := ⟨⟨fun p q h => by
  have := congrFun h ()
  by_cases hp : p <;> by_cases hq : q <;> simp_all [bits, bit]⟩, ⟨True⟩⟩
instance {n : ℕ} : Data (Fin (n + 1)) := ⟨inferInstance, inferInstance⟩
instance [Data α] : Data (Option α) := ⟨inferInstance, inferInstance⟩
instance [Data α] [Data β] : Data (α × β) := ⟨inferInstance, inferInstance⟩
instance [Finite ι] [Data α] : Data (ι → α) := ⟨inferInstance, inferInstance⟩

instance : Coins F2 := { faithful := inferInstance, nonempty := inferInstance, surjective := LinearBits.surj }
instance : Coins Unit :=
  { faithful := inferInstance, nonempty := inferInstance, surjective := fun _ => ⟨(), funext fun i => i.elim⟩ }
instance : Coins Bool where
  faithful := inferInstance
  nonempty := inferInstance
  surjective v := ⟨decide (v () = 1), funext fun _ =>
    (by decide : ∀ c : F2, (if decide (c = 1) then (1 : F2) else 0) = c) (v ())⟩
instance [Coins α] [Coins β] : Coins (α × β) where
  surjective v := by
    obtain ⟨a, ha⟩ := Coins.surjective (α := α) fun j => v (.inl j)
    obtain ⟨b, hb⟩ := Coins.surjective (α := β) fun j => v (.inr j)
    exact ⟨(a, b), funext fun | .inl j => congrFun ha j | .inr j => congrFun hb j⟩
instance [Finite ι] [Coins α] : Coins (ι → α) where
  surjective v := by
    choose a ha using fun i => Coins.surjective (α := α) fun j => v ⟨i, j⟩
    exact ⟨a, funext fun p => congrFun (ha p.1) p.2⟩

end

variable [Regime] {s t : Scale} {X Y : Index → Type} [∀ i, Bits (X i)] [∀ i, Bits (Y i)] {m : Index → ℕ}

/-- The elements of `X` have `poly(s)` bits. -/
structure Short (s : Scale) (X : Index → Type) [∀ i, Bits (X i)] : Prop where
  poly : Poly s fun i => len (X i)

attribute [small_rule] Short.poly

namespace Short

theorem mono (h : Short t X) (le : t ≤ s) : Short s X := ⟨h.poly.mono le⟩
theorem const {α : Type} [Bits α] : Short s fun _ => α := ⟨.const _⟩

@[small_rule] theorem prod (hX : Short s X) (hY : Short s Y) : Short s fun i => X i × Y i :=
  ⟨by simpa using hX.poly.add hY.poly⟩

@[small_rule] theorem option (hX : Short s X) : Short s fun i => Option (X i) :=
  ⟨by simpa using (Poly.const 1).add hX.poly⟩

@[small_rule] theorem tuple (hm : Poly s m) (hX : Short s X) : Short s fun i => Fin (m i) → X i :=
  ⟨by simpa using hm.mul hX.poly⟩

@[small_rule] theorem fin (hm : Exp s m) : Short s fun i => Fin (m i) :=
  hm.elim fun _ h => ⟨h.1.of_le (h.2.mono fun i le => by rw [len_fin]; exact Nat.clog_le_of_le_pow le)⟩

theorem left (h : Short s fun i => X i × Y i) : Short s X := ⟨h.poly.of_le (by simp)⟩
theorem right (h : Short s fun i => X i × Y i) : Short s Y := ⟨h.poly.of_le (by simp)⟩
theorem of_option (h : Short s fun i => Option (X i)) : Short s X := ⟨h.poly.of_le (by simp)⟩
theorem length (h : Short s fun i => Str (m i)) : Poly s m := by simpa using h.poly

@[small_rule] theorem card [∀ i, Faithful (X i)] {_ : ∀ i, Fintype (X i)} (h : Short s X) :
    Exp s fun i => Fintype.card (X i) := ⟨_, h.poly, .of_forall fun _ => card_le_two_pow_len⟩

end Short

end LossyFunctions
