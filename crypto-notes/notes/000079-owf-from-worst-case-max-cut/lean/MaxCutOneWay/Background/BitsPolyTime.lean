import MaxCutOneWay.Background.Resize
import Shared.Complexity.PolyTime

/-!
# Writing and reading bits in polynomial time

A Turing machine receives a tuple in the code of the shared library. In polynomial time it can pass between this code
and the string of bits that an attacker sees.

In the library's calculus, `PTime e f` says that `f a` is computed in polynomial time from the code `e a`, and the code
`ext e X` adds an element of `X a` to it.
-/

noncomputable section
namespace MaxCutOneWay
open Complexity
open MerklePuzzles (Written BitString wires bitAt bitAt_fin bitAt_prod bitAt_array bitAt_entry bitAt_none bitAt_some)

variable {α : Type} {e : α → Tree} {m : α → ℕ} {X Y : α → Type} [∀ a, Coded (X a)] [∀ a, Written (X a)]
  [∀ a, Coded (Y a)] [∀ a, Written (Y a)]

@[local ptime] theorem ptime_bitAt {s : ∀ a, BitString (m a)} {i : α → ℕ} (hs : PTime e s) (hi : PTime e i) :
    PTime e fun a => bitAt (s a) (i a) := by
  have := PTime.of_listed_fin hs.listed
  unfold MerklePuzzles.bitAt
  ptime

/-! ## Writing -/

variable (e X) in
/-- The bits of an element of `X` are computed in polynomial time. -/
structure PolyWrite : Prop where
  length : PTime e fun a => Written.length (X a)
  bits : PTime (ext e X) fun p => wires p.2

namespace PolyWrite

/-- It is enough to have a formula for each bit. -/
theorem of_formula (length : PTime e fun a => Written.length (X a)) {g : ∀ a, X a → ℕ → Bool}
    (eq : ∀ a (x : X a) i, bitAt (wires x) i = g a x i)
    (hg : PTime (ext e X) fun p (i : Fin (Written.length (X p.1))) => g p.1 p.2 i.val) : PolyWrite e X :=
  ⟨length, hg.congr fun p => funext fun i => (bitAt_fin _ i).symm.trans (eq p.1 p.2 i)⟩

theorem zmod [∀ a, NeZero (m a)] (hm : PTime e m) : PolyWrite e fun a => ZMod (m a) :=
  have digits : PTime (ext e fun a => ZMod (m a)) fun p (i : Fin (Nat.clog 2 (m p.1))) => p.2.val.testBit i := by ptime
  ⟨(PTime.const 2).clog hm, digits.congr fun p => funext (wires_zmod p.2)⟩

theorem prod (hX : PolyWrite e X) (hY : PolyWrite e Y) : PolyWrite e fun a => X a × Y a := by
  have length : PTime e fun a => Written.length (X a × Y a) := hX.length.addNat hY.length
  obtain ⟨_, _⟩ := hX
  obtain ⟨_, _⟩ := hY
  exact of_formula length (fun _ p i => bitAt_prod p i) (by ptime)

theorem array (h : PolyWrite e X) (hm : PTime e m) : PolyWrite e fun a => Fin (m a) → X a := by
  have length : PTime e fun a => Written.length (Fin (m a) → X a) := hm.mulNat h.length
  obtain ⟨_, _⟩ := h
  exact of_formula length (fun _ x i => bitAt_array x i) (by ptime)

theorem option (h : PolyWrite e X) : PolyWrite e fun a => Option (X a) := by
  have length : PTime e fun a => Written.length (Option (X a)) := (PTime.const 1).addNat h.length
  obtain ⟨_, _⟩ := h
  exact of_formula length (g := fun _ o i => o.elim false fun x => if i = 0 then true else bitAt (wires x) (i - 1))
    (fun | _, none, i => bitAt_none i | _, some x, i => bitAt_some x i) (by ptime)

end PolyWrite

/-! ## Reading -/

variable (e X) in
/-- An element of `X` is computed from its bits in polynomial time. -/
structure PolyRead [∀ a, AllBits (X a)] : Prop where
  length : PTime e fun a => Written.length (X a)
  element : PTime (ext e fun a => BitString (Written.length (X a))) fun p => ofWires (X p.1) p.2

namespace PolyRead
variable [∀ a, AllBits (X a)] [∀ a, AllBits (Y a)]

/-- It is enough to have a formula that undoes the writing. -/
theorem of_formula (length : PTime e fun a => Written.length (X a)) (g : ∀ a, BitString (Written.length (X a)) → X a)
    (eq : ∀ a x, g a (wires x) = x) (hg : PTime (ext e fun a => BitString (Written.length (X a))) fun p => g p.1 p.2) :
    PolyRead e X :=
  ⟨length, hg.congr fun p => (eq p.1 _).symm.trans (congrArg (g p.1) (wires_ofWires p.2))⟩

theorem bit : PolyRead e fun _ => ZMod 2 :=
  of_formula (.const _) (fun _ s => if bitAt s 0 = true then 1 else 0) (fun _ b => by rw [bitAt_bit]; revert b; decide)
    (by ptime)

theorem prod (hX : PolyRead e X) (hY : PolyRead e Y) : PolyRead e fun a => X a × Y a := by
  have length : PTime e fun a => Written.length (X a × Y a) := hX.length.addNat hY.length
  obtain ⟨_, _⟩ := hX
  obtain ⟨_, _⟩ := hY
  exact of_formula length
    (fun a s => (ofWires (X a) fun i => bitAt s i.val, ofWires (Y a) fun i => bitAt s (Written.length (X a) + i.val)))
    (fun _ p => by simp [bitAt_prod]) (by ptime)

theorem array (h : PolyRead e X) (hm : PTime e m) : PolyRead e fun a => Fin (m a) → X a := by
  have length : PTime e fun a => Written.length (Fin (m a) → X a) := hm.mulNat h.length
  obtain ⟨_, _⟩ := h
  exact of_formula length (fun a s j => ofWires (X a) fun i => bitAt s (Written.length (X a) * j.val + i.val))
    (fun _ x => by simp only [bitAt_entry, ofWires_wires]) (by ptime)

end PolyRead

/-- Write the bits, cut them off or pad them, and read them again. -/
theorem ptime_resize [∀ a, AllBits (Y a)] {x : ∀ a, X a} (write : PolyWrite e X) (read : PolyRead e Y)
    (hx : PTime e x) : PTime e fun a => resize (Y a) (x a) := by
  obtain ⟨_, _⟩ := write
  obtain ⟨_, _⟩ := read
  unfold resize
  ptime

end MaxCutOneWay
