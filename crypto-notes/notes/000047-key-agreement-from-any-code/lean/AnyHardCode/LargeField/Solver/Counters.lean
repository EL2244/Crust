import Shared.Complexity.Classes.RecognizedNumbers

/-! # Counters in binary

If the eavesdropper's advantage is tiny, the solver makes exponentially many steps. So it counts them in binary. -/

noncomputable section
namespace AnyHardCode.LargeField
open Complexity

/-- A number up to `m`, in binary. -/
abbrev Counter (m : ℕ) : Type := {c : Binary ℕ // c.val ≤ m}

/-- The counter that shows `c`, or `m` if that is less. -/
def Counter.of (m c : ℕ) : Counter m := ⟨⟨min c m⟩, min_le_right c m⟩

theorem Counter.of_add (m c d : ℕ) : Counter.of m ((Counter.of m c).1.val + d) = .of m (c + d) :=
  Subtype.ext (Binary.ext (by simp only [Counter.of]; omega))

variable {α : Type} {e : α → Tree} {m k : α → ℕ}

theorem Counter.bounded (hm : BTime e m) : Bounded e fun a => Counter (m a) :=
  let ⟨b, hb, le⟩ := SmallIf.le_binary hm
  ⟨b, hb, fun a c => le a c.1 c.2⟩

theorem Counter.recognized (hm : BTime e m) : Recognized e fun a => Counter (m a) :=
  Recognized.binaryNat.subtype (.leBinary (by ptime) hm.weaken)

@[ptime] theorem Counter.ptime_of (hm : BTime e m) (hk : BTime e k) : PTime e fun a => Counter.of (m a) (k a) :=
  hk.minNat hm

end AnyHardCode.LargeField
