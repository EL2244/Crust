import Superlinear.Language.Parts
import Shared.Complexity.PolyTime.Bridge
import Shared.Complexity.PolyTime.Calculus.Algebra
import Shared.Complexity.PolyTime.Calculus.Finset

/-! # The hard language is in P

The definition is itself the algorithm. `PTime e f` says that `f a` is computed in polynomial time from the code `e a`,
and `PDec` says it of a property. The shared library's tactic `ptime` follows a definition operation by operation, with
all numbers in unary. It has to be told that the powers of two are small. For `2 ^ w` this holds because a word length
above `(log n) / 2` is rejected. -/

namespace Superlinear.Language
open Complexity Finset

variable {α : Type} {e : α → Complexity.Tree} {x : α → List Bool} {start w : α → ℕ}

theorem ptime_numberAt (hx : PTime e x) (hs : PTime e start) (hw : PTime e w) (short : PTime e fun a => 2 ^ w a) :
    PTime e fun a => numberAt (x a) (start a) (w a) := by
  have capped : PTime e fun a => ∑ i ∈ range (w a),
      cond ((x a).getD (start a + i) false) 1 0 * min (2 ^ i) (2 ^ w a) := by
    ptime [PTime.min_pow]
  refine capped.congr fun a => sum_congr rfl fun i hi => ?_
  rw [min_eq_left (Nat.pow_le_pow_right (by omega) (mem_range.1 hi).le)]
  cases (x a).getD (start a + i) false <;> rfl

theorem pdec_isPowerOfTwo (hw : PTime e w) : PDec e fun a => (w a).isPowerOfTwo := by
  have test := (PDec.ne hw (PTime.const 0)).and (PDec.le_pow hw (PTime.const 2) (PTime.log (PTime.const 2) hw))
  refine test.congr fun a => ⟨?_, fun h => ⟨_, le_antisymm h.2 (Nat.pow_log_le_self 2 h.1)⟩⟩
  rintro ⟨i, hi⟩
  rw [hi, Nat.log_pow (by omega)]
  exact ⟨(Nat.two_pow_pos i).ne', le_rfl⟩

theorem ptime_listCount {n : α → ℕ} (hn : PTime e n) (hw : PTime e w) (short : PTime e fun a => 2 ^ w a) :
    PTime e fun a => listCount (n a) (w a) := by
  have room : PTime e fun a => (n a - headerLength (n a)) / (3 * w a * 2 ^ w a) := by
    unfold headerLength
    ptime
  exact (PTime.const 2).powNat ((PTime.const 2).log room) (room.succ.pbound.of_le fun _ => Nat.pow_log_le_add_one 2 _)

/-- The answer for a given word length takes time polynomial in the length of the input and in `2 ^ w`. -/
theorem pdec_acceptsWith (hx : PTime e x) (hw : PTime e w) (short : PTime e fun a => 2 ^ w a) :
    PDec e fun a => AcceptsWith (x a) (w a) := by
  have lists : PTime e fun a => listCount (x a).length (w a) := ptime_listCount (by ptime) hw short
  unfold AcceptsWith lookupSum place headerLength
  ptime [ptime_numberAt, pdec_isPowerOfTwo]

/-- **The hard language is in P.** -/
theorem lookupParity_mem_P : lookupParity ∈ P := by
  have header : PTime enc fun x : List Bool => headerLength x.length := by
    unfold headerLength
    ptime
  have length : PTime enc fun x : List Bool => x.length + 1 := by ptime
  have short := (PTime.const 2).powNat header (length.pbound.of_le fun x => two_pow_headerLength_le x.length)
  have wordLength := ptime_numberAt PTime.self (PTime.const 0) header short
  -- Cut the word length off at the length of the header, and reject if that changed it.
  have cut := wordLength.minNat header
  have accepts := pdec_acceptsWith PTime.self cut
    ((PTime.const 2).powNat cut (short.pbound.two_pow_of_le fun _ => min_le_right _ _))
  refine mem_P_iff.2 (PDec.polyDecidable (((PDec.leNat wordLength header).and accepts).congr fun x => ?_))
  rw [mem_lookupParity]
  exact ⟨fun h => ⟨h.2.1, by rwa [min_eq_left h.2.1]⟩, fun ⟨le, h⟩ => by rwa [min_eq_left le] at h⟩

end Superlinear.Language
