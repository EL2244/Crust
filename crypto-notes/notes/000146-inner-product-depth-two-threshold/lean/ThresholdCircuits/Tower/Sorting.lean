import Shared.Complexity.Circuit.Sorting

/-!
# A sorting network, seen from one position

We use Batcher's bitonic sorting network from the shared library. Its layer with the mask `m` compares each position `x`
with the partner `x ^^^ m`. Two things make it suit a tiling. A position needs only one bit of its own number to know
which message to keep. And in some layer its partner is the position just before it.
-/

namespace ThresholdCircuits.Sorting

open Complexity.Batcher

variable {Msg : Type} {d m x : ℕ}

theorem val_partner (hm : m < 2 ^ d) (x : Fin (2 ^ d)) : (partner m x : ℕ) = x.1 ^^^ m := by
  rw [partner, dite_eq_left (Nat.xor_lt_two_pow x.2 hm)]

theorem zero_notMem_masks (d : ℕ) : 0 ∉ masks d := by
  have (d : ℕ) : 0 ∉ cleaners d := by induction d <;> simp [cleaners, (Nat.two_pow_pos _).ne, *]
  induction d with
  | zero => simp [masks]
  | succ d ih => simpa [masks, ih, this] using (Nat.sub_pos_of_lt (Nat.one_lt_two_pow d.succ_ne_zero)).ne

/-- The highest bit of the mask tells a position whether it comes after its partner. -/
theorem partner_lt_iff (hm : m ∈ masks d) (x : Fin (2 ^ d)) : partner m x < x ↔ x.1.testBit m.log2 := by
  have ne : m ≠ 0 := ne_of_mem_of_not_mem hm (zero_notMem_masks d)
  have lt {x : ℕ} (h : x.testBit m.log2) : x ^^^ m < x :=
    Nat.lt_of_testBit m.log2 (by simp [h, Nat.testBit_log2 ne]) h fun j hj => by
      simp [Nat.testBit_lt_two_pow ((Nat.log2_lt ne).1 hj)]
  rw [Fin.lt_def, val_partner (lt_of_mem_masks m hm)]
  refine ⟨fun h => by_contra fun unset => h.asymm ?_, lt⟩
  simpa using lt (x := x.1 ^^^ m) (by simpa [Nat.testBit_log2 ne] using unset)

/-- The message that a position keeps after a comparison. It is `high` if it comes after its partner. -/
def select (key : Msg → ℕ) (high : Bool) (own other : Msg) : Msg :=
  if high = true ∧ key own < key other ∨ ¬high = true ∧ key other < key own then other else own

theorem layer_eq_select (hm : m ∈ masks d) (key : Msg → ℕ) (f : Fin (2 ^ d) → Msg) (x : Fin (2 ^ d)) :
    layer key m f x = select key (x.1.testBit m.log2) (f x) (f (partner m x)) := by
  refine if_congr ?_ rfl rfl
  rw [← partner_lt_iff hm]
  obtain h | h := lt_or_ge (partner m x) x
  · simp [h, h.le]
  · simp [h, h.not_gt]

/-- Some layer compares each position with the one before it. -/
theorem exists_mask (hx : x + 1 < 2 ^ d) : ∃ m ∈ masks d, (x + 1) ^^^ m = x := by
  induction d generalizing x with
  | zero => omega
  | succ d ih =>
    obtain lt | e | gt := lt_trichotomy (x + 1) (2 ^ d)
    · exact (ih lt).imp fun m h => ⟨List.mem_append_left _ h.1, h.2⟩
    · exact ⟨2 ^ (d + 1) - 1, by simp [masks], by rw [xor_two_pow_sub_one hx]; omega⟩
    · obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ gt)
      have hy : y + 1 < 2 ^ d := by omega
      obtain ⟨m, hm, before⟩ := ih hy
      exact ⟨m, List.mem_append_left _ hm, by
        rw [add_assoc, ← two_pow_xor hy, Nat.xor_assoc, before, two_pow_xor (by omega)]⟩

end ThresholdCircuits.Sorting
