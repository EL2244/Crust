import MerklePuzzles.Cost.Numbers
import MerklePuzzles.Definitions.Construction.Merkle

/-!
# A point, or its absence, as a string of bits

The parties take parities of their points, and the reduction gets a point back from its bits. A point is written as its
number in binary, and both directions are local.
-/

noncomputable section
namespace MerklePuzzles.Merkle

section
variable {J : Type} [Numbered J]

/-- The point with these digits, if there is one. -/
def ofBits (w : Fin (bitCount J) → ZMod 2) : Option J :=
  if h : ∑ l, (w l).val * 2 ^ l.val < count (Option J) then number.symm ⟨_, h⟩ else none

theorem ofBits_toBits (k : Option J) : ofBits (toBits k) = k := by
  have value : ∑ l, (toBits k l).val * 2 ^ l.val = (number k).val := by
    simp only [toBits, ZMod.val_natCast]
    rw [sum_digits]
    exact Nat.mod_eq_of_lt ((number k).2.trans (Nat.lt_pow_succ_log_self one_lt_two _))
  simp only [ofBits, value, Fin.is_lt, dite_true, Fin.eta, Equiv.symm_apply_apply]

end

variable [Scale] [Model] {J : ℕ → Type} [∀ N, Stored (J N)] [∀ N, Numbered (J N)] [Index J]

theorem poly_count_option : Poly fun N => count (Option (J N)) := (Index.param (J := fun N => Option (J N))).poly

instance : Param fun N => bitCount (J N) :=
  have : Param fun N => Nat.log 2 (count (Option (J N))) := Param.log (k := fun _ => 2) fun _ => le_rfl
  inferInstanceAs (Param fun N => Nat.log 2 (count (Option (J N))) + 1)

instance : Small fun N => bitCount (J N) :=
  have ⟨_, _⟩ := poly_count_option (J := J)
  inferInstanceAs (Small fun N => Nat.log 2 (count (Option (J N))) + 1)

/-- The weight of a digit fits in a word. -/
theorem local_two_pow : Local fun N (l : Fin (bitCount (J N))) => 2 ^ l.val :=
  Local.pow (poly_count_option (J := J)) fun _ l =>
    (Nat.pow_le_pow_right two_pos (Nat.le_of_lt_succ l.2)).trans (Nat.pow_log_le_self 2 (Nat.succ_ne_zero _))

@[locality] theorem local_toBits : Local fun N (p : Option (J N) × Fin (bitCount (J N))) => toBits p.1 p.2 :=
  Local.zmod_cast (q := fun _ => 2) <|
    (Local.toNumber (J := fun N => Option (J N)) Local.id.fst).fin_val.div (local_two_pow.comp Local.id.snd)

@[locality] theorem local_ofBits : Local fun N (w : Fin (bitCount (J N)) → ZMod 2) => ofBits w := by
  have := local_two_pow (J := J)
  locality

/-- Some point is easy to write down, namely the one with the number zero. -/
theorem exists_local_point [∀ N, Nonempty (J N)] : ∃ point : ∀ N, Unit → J N, Local point :=
  ⟨fun N _ => number.symm ⟨0, (number (Classical.arbitrary (J N))).pos⟩, by locality⟩

end MerklePuzzles.Merkle
