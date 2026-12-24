import Vrf.Hash.Lms.Proof.Octets
/-! The digits of the stock shape, written out. -/
namespace Vrf.Hash.Lms
open Standards.Rfc8554 LMOTS
theorem coef_byte (S i h) : (coef S i 8 h).val = (S[i]'(by omega)).toNat := by
  simp only [coef, byte, Nat.mul_div_cancel i (show 0 < 8 by omega), show i % (8 / 8) = 0 from Nat.mod_one i]
  exact (Nat.and_comm ..).trans ((Nat.and_two_pow_sub_one_eq_mod _ 8).trans (Nat.mod_eq_of_lt (BitVec.isLt _)))
theorem fold_sub {ι} (f : ι → ℕ) (l : List ι) (s : BitVec 16) :
    l.foldl (fun s i => s + (2 ^ 8 - 1) - (f i : BitVec 16)) s = s + l.length * (2 ^ 8 - 1) - ((l.map f).sum : ℕ) := by
  induction l generalizing s with
  | nil => simp
  | cons a l ih => rw [List.foldl_cons, ih, List.length_cons, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_add, Nat.cast_one]; ring
theorem cksm_form (y : Node) : (@Cksm LMOTS_SHA256_N32_W8 (vec y)).toNat = 32 * 255 - ∑ j, (y j : ℕ) := by
  have : ∑ j, (y j : ℕ) ≤ 32 * 255 := by
    simpa using Finset.sum_le_card_nsmul .univ (fun j => (y j : ℕ)) 255 fun j _ => Nat.le_of_lt_succ (y j).2
  have e : @Cksm LMOTS_SHA256_N32_W8 (vec y) = (List.finRange 32).foldl (fun s i => s + (2 ^ 8 - 1) - ((y i : ℕ) : BitVec 16)) 0 := by
    simp only [Cksm, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure]
    refine (BitVec.shiftLeft_zero _).trans ?_
    show List.foldl _ 0 (List.finRange 32) = _
    congr 1; funext s i; congr 2
    exact (coef_byte ..).trans (by simp only [vec_list, octets, List.getElem_map, List.getElem_ofFn]; rfl)
  rw [e, fold_sub, ← Fin.sum_univ_def, List.length_finRange, BitVec.toNat_sub, BitVec.natCast_eq_ofNat _ (∑ j, _), BitVec.toNat_ofNat,
    show BitVec.toNat (0 + ((32 : ℕ) : BitVec 16) * (2 ^ 8 - 1) : BitVec 16) = 8160 by decide]
  omega
theorem digits_form (y : Node) (i : Fin 34) : digits LMOTS_SHA256_N32_W8 rfl y i =
    if k : i.1 < 32 then y ⟨i, k⟩ else .ofNat _ ((32 * 255 - ∑ j, (y j : ℕ)) / 256 ^ (33 - i.1)) := by
  refine Fin.ext ((coef_byte ..).trans ?_)
  simp only [Vector.toList_append, u16_list, BitVec.val_toFin, cksm_form, vec_list, octets, List.getElem_append, List.length_map, List.length_ofFn]
  split
  · simp only [List.getElem_map, List.getElem_ofFn]; rfl
  · have := show i.1 < 34 from i.2
    obtain h | h : i = 32 ∨ i = 33 := by omega
    all_goals subst h; rfl
end Vrf.Hash.Lms
