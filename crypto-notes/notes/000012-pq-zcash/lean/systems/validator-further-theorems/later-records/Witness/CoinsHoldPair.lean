import Validator.Statement
/-! Two well-formed notes exist, on every net and chain, whose public strings collide on 255 bits; they differ in nk only.
So a program that reads two values of nk from the coins of a load has a value of those coins at which Short holds whenever V accepts. -/
open Classical
namespace ByteValidator.Witness
theorem val_lt : ∀ s : Str, val s < 256 ^ s.length
  | [] => by decide
  | b :: s => by have := val_lt s; have := b.2; rw [val, List.length_cons, pow_succ]; omega
def nt (k : Wd 32) : Note := ⟨zero 64, k, zero 32, zero 32, 0, 0⟩
theorem fits (k) : (nt k).Fits := ⟨rfl, k.2, rfl, rfl, by simp [nt], by simp [nt]⟩
theorem pair (c : Cfg) (ch : Chain) : ∃ k k' : Wd 32, Pair nmf (ch.Pub c [nt k, nt k']) := by
  have b : ∀ x : Str, val (x.take 32) / 2 < 2 ^ 255 := fun x => by
    have := (val_lt (x.take 32)).trans_le (Nat.pow_le_pow_right (by decide) (List.length_take_le 32 x))
    have e : 256 ^ 32 = 2 * 2 ^ 255 := by norm_num
    omega
  obtain ⟨k, k', n, e⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun k : Wd 32 => (⟨_, b (H ((nt k).nkc c))⟩ : Fin (2 ^ 255))) (by
    rw [Fintype.card_fin, show Fintype.card (Wd 32) = 256 ^ 32 from (card_vector 32).trans (by simp)]; norm_num)
  refine ⟨k, k', (nt k).nkc c, (nt k').nkc c, .note (f := 0) (.head _) (by decide) (.head _), .note (f := 0) (.tail _ (.head _)) (by decide) (.head _), fun u => n ?_, ?_⟩
  · have t : ∀ k : Wd 32, ((nt k).nkc c).take 32 = k.1 := fun k => by
      simp only [Note.nkc, two, frame, nt, List.append_assoc]; exact List.take_left' k.2
    exact Subtype.ext ((t k).symm.trans (u ▸ t k'))
  · simp only [nmf]; rw [Fin.mk.inj e]
end ByteValidator.Witness
#print axioms ByteValidator.Witness.pair
