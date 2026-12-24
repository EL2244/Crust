import FeistelBeyondBirthday.Networks

/-! # A fresh entry sends a plaintext to a random place

This is lazy sampling, one entry at a time. Suppose that an event pins down where the plaintext `x` goes in round `h`, and implies
a second event that does not care what `x` reads there. Then the first event is at least `B` times less likely than the second. -/

noncomputable section
namespace FeistelBeyondBirthday
open Equiv Finset Function

namespace Outer
variable {G : Type} [AddCommGroup G] {r h i : ℕ} {key : Fin r → G → G} {x x' : G × G} {w : G}

/-- The state after round `h` consists of the entries read in rounds `h` and `h + 1`. -/
theorem state_succ (hr : h < r) (key : Fin r → G → G) (x : G × G) :
    firstRounds feistelRound key (h + 1) x = (entry key h x, entry key (h + 1) x) := by
  simp only [entry, firstRounds_succ _ _ hr]; rfl

theorem entry_succ (hr : h < r) (key : Fin r → G → G) (x : G × G) :
    entry key (h + 1) x = (firstRounds feistelRound key h x).1 + key ⟨h, hr⟩ (entry key h x) := by
  simp only [entry, firstRounds_succ _ _ hr]; rfl

/-- Two plaintexts cannot collide in two rounds in a row. -/
theorem eq_of_collide_twice (hr : h < r) (first : entry key h x = entry key h x')
    (second : entry key (h + 1) x = entry key (h + 1) x') : x = x' :=
  (firstRounds feistelRound key (h + 1)).injective (by rw [state_succ hr, state_succ hr, first, second])

variable [DecidableEq G]

/-- The key with the word `w` written into the entry that `x` reads in round `h`. -/
def overwrite (h : ℕ) (x : G × G) (key : Fin r → G → G) (w : G) : Fin r → G → G :=
  fun i z => if i.val = h ∧ z = entry key h x then w else key i z

theorem overwrite_of_ne {i : Fin r} (hi : i.val ≠ h) : overwrite h x key w i = key i := funext fun _ => ite_eq_right fun e => hi e.1

theorem firstRounds_overwrite_of_le (hi : i ≤ h) :
    firstRounds feistelRound (overwrite h x key w) i = firstRounds feistelRound key i :=
  firstRounds_congr _ fun _ _ => overwrite_of_ne (by omega)

theorem entry_overwrite_of_le (hi : i ≤ h) : entry (overwrite h x key w) i x' = entry key i x' := by
  rw [entry, firstRounds_overwrite_of_le hi, entry]

/-- A plaintext that does not read the entry is not affected. -/
theorem firstRounds_overwrite_of_ne (hne : entry key h x' ≠ entry key h x) (i : ℕ) :
    firstRounds feistelRound (overwrite h x key w) i x' = firstRounds feistelRound key i x' := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [firstRounds, Perm.mul_apply, ih]
    split_ifs with hr
    · have : overwrite h x key w ⟨i, hr⟩ (entry key i x') = key ⟨i, hr⟩ (entry key i x') :=
        ite_eq_right (by rintro ⟨rfl, e⟩; exact hne e)
      exact Prod.ext rfl (congrArg (_ + ·) this)
    · rfl

theorem entry_overwrite_of_ne (hne : entry key h x' ≠ entry key h x) : entry (overwrite h x key w) i x' = entry key i x' :=
  congrArg Prod.snd (firstRounds_overwrite_of_ne hne i)

/-- Decrypting from the end back to a later round is not affected either. -/
theorem decrypt_overwrite (hi : h < i) (hr : i ≤ r) :
    firstRounds feistelRound (overwrite h x key w) i * (network feistelRound (overwrite h x key w))⁻¹ =
      firstRounds feistelRound key i * (network feistelRound key)⁻¹ := by
  suffices ∀ j, i ≤ j → firstRounds feistelRound (overwrite h x key w) i * (firstRounds feistelRound (overwrite h x key w) j)⁻¹ =
      firstRounds feistelRound key i * (firstRounds feistelRound key j)⁻¹ from this r hr
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    simp only [firstRounds, mul_inv_rev, ← mul_assoc, ih]
    split_ifs with hr
    · rw [overwrite_of_ne (show j ≠ h by omega)]
    · rfl

theorem overwrite_entry (hr : h < r) : overwrite h x key w ⟨h, hr⟩ (entry key h x) = w := ite_eq_left ⟨rfl, rfl⟩

theorem overwrite_self (hr : h < r) : overwrite h x key (key ⟨h, hr⟩ (entry key h x)) = key := by
  funext i z
  unfold overwrite
  split_ifs with e
  · obtain ⟨rfl, rfl⟩ := e; rfl
  · rfl

theorem overwrite_overwrite (w' : G) : overwrite h x (overwrite h x key w) w' = overwrite h x key w' := by
  funext i z
  rw [overwrite, entry_overwrite_of_le le_rfl]
  unfold overwrite
  split_ifs <;> rfl

/-- **Lazy sampling.** If `F` pins down the next entry of `x`, and implies `E` whatever `x` finds in round `h`, then
`Pr[F] ≤ Pr[E] / B`. -/
theorem pr_le_of_fresh [Fintype G] (hr : h < r) (x : G × G) {E F : (Fin r → G → G) → Prop}
    (ignores : ∀ key w, F key → E (overwrite h x key w))
    (pins : ∀ key w, F key → F (overwrite h x key w) → entry (overwrite h x key w) (h + 1) x = entry key (h + 1) x) :
    (unif (Fin r → G → G)).pr F ≤ (unif (Fin r → G → G)).pr E / Fintype.card G := by
  classical
  have count : #(univ.filter F ×ˢ (univ : Finset G)) ≤ #(univ.filter E) := by
    refine card_le_card_of_injOn (fun p => overwrite h x p.1 p.2) (fun p hp => by simpa using ignores _ _ (by simpa using hp)) ?_
    rintro ⟨key, w⟩ hF ⟨key', w'⟩ hF' (e : overwrite h x key w = overwrite h x key' w')
    obtain ⟨v, rfl⟩ : ∃ v, overwrite h x key v = key' :=
      ⟨key' ⟨h, hr⟩ (entry key' h x), by rw [← overwrite_overwrite (w := w), e, overwrite_overwrite, overwrite_self]⟩
    have same := pins key v (by simpa using hF) (by simpa using hF')
    rw [entry_succ hr, entry_succ hr, firstRounds_overwrite_of_le le_rfl, entry_overwrite_of_le le_rfl, overwrite_entry] at same
    rw [add_left_cancel same, overwrite_self] at e ⊢
    exact Prod.ext rfl (by simpa only [overwrite_entry] using congrFun (congrFun e ⟨h, hr⟩) (entry key h x))
  rw [card_product, card_univ] at count
  rw [le_div_iff₀ (Nat.cast_pos.2 Fintype.card_pos), pr_unif, pr_unif, div_mul_eq_mul_div]
  gcongr
  exact_mod_cast count

end Outer

end FeistelBeyondBirthday
