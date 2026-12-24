import ShiftAbsorption
/-! Two sums in one word, n = 32 h + t, and a field in which the hypotheses hold. -/
open Finset
namespace HashRowRounds
/-- two lanes of w bits, then 0 -/
def two (w : ℕ) (f g : Bits) (n : ℕ) : ZMod 2 := if n < w then f n else if n < 2 * w then g (n - w) else 0

/-- One skip point of row group 0: the weighted sum vanishes iff both sums are right. -/
theorem word {K : Type} [Field K] [Algebra (ZMod 2) K] {x : K} (hx : x ≠ 0) {w : ℕ} (hw : 0 < w)
    (hl : LinearIndependent (ZMod 2) fun n : Fin (2 * w) => x ^ (n : ℕ)) (a b m o a' b' m' o' : Bits) :
    ∑ n ∈ range (2 * w), x ^ n * lane x (two w (fA w m o) (fA w m' o')) (two w (fB w a b m o) (fB w a' b' m' o'))
      (two w (fC w a b m o) (fC w a' b' m' o')) (two w (fP w a m) (fP w a' m')) (two w (fP w b m) (fP w b' m')) n = 0 ↔
    val w o = (val w a + val w b + val w m) % 2 ^ w ∧ val w o' = (val w a' + val w b' + val w m') % 2 ^ w := by
  have lo : ∀ (f g : Bits) t, t < w → two w f g t = f t := fun f g t h => if_pos h
  have hi : ∀ (f g : Bits) t, t < w → two w f g (w + t) = g t := fun f g t h => by
    rw [two, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  have lo' : ∀ (a m a' m' : Bits) t, t < w → two w (fP w a m) (fP w a' m') (t + 1) = fP w a m (t + 1) := by
    intro a m a' m' t h
    rcases Nat.lt_or_ge (t + 1) w with h1 | h1
    · exact lo _ _ _ h1
    · have e : t + 1 = w + 0 := by omega
      rw [e, hi _ _ 0 hw]; simp [fP, sh]
  have hi' : ∀ (a m a' m' : Bits) t, t < w → two w (fP w a m) (fP w a' m') (w + t + 1) = fP w a' m' (t + 1) := by
    intro a m a' m' t h
    rcases Nat.lt_or_ge (t + 1) w with h1 | h1
    · exact hi _ _ _ h1
    · rw [two, if_neg (by omega), if_neg (by omega), fP, if_neg (by omega)]
  rw [shift_iff hx hl _ _ _ _ _ (by rw [lo _ _ 0 hw]; simp [fP, sh]) (by rw [two, if_neg (by omega), if_neg (by omega)]),
    ← block w a b m o hw, ← block w a' b' m' o' hw]
  constructor
  · intro h
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · simpa only [E, row, lo _ _ t ht, lo' _ _ _ _ t ht] using h t (by omega)
    · simpa only [E, row, hi _ _ t ht, hi' _ _ _ _ t ht] using h (w + t) (by omega)
  · rintro ⟨h1, h2⟩ n hn
    rcases Nat.lt_or_ge n w with h | h
    · simpa only [E, row, lo _ _ n h, lo' _ _ _ _ n h] using h1 n h
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
      have ht : t < w := by omega
      simpa only [E, row, hi _ _ t ht, hi' _ _ _ _ t ht] using h2 t ht

/-- The hypotheses are met in GF(2^64). -/
theorem word_field : ∃ x : GaloisField 2 64, x ≠ 0 ∧
    LinearIndependent (ZMod 2) fun n : Fin (2 * 32) => x ^ (n : ℕ) := by
  let p := Field.powerBasisOfFiniteOfSeparable (ZMod 2) (GaloisField 2 64)
  have hd : p.dim = 2 * 32 := by rw [← p.finrank, GaloisField.finrank 2 (by norm_num)]
  have hl := p.basis.linearIndependent
  rw [p.coe_basis] at hl
  have hl' : LinearIndependent (ZMod 2) fun n : Fin (2 * 32) => p.gen ^ (n : ℕ) := by
    revert hl; generalize p.gen = g; rw [← hd]; exact id
  exact ⟨p.gen, by simpa using hl'.ne_zero ⟨1, by norm_num⟩, hl'⟩
end HashRowRounds
