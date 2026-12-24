import RandomizedEncodings.Stacking.Arity
import RandomizedEncodings.Junk.Polynomials

/-!
# Degree reduction (Proposition 9.1)

This is the loop of Figure 3, without the step from one layer to the next. Polynomial calls become lookups of large
arity, by laying their terms on top of each other. Those become lookups of logarithmic arity, by stacking. The paper's
parameters `n`, `r`, `log N`, `d` and `1 / ε` are all taken equal to `2 ^ k`.
-/

noncomputable section

namespace RandomizedEncodings

open Complexity Finset

/-- If `m` calls at a time have an encoding, then it can be applied to `m` instances of any encoding by such calls. -/
theorem Stacking.instances {Y ι κ : Type} [Finite ι] [Finite κ] {ψ : Y → F2} {C : Call Y} {C' : κ → Call Y}
    {m n T D T' D' : ℕ} (h : EncodedBy (key ι ψ) {C} n T D) (h' : Encodes (calls fun _ : Fin m => C) (calls C') T' D') :
    ∃ (K : Type) (_ : Finite K), Nat.card K ≤ n ∧
      Encodes (key (Fin m × ι) ψ) (calls fun j : K × κ => C' j.2) (T + T') (D + D') := by
  obtain ⟨K, _, C₀, hn, hC, h⟩ := h
  obtain rfl : C₀ = fun _ => C := funext hC
  have first := (h.copies (Fin m)).rename_left (A := key (Fin m × ι) ψ) (Equiv.refl _) fun _ ha b i => ha (b, i)
  have second := (h'.copies K).rename_left (A := copies (Fin m) (calls fun _ : K => C)) (Equiv.prodComm K (Fin m))
    fun _ ha j b => ha b j
  refine ⟨K, inferInstance, hn, (first.trans second).trans (.of_subset (T := 0) (D := 0) ?_)⟩
  exact fun _ ha j => ha j.1 j.2

/-- The losses to the junk and to the stack together stay below `1 / t`. -/
theorem Stacking.losses {t size m : ℝ} (ht : 1 ≤ t) (hm : 0 ≤ m) (junk : (8 * t - 1) * size ≤ 8 * t * m) :
    (32 * t + 6) * size ≤ (1 + 1 / t) * (32 * t - 1) * m := by
  have inv : 1 / t * t = 1 := one_div_mul_cancel (by linarith)
  have inv_le : 1 / t ≤ 1 := (div_le_one (by linarith)).2 ht
  have size_le : size ≤ 2 * m := le_of_mul_le_mul_left (by nlinarith) (by linarith : 0 < 8 * t - 1)
  have factor : 32 * t + 20 ≤ (1 + 1 / t) * (32 * t - 1) := by linarith
  linarith [mul_le_mul_of_nonneg_right factor hm]

/-- **Proposition 9.1.** An encoding of a key by polynomial calls of degree `2 ^ k` gives an encoding of a key `M` times
as long by lookups of arity `O(k)`, whose rate is larger by a factor of at most `1 + 2 ^ -k`. -/
theorem degree_reduction : ∃ C : ℕ, ∀ k ≥ 1, ∀ (Y Ω N : Type) [Fintype Ω] [Fintype N] (q : Ω → Y → F2)
    (v : N → Y → F2), IsFamily q (2 ^ k) (2 ^ k) v → Fintype.card N ≤ 2 ^ 2 ^ k →
    ∀ (ψ : Y → F2) (B n T D : ℕ), 1 ≤ B → EncodedBy (key (Fin B) ψ) {polynomial v (2 ^ k)} n T D →
    ∃ M n' : ℕ, 1 ≤ M ∧ M ≤ 2 ^ 2 ^ (C * k) ∧ (n' : ℝ) ≤ (1 + 1 / 2 ^ k) * (M * n) ∧
      EncodedBy (key (Fin (M * B)) ψ) (lookupsOf (C * k) (sumsOf (2 ^ (C * k)) (Set.range q))) n'
        (T + 2 ^ (C * k)) (T + D + 2 ^ (C * k)) := by
  obtain ⟨C, hC⟩ := Stacking.arity_reduction
  refine ⟨10 * C + 14, fun k hk Y Ω N _ _ q v hq hN ψ B n T D hB given => ?_⟩
  have := hq.nonempty
  have mono {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  have lt_pow := k.lt_two_pow_self
  -- Add up the terms: `m` polynomial calls become one lookup for each list of `b` symbols.
  obtain ⟨m, hm, ρ, hρ, E, dec, hE, -, hT⟩ := polynomials_from_lookups (d := 2 ^ k) (a := 2 ^ (3 * k + 6))
    (k := 2 * 2 ^ k) hq Nat.one_le_two_pow Nat.one_le_two_pow Nat.one_le_two_pow (by omega)
    (hN.trans (mono (by omega))) (mono (by omega)) (le_of_eq (by ring))
  have hb : 2 ^ k * 2 ^ (3 * k + 6) = 2 ^ (4 * k + 6) := by ring
  generalize 2 ^ k * 2 ^ (3 * k + 6) = b at *
  have card_lists : Nat.card (Fin b → Ω) = Fintype.card Ω ^ b := by simp
  have lists_le : Nat.card (Fin b → Ω) ≤ 2 ^ (2 ^ k * b) := by
    rw [card_lists, pow_mul]
    exact Nat.pow_le_pow_left hq.card_le b
  obtain ⟨K, _, hK, lookups⟩ := Stacking.instances given ⟨ρ, hρ, E, dec, hE, hT, .of_linear dec lists_le⟩
  have one_le : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  have lists_pos : (0 : ℝ) < Fintype.card Ω ^ b := pow_pos (Nat.cast_pos.2 Fintype.card_pos) b
  have junk : (8 * 2 ^ k - 1 : ℝ) * Fintype.card Ω ^ b ≤ 8 * 2 ^ k * m := by
    have small : (8 * 2 ^ k : ℝ) / 2 ^ (2 * 2 ^ k) ≤ 1 := (div_le_one (by positivity)).2 <|
      le_trans (le_of_eq (by ring)) (pow_le_pow_right₀ one_le_two (by omega : k + 3 ≤ 2 * 2 ^ k))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (by positivity))
    rw [← mul_assoc, mul_sub, mul_one, mul_one_div]
    exact mul_le_mul_of_nonneg_right (by linarith) lists_pos.le
  have m_pos : 0 < m := Nat.pos_of_ne_zero fun h => by
    rw [h, Nat.cast_zero, mul_zero] at junk
    exact absurd junk (not_le.2 (mul_pos (by linarith) lists_pos))
  have m_le : m ≤ 2 ^ (2 ^ k * b) := (Nat.card_fin m).ge.trans ((Nat.le.intro hE.card_coins).trans lists_le)
  -- Stack the tables, opening one run in `2 ^ (k + 5)`, and shift in the Fourier basis.
  have : Nonempty (Fin m × Fin B) := ⟨(⟨0, m_pos⟩, ⟨0, hB⟩)⟩
  have hkb : k + 5 < b := by have := (4 * k + 6).lt_two_pow_self; omega
  obtain ⟨U, hU, U_le, stacked⟩ := hC (10 * k) (by omega) b (hb ▸ mono (by omega)) (k + 5) (by omega) hkb
    Y Ω K _ q ψ _ _ (Nat.card_eq_fintype_card.trans_le (hq.card_le.trans (mono (mono (by omega))))) lookups
  rw [show (10 * C + 14) * k = C * (10 * k) + 14 * k by ring]
  generalize C * (10 * k) = c at *
  have room : 8 * 2 ^ c ≤ 2 ^ (c + 14 * k) := le_trans (le_of_eq (by ring)) (mono (by omega : c + 3 ≤ c + 14 * k))
  have room' : 8 * (2 ^ k * b) ≤ 2 ^ (c + 14 * k) :=
    le_trans (le_of_eq (by rw [hb]; ring)) (mono (by omega : 5 * k + 9 ≤ c + 14 * k))
  have := Nat.le_mul_of_pos_left b (Nat.two_pow_pos k)
  have closed_pos : 1 < 2 ^ (k + 5) := Nat.one_lt_two_pow (by omega)
  rw [mul_assoc 4] at stacked
  refine ⟨U * (2 ^ (k + 5) - 1) * m, _, Nat.mul_pos (Nat.mul_pos hU (by omega)) m_pos, ?_, ?_,
    ((stacked.shorten (by simp [mul_assoc])).of_subset
      (Stacking.subset_smallLookups (by omega) (by omega) subset_rfl)).mono le_rfl (by omega) (by omega)⟩
  · calc _ ≤ 2 ^ 2 ^ c * 2 ^ (k + 5) * 2 ^ (2 ^ k * b) := Nat.mul_le_mul (Nat.mul_le_mul U_le (Nat.sub_le _ _)) m_le
      _ ≤ _ := by rw [← pow_add, ← pow_add]; exact mono (by omega)
  · have rate := mul_le_mul (mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).2 hK) U.cast_nonneg)
      (Stacking.losses one_le m.cast_nonneg junk) (by positivity) (by positivity)
    rw [Nat.card_prod, card_lists]
    push_cast [Nat.cast_sub closed_pos.le]
    exact le_trans (le_of_eq (by ring)) (rate.trans_eq (by ring))

end RandomizedEncodings
