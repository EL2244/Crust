import DecodingToLWE.Rounding.Intervals

/-! # From the modulus Q to a multiple q = c Q

The first entry of a vector is multiplied by c and gets uniform low digits. The other entries get uniform high digits, and the
corresponding entries of the secret are multiplied by c. So the inner product is multiplied by c and gets low digits, which the
rounding ignores. -/

noncomputable section
namespace DecodingToLWE
open Complexity Cryptography Matrix
variable {Q q c p n K : ℕ} [NeZero Q] [NeZero q] [NeZero c]

/-- The residue `x` with the digit `u` below it. -/
def withLowDigit (q : ℕ) (x : ZMod Q) (u : Fin c) : ZMod q := (c * x.val + u : ℕ)

/-- The residue `x` with the digit `u` above it. -/
def withHighDigit (q : ℕ) (x : ZMod Q) (u : Fin c) : ZMod q := (x.val + Q * u : ℕ)

/-- The first entry of a vector gets a low digit, and the others a high digit. -/
def withDigit (q : ℕ) : Fin (n + 1) → ZMod Q → Fin c → ZMod q := vecCons (withLowDigit q) fun _ => withHighDigit q

variable (multiple : q = c * Q)
include multiple

theorem uniform_of_onto {f : ZMod Q → Fin c → ZMod q} (onto : ∀ y, ∃ x u, f x u = y) :
    ((unif (ZMod Q)).bind fun x => (unif (Fin c)).map (f x)) = unif (ZMod q) :=
  (law_prod (Function.uncurry f)).symm.trans <| law_bijective <| (Fintype.bijective_iff_surjective_and_card _).2
    ⟨fun y => let ⟨x, u, h⟩ := onto y; ⟨(x, u), h⟩, by
      rw [Fintype.card_prod, ZMod.card, ZMod.card, Fintype.card_fin, multiple, mul_comm]⟩

theorem uniform_withLowDigit : ((unif (ZMod Q)).bind fun x => (unif (Fin c)).map (withLowDigit q x)) = unif (ZMod q) :=
  uniform_of_onto multiple fun y => ⟨(y.val / c : ℕ), ⟨y.val % c, Nat.mod_lt _ (NeZero.pos c)⟩, by
    rw [withLowDigit, ZMod.val_cast_of_lt (Nat.div_lt_of_lt_mul (y.val_lt.trans_eq multiple)), Nat.div_add_mod,
      ZMod.natCast_zmod_val]⟩

theorem uniform_withHighDigit : ((unif (ZMod Q)).bind fun x => (unif (Fin c)).map (withHighDigit q x)) = unif (ZMod q) :=
  uniform_of_onto multiple fun y =>
    ⟨y.val, ⟨y.val / Q, Nat.div_lt_of_lt_mul (y.val_lt.trans_eq (multiple.trans (mul_comm _ _)))⟩, by
      rw [withHighDigit, ZMod.val_natCast, Nat.mod_add_div, ZMod.natCast_zmod_val]⟩

/-- Rounding ignores the low digit. -/
theorem roundDown_low_digit (fits : c = 1 ∨ p ∣ Q) (N : ℕ) (u : Fin c) :
    roundDown p ((c * N + u : ℕ) : ZMod q) = roundDown p (N : ZMod Q) := by
  have quotient : p * (c * N + u) / q = p * N / Q := by
    rw [multiple]
    obtain rfl | ⟨D, rfl⟩ := fits
    · rw [show u.val = 0 by omega, one_mul, one_mul, add_zero]
    · have p0 : 0 < p := Nat.pos_of_ne_zero (left_ne_zero_of_mul (NeZero.ne (p * D)))
      rw [mul_left_comm c, Nat.mul_div_mul_left _ _ p0, Nat.mul_div_mul_left _ _ p0, ← Nat.div_div_eq_div_mul,
        Nat.mul_add_div (NeZero.pos c), Nat.div_eq_of_lt u.2, add_zero]
  rw [← Int.cast_natCast (R := ZMod q), ← Int.cast_natCast (R := ZMod Q), roundDown_intCast, roundDown_intCast]
  exact congrArg _ (by exact_mod_cast quotient)

/-- The label is still right, for the secret (1, c x). -/
theorem roundDown_withDigit (fits : c = 1 ∨ p ∣ Q) (u : Fin (n + 1) → Fin c) (a : Fin (n + 1) → ZMod Q) (x : Fin n → ZMod Q) :
    roundDown p ((fun j => withDigit q j (a j) (u j)) ⬝ᵥ vecCons 1 fun j => ((c * (x j).val : ℕ) : ZMod q)) =
      roundDown p (a ⬝ᵥ vecCons 1 x) := by
  have zero : (c * Q : ZMod q) = 0 := by rw [← Nat.cast_mul, ← multiple, ZMod.natCast_self]
  have old : a ⬝ᵥ vecCons 1 x = ((a 0).val + ∑ j, (a j.succ).val * (x j).val : ℕ) := by
    simp only [dotProduct, Fin.sum_univ_succ, cons_val_zero, cons_val_succ, mul_one, Nat.cast_add, Nat.cast_sum,
      Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [old, ← roundDown_low_digit multiple fits _ (u 0)]
  refine congrArg (roundDown p) ?_
  simp only [withDigit, dotProduct, Fin.sum_univ_succ, cons_val_zero, cons_val_succ, mul_one, withLowDigit, withHighDigit,
    Nat.cast_add, Nat.cast_sum, Nat.cast_mul]
  rw [mul_add, add_right_comm, Finset.mul_sum]
  congr 2
  exact Finset.sum_congr rfl fun j _ => by linear_combination ((u j.succ).val * (x j).val : ZMod q) * zero

/-- **Rounding from a multiple of the modulus is as hard.** -/
theorem Attackers.CannotLearn.lift [NeZero p] {𝒜 : Attackers} {secret : Law (Fin n → ZMod Q)}
    (h : 𝒜.CannotLearn (secret.map (vecCons 1)) (roundedTo p) (K ^ 50)) (bounds : Bounds K q (n + 1)) (small : Q ≤ K)
    (le : p ≤ q) (fits : c = 1 ∨ p ∣ Q) :
    𝒜.CannotLearn ((secret.map fun x j => ((c * (x j).val : ℕ) : ZMod q)).map (vecCons 1)) (roundedTo p) K := by
  refine h.keep_labels bounds (bounds.len_le le) (.pure ()) ((unif (Fin c)).iid (Fin (n + 1)))
    (fun _ u a j => withDigit q j (a j) (u j)) (fun _ x => vecCons 1 fun j => ((c * (x j.succ).val : ℕ) : ZMod q))
    (fun _ u => ?efficient) (.of_eq rfl (by positivity)) (fun _ => ?uniform) (fun _ u a x hx => ?right) ?unrelated
  case efficient =>
    have ⟨_, _, _, _⟩ := bounds
    exact (HasCirc.pi_const fun j => bounds.table small (withDigit q j · (u j)) (IsProj.apply j)).mono (by poly)
  case uniform =>
    have each (j : Fin (n + 1)) : ((unif (ZMod Q)).bind fun x => (unif (Fin c)).map (withDigit q j x)) = unif (ZMod q) :=
      j.cases (uniform_withLowDigit multiple) fun _ => uniform_withHighDigit multiple
    have all := congrArg Law.pi (funext each)
    simp only [Law.pi_bind, Law.pi_map] at all
    rw [unif_fun, unif_fun]
    exact all
  case right =>
    obtain ⟨x, -, rfl⟩ := Law.mem_support_map.1 hx
    exact congrArg Law.pure (roundDown_withDigit multiple fits u a x)
  case unrelated =>
    rw [← uniform_withLowDigit multiple]
    simp only [Law.bind_bind, Law.map_bind, roundedTo, withLowDigit, roundDown_low_digit multiple fits, Law.bind_const,
      ZMod.natCast_zmod_val]
    rfl

end DecodingToLWE
