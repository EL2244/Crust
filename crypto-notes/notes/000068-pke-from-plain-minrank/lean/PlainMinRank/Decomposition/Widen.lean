import PlainMinRank.Decomposition.Narrow

/-! # Moving the outer bits of the middle into the rows and the columns -/

noncomputable section
namespace PlainMinRank
open Complexity

theorem digits_lt {x y a b : ℕ} (hx : x < 2 ^ a) (hy : y < 2 ^ b) : x + 2 ^ a * y < 2 ^ (a + b) :=
  pow_add 2 a b ▸ Nat.add_mul_lt_mul_of_lt_of_lt hx hy

/-- The number with the given low and high digits. -/
def digits {a b : ℕ} : Fin (2 ^ a) × Fin (2 ^ b) ≃ Fin (2 ^ (a + b)) :=
  (Equiv.prodComm _ _).trans (finProdFinEquiv.trans (finCongr (by ring)))

theorem digits_val {a b : ℕ} (x : Fin (2 ^ a)) (y : Fin (2 ^ b)) : (digits (x, y) : ℕ) = x + 2 ^ a * y := rfl

variable {H : Type} {e n c r : ℕ}

/-- The first `e` bits of the member's number join the row index, and the last `e` bits join the column index. -/
def widen : (Fin (2 ^ (e + (n + e))) → Matrix H H F2) →+ (Fin (2 ^ n) → Matrix (H × Fin (2 ^ e)) (H × Fin (2 ^ e)) F2) :=
  .mk' (fun T θ => .of fun x y => T (digits (x.2, digits (θ, y.2))) x.1 y.1) fun _ _ => rfl

theorem widen_apply (T : Fin (2 ^ (e + (n + e))) → Matrix H H F2) (θ x y) :
    widen T θ x y = T (digits (x.2, digits (θ, y.2))) x.1 y.1 := rfl

theorem widen_surjective : Function.Surjective (widen (H := H) (e := e) (n := n)) := fun T =>
  ⟨fun θ => .of fun x y => T (digits.symm (digits.symm θ).2).1 (x, (digits.symm θ).1) (y, (digits.symm (digits.symm θ).2).2),
    by ext; simp [widen_apply]⟩

/-- A cut that is still in the middle keeps its rank. -/
theorem FactorsAt.widen {T : Fin (2 ^ (e + (n + e))) → Matrix H H F2} (h : FactorsAt Fin.val (2 ^ (e + c)) r T) (le : c ≤ n) :
    FactorsAt Fin.val (2 ^ c) r (widen T) := by
  obtain ⟨κ, _, L, R, card, h⟩ := h
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
  refine ⟨κ, _, fun a => .of fun x => L (x.2 + 2 ^ e * a) x.1, fun b => .of fun k y => R (b + 2 ^ d * y.2) k y.1, card,
    fun θ => ?_⟩
  ext x y
  have lt := digits_lt x.2.2 (Nat.mod_lt θ c.two_pow_pos)
  have split : (digits (x.2, digits (θ, y.2)) : ℕ) = x.2 + 2 ^ e * (θ % 2 ^ c) + 2 ^ (e + c) * (θ / 2 ^ c + 2 ^ d * y.2) := by
    rw [digits_val, digits_val]
    conv_lhs => rw [← Nat.mod_add_div θ (2 ^ c)]
    ring
  rw [widen_apply, h, split, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.mod_eq_of_lt lt,
    Nat.div_eq_of_lt lt, zero_add]
  rfl

end PlainMinRank
