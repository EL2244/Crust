import Vrf.Vole.Gadget.Statement
/-! # Irreducible polynomials of degrees 7 to 22 -/
namespace Vrf.Vole.Crt
open Polynomial Vrf.Math Faest

/-- The low parts of 128/d irreducible polynomials of degree d. -/
def stock : ℕ → List ℕ
  | 7 => [3, 9, 15, 17, 29, 39, 43, 57, 63, 65, 75, 83, 85, 101, 111, 113, 119, 125]
  | 8 => [27, 29, 43, 45, 57, 63, 77, 95, 99, 101, 105, 113, 119, 123, 135, 139]
  | 9 => [3, 17, 23, 27, 33, 45, 51, 75, 89, 95, 101, 105, 111, 119]
  | 10 => [9, 15, 27, 29, 39, 45, 53, 71, 83, 99, 101, 111]
  | 11 => [5, 23, 43, 45, 71, 99, 101, 113, 123, 141, 149]
  | 12 => [9, 23, 33, 51, 53, 63, 77, 83, 105, 119]
  | 13 => [27, 39, 53, 83, 101, 111, 139, 141, 159]
  | 14 => [33, 43, 51, 57, 63, 83, 95, 101, 123]
  | 15 => [3, 17, 23, 45, 53, 95, 111, 119]
  | 16 => [43, 45, 57, 63, 71, 83, 141, 189]
  | 17 => [9, 15, 33, 45, 51, 63, 65]
  | 18 => [9, 39, 63, 77, 119, 123, 129]
  | 19 => [39, 63, 71, 83, 89, 99]
  | 20 => [9, 15, 23, 33, 71, 83]
  | 21 => [5, 39, 63, 101, 111, 123]
  | 22 => [3, 39, 43, 57, 101]
  | _ => []
/-- X^(2^i) modulo w. -/
def frob (w : ℕ) : ℕ → ℕ | 0 => pmod 2 w | i + 1 => (fun r => pmod (clmul r r) w) (frob w i)
theorem poly_frob {w : ℕ} (h : w ≠ 0) (i : ℕ) : poly w ∣ X ^ 2 ^ i - poly (frob w i) := by
  have m (q : F2[X]) : poly w ∣ q - q %ₘ poly w := ⟨q /ₘ poly w, by rw [modByMonic_eq_sub_mul_div]; ring⟩
  induction i with
  | zero => rw [frob, poly_pmod h, ← poly_two_pow]; exact m _
  | succ i ih =>
    have := (ih.mul_right (X ^ 2 ^ i + poly (frob w i))).add (m (poly (frob w i) * poly (frob w i)))
    rw [frob, poly_pmod h, poly_clmul]
    convert this using 1
    rw [pow_succ, pow_mul]; ring
/-- Ben-Or's test: a polynomial that is coprime to X^(2^i) - X for i up to half its degree has no small factor. -/
theorem irreducible_of_frob {w : ℕ} (h : w ≠ 0) (t : ∀ i ∈ List.range' 1 (w.log2 / 2), coprime 200 w (frob w i ^^^ 2)) :
    irreducible w := by
  refine List.all_eq_true.2 fun d hd => bne_iff_ne.2 fun z => ?_
  obtain ⟨lo, hi⟩ := List.mem_range'_1.1 hd
  have m := poly_isMonicOfDegree (w := d) (by omega)
  have dv : poly d ∣ poly w := by rw [← modByMonic_eq_zero_iff_dvd m.monic, ← poly_pmod (by omega), z, poly_zero]
  have l : d.log2 ≤ w.log2 / 2 := by
    rw [Nat.shiftLeft_eq, ← pow_succ'] at hi
    have := Nat.two_pow_pos (w.log2 / 2)
    exact Nat.lt_succ_iff.1 ((Nat.log2_lt (by omega)).2 (by omega))
  obtain ⟨q, iq, qd⟩ := exists_irreducible_of_natDegree_pos (f := poly d) (by
    rw [m.natDegree_eq]; exact (Nat.le_log2 (by omega)).2 lo)
  have le := (natDegree_le_of_dvd qd m.monic.ne_zero).trans (m.natDegree_eq.trans_le l)
  have c := isCoprime_of_coprime (t q.natDegree (List.mem_range'_1.2 ⟨iq.natDegree_pos, by omega⟩))
  have a : q ∣ X ^ 2 ^ q.natDegree - X := by simpa using iq.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.1 dvd_rfl
  refine iq.not_isUnit (c.isUnit_of_dvd' (qd.trans dv) ?_)
  have := a.sub ((qd.trans dv).trans (poly_frob h q.natDegree))
  rw [poly_xor, show poly 2 = X from (poly_two_pow 1).trans (pow_one _), ← CharTwo.sub_eq_add]
  convert this using 1; ring
theorem stock_good : ∀ d ∈ List.range' 7 16, (stock d).Nodup ∧ (stock d).length = 128 / d ∧
    ∀ x ∈ stock d, x < 2 ^ d ∧ x < 200 ∧ irreducible (2 ^ d + x) := fun d hd => by
  have : ∀ d ∈ List.range' 7 16, (stock d).Nodup ∧ (stock d).length = 128 / d ∧ ∀ x ∈ stock d, x < 2 ^ d ∧ x < 200 ∧
      ∀ i ∈ List.range' 1 ((2 ^ d + x).log2 / 2), coprime 200 (2 ^ d + x) (frob (2 ^ d + x) i ^^^ 2) := by decide +kernel
  exact (this d hd).imp_right (.imp_right fun h x hx => ⟨(h x hx).1, (h x hx).2.1, irreducible_of_frob (by positivity) (h x hx).2.2⟩)
end Vrf.Vole.Crt
