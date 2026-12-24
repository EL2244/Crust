import LinkProofs.HeaderObjects
/-! Sums in 72 bits. -/
namespace PrimeDesign.CircuitLink
theorem and255 (h : K) : (h &&& 255).toNat = h.toNat % 256 := by rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 8
theorem net_add {a b c d lo co h co' : Nat} (h1 : lo + 2 ^ 64 * co = a + c + 0) (h2 : h + 2 ^ 64 * co' = b + d + co) :
    BitVec.ofNat 72 (a + 2 ^ 64 * b) + .ofNat 72 (c + 2 ^ 64 * d) = .ofNat 72 (lo + 2 ^ 64 * (h % 256)) :=
  BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
theorem net_neg {v lo : Nat} {co : K} (hb : Bit co) (hv : v < 2 ^ 64) (h1 : lo + 2 ^ 64 * co.toNat = 0 + (2 ^ 64 - 1 - v) + 1) :
    -BitVec.ofNat 72 v = .ofNat 72 (lo + 2 ^ 64 * (kmul 255 (co ^^^ 1)).toNat) := BitVec.eq_of_toNat_eq (by
  rcases hb with rfl | rfl
  · rw [show (kmul 255 ((0 : K) ^^^ 1)).toNat = 255 by decide +kernel]; rw [show (0 : K).toNat = 0 from rfl] at h1
    simp only [BitVec.toNat_neg, BitVec.toNat_ofNat]; omega
  · rw [show (kmul 255 ((1 : K) ^^^ 1)).toNat = 0 by decide +kernel]; rw [show (1 : K).toNat = 1 from rfl] at h1
    simp only [BitVec.toNat_neg, BitVec.toNat_ofNat]; omega)
theorem ofInt72 {n : BitVec 72} {u f : Nat} (h : (n.toNat + MAX) % 2 ^ 72 = (u + f) % 2 ^ 72) : n = .ofInt 72 ((u : Int) - MAX + f) :=
  BitVec.eq_of_toNat_eq (by have := n.isLt; rw [BitVec.toNat_ofInt]; unfold MAX at *; omega)
theorem add_nat {a b n : K} (h : n = a + b) (ha : a.toNat + b.toNat < 2 ^ 64) : n.toNat = a.toNat + b.toNat := by rw [h, BitVec.toNat_add]; omega
theorem sub_nat {a b n : K} (h : n = a - b) (ha : b.toNat ≤ a.toNat) : n.toNat = a.toNat - b.toNat := by have := a.isLt; rw [h, BitVec.toNat_sub]; omega
end PrimeDesign.CircuitLink
