import Standards.Sp800186Second
import Theorems.Sp800186.BinaryRoutines

/-! The polynomial basis of the second text has the operations of `GF2`. Both types are `BitVec m`. -/
namespace Standards.Sp800186Second.Agree
open Polynomial
variable {m : ℕ} {r : BitVec m}

private theorem product (a b : BitVec m) :
    polynomialOfNat (PolyBasis.product a b) = polynomial a * polynomial b ∧ PolyBasis.product a b < 2 ^ (m + m) := by
  have key (l : List (Fin m)) (c : ℕ) (hc : c < 2 ^ (m + m)) :
      let c' := l.foldl (fun c i => if a[i] then c ^^^ b.toNat <<< i.val else c) c
      polynomialOfNat c' = polynomialOfNat c + (l.map fun i => monomial i.val (bit a[i])).sum * polynomial b ∧
        c' < 2 ^ (m + m) := by
    induction l generalizing c with
    | nil => simpa
    | cons i l ih =>
      have : b.toNat <<< i.val < 2 ^ (m + m) := by
        rw [Nat.shiftLeft_eq, pow_add]
        exact Nat.mul_lt_mul'' b.isLt (Nat.pow_lt_pow_right one_lt_two i.isLt)
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      split
      · rename_i h
        obtain ⟨e, lt⟩ := ih _ (Nat.xor_lt_two_pow hc this)
        refine ⟨?_, lt⟩
        rw [e, polynomialOfNat_xor, polynomialOfNat_shiftLeft, polynomialOfNat_toNat, h, ← C_mul_X_pow_eq_monomial]
        simp only [bit, ↓reduceIte, map_one]; ring
      · rename_i h
        simpa [bit, h] using ih c hc
  have := key (List.finRange m) 0 (Nat.two_pow_pos _)
  rw [polynomialOfNat_zero, zero_add, ← Fin.sum_univ_def] at this
  simpa [PolyBasis.product, ite_pure_yield, polynomial] using this

private theorem reduce (c : ℕ) (hc : c < 2 ^ (m + m)) :
    residue r (PolyBasis.reduce r c) = .mk _ (polynomialOfNat c) := by
  have key (k c : ℕ) (hc : c < 2 ^ (m + k)) :
      let c' := (List.range k).foldr (fun i c => if c.testBit (m + i) then c ^^^ (2 ^ m + r.toNat) <<< i else c) c
      AdjoinRoot.mk (modulus r) (polynomialOfNat c') = .mk _ (polynomialOfNat c) ∧ c' < 2 ^ m := by
    induction k generalizing c with
    | zero => simpa
    | succ k ih =>
      simp only [List.range_succ, List.foldr_append, List.foldr_cons, List.foldr_nil]
      have high (i : ℕ) (h : m + k < i) : c.testBit i = false :=
        Nat.testBit_lt_two_pow (hc.trans_le (Nat.pow_le_pow_right two_pos h))
      by_cases h : c.testBit (m + k)
      · simp only [h, ↓reduceIte]
        obtain ⟨e, lt⟩ := ih (c ^^^ (2 ^ m + r.toNat) <<< k) (Nat.lt_pow_two_of_testBit _ fun i hi => by
          have f (j : ℕ) (h : m ≤ j) : (2 ^ m + r.toNat).testBit j = decide (m = j) := by
            rw [← Nat.mul_one (2 ^ m), Nat.two_pow_add_eq_or_of_lt r.isLt, Nat.mul_one, Nat.testBit_or,
              Nat.testBit_two_pow, Nat.testBit_lt_two_pow (r.isLt.trans_le (Nat.pow_le_pow_right two_pos h))]; simp
          rw [Nat.testBit_xor, Nat.testBit_shiftLeft, f _ (by omega)]
          rcases hi.eq_or_lt with rfl | hi
          · simp [h]
          · simp [high i hi]; omega)
        refine ⟨?_, lt⟩
        simp [e, polynomialOfNat_xor, polynomialOfNat_shiftLeft, polynomialOfNat_modulus]
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        exact ih c (Nat.lt_pow_two_of_testBit _ fun i hi => by
          rcases hi.eq_or_lt with rfl | hi
          exacts [by simpa using h, high i hi])
  obtain ⟨e, lt⟩ := key m c hc
  rw [← e, residue, ← polynomialOfNat_toNat, ← List.map_coe_finRange_eq_range, List.foldr_map]
  rw [← List.map_coe_finRange_eq_range, List.foldr_map] at lt
  simp [PolyBasis.reduce, ite_pure_yield, Nat.mod_eq_of_lt lt]

theorem sameMul : (inferInstance : Mul (PolyBasis r)) = (inferInstance : Mul (GF2 m r)) := by
  refine congrArg Mul.mk (funext₂ fun a b => (residue_bijective r).1 ?_)
  rw [reduce _ (product a b).2, (product a b).1]
  exact (map_mul ..).trans (residue_mul r a b).symm

theorem samePow : (inferInstance : Pow (PolyBasis r) ℕ) = (inferInstance : Pow (GF2 m r) ℕ) :=
  congrArg (fun i : Mul (BitVec m) => Pow.mk (iterate i.mul 1#m)) sameMul

theorem sameAddSub : (inferInstance : Add (PolyBasis r)) = (inferInstance : Add (GF2 m r)) ∧
    (inferInstance : Sub (PolyBasis r)) = (inferInstance : Sub (GF2 m r)) := ⟨rfl, rfl⟩

theorem PolyBasis.inverse {odd} (x : GF2 m r) : PolyBasis.inverse (r := r) x = Sp800186.inverse (K := .binary m r odd) x :=
  congrArg (fun i : Pow (BitVec m) ℕ => i.pow x (2 ^ m - 2)) samePow

/-- The field has more than two elements, so that `0^(q - 2) = 0`. -/
class IsField (r : BitVec m) : Prop where
  irreducible : Irreducible (modulus r)
  odd : m % 2 = 1
  one_lt : 1 < m

instance [h : IsField r] : Fact (Irreducible (modulus r)) := ⟨h.irreducible⟩

theorem PolyBasis.inverse_eq_inv [h : IsField r] (x : PolyBasis r) :
    Sp800186Second.PolyBasis.inverse x = Inv.inv (α := GF2 m r) x :=
  (PolyBasis.inverse (odd := h.odd) x).trans (Sp800186.inverse_binary x h.one_lt)

theorem sameDiv [IsField r] : (inferInstance : Div (PolyBasis r)) = (inferInstance : Div (GF2 m r)) :=
  congrArg Div.mk (funext₂ fun a b => congrArg₂ (fun (i : Mul (BitVec m)) c => i.mul a c) sameMul (PolyBasis.inverse_eq_inv b))

theorem mul_eq (a b : PolyBasis r) : a * b = HMul.hMul (α := GF2 m r) (β := GF2 m r) a b :=
  congrArg (fun i : Mul (BitVec m) => i.mul a b) sameMul
theorem pow_eq (a : PolyBasis r) (k : ℕ) : a ^ k = HPow.hPow (α := GF2 m r) a k :=
  congrArg (fun i : Pow (BitVec m) ℕ => i.pow a k) samePow
theorem div_eq [IsField r] (a b : PolyBasis r) : a / b = HDiv.hDiv (α := GF2 m r) (β := GF2 m r) a b :=
  congrArg (fun i : Div (BitVec m) => i.div a b) sameDiv

end Standards.Sp800186Second.Agree
