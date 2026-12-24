import SecretSBoxes.Scheme.Format.WeakPrf
import SecretSBoxes.Scheme.PseudorandomSum

/-!
# A shallow pseudorandom function (Lemma 7.6, second half)

Write each pointer as a unit vector. A lookup is then an inner product, so a sum of products of `K` lookups has
multiplicative depth `1 + log K`.
-/

set_option synthInstance.maxSize 4096
noncomputable section
namespace SecretSBoxes.Scheme
open Complexity Cryptography Fintype

variable {I : Type} [Fintype I] {K z : ℕ}

/-- Pointers, as unit vectors. -/
def unitVectors (p : I → Fin K → Str z) (i : I) (a : Fin K) (v : Str z) : F2 := if p i a = v then 1 else 0

/-- The sum of products, as a polynomial in the tables and those vectors. -/
def innerSum (x : (I → Str z → F2) × (I → Fin K → Str z → F2)) : F2 := ∑ i, ∏ a, ∑ v, x.2 i a v * x.1 i v

theorem innerSum_unitVectors (T : I → Str z → F2) (p : I → Fin K → Str z) : innerSum (T, unitVectors p) = lookupSum T p := by
  simp [innerSum, unitVectors, lookupSum]

theorem innerSum_formula {e : ℕ} (factors : K ≤ 2 ^ e) :
    HasFormula (innerSum (I := I) (K := K) (z := z)) (card I * (2 ^ e * (2 ^ z * 2 + 1)) + 1) (1 + e) := by
  have term (i a v) : HasFormula (fun x : (I → Str z → F2) × (I → Fin K → Str z → F2) => x.2 i a v * x.1 i v) 2 1 :=
    .mul (s := 1) (t := 1) (.proj (by fun_prop)) (.proj (by fun_prop))
  exact (HasFormula.sum Finset.univ fun i _ => .prod e Finset.univ (by simpa using factors) (Nat.succ_pos _)
    fun a _ => .sum Finset.univ fun v _ => term i a v).mono (by simp) le_rfl

/-- A pseudorandom sum with at most `2 ^ e` factors is a generalized weak PRF of any depth above `e`. -/
theorem PseudorandomSum.shallowWeakPrf {n e w D L L' : ℕ} (sum : PseudorandomSum K z (2 ^ (4 * n + 3)) L')
    (factors : K ≤ 2 ^ e) (depth : e < D) (long : e ≤ z) (short : z ≤ n) (width : 3 * z + 4 ≤ w)
    (level : L + 6 * (4 * n + 3) ≤ L') : Generic.ShallowWeakPrf n w D L := by
  obtain ⟨I, _, pointers, tables, few, secure⟩ := sum
  have mono {a b : ℕ} (le : a ≤ b) : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right two_pos le
  have one_le (k : ℕ) : 1 ≤ (2 ^ z) ^ k := Nat.one_le_pow _ _ (Nat.two_pow_pos z)
  have K_le : K ≤ 2 ^ z := factors.trans (mono long)
  have wide : 16 * (2 ^ z) ^ 3 ≤ 2 ^ w := le_trans (le_of_eq (by ring)) (mono width)
  have spell_out : HasCirc (fun (p : Fin (2 ^ (4 * n + 3)) → I → Fin K → Str z) α => unitVectors (p α))
      (2 ^ (4 * n + 3 + 4 * z)) := by
    have entry (α i a v) := (hasCirc_eq_const v).comp (wires fun p : Fin (2 ^ (4 * n + 3)) → I → Fin K → Str z => p α i a)
    refine (HasCirc.pi_const fun α => .pi_const fun i => .pi_const fun a => .pi_const (entry α i a)).mono ?_
    calc _ = 2 ^ (4 * n + 3) * (card I * (K * (2 ^ z * z))) := by simp
      _ ≤ 2 ^ (4 * n + 3) * (2 ^ z * (2 ^ z * (2 ^ z * 2 ^ z))) := by have := z.lt_two_pow_self.le; gcongr
      _ = _ := by ring
  replace secure := pseudorandom_given_less (S' := 2 ^ L) secure spell_out <| calc
    _ ≤ 2 ^ (L + 8 * n + 3) + 2 ^ (L + 8 * n + 3) := Nat.add_le_add (mono (by omega)) (mono (by omega))
    _ ≤ _ := by rw [← mul_two, ← pow_succ]; exact mono (by omega)
  refine ((innerSum_formula (I := I) (z := z) factors).mono le_rfl (by omega)).shallowWeakPrf
    ((pointers.prod tables).map fun ω => (ω.2, fun α => unitVectors (ω.1 α))) ?secure ?lengths ?size
  case secure =>
    simp only [Law.map_map, innerSum_unitVectors]
    exact secure.mono le_rfl (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by omega)))
  case lengths => calc
    _ = card I * (1 + K) * 2 ^ z := by simp only [len_fun, len_F2, ↓card_word, card_fin, N]; ring
    _ ≤ 2 ^ z * (2 ^ z + 2 ^ z) * 2 ^ z := by have := z.one_le_two_pow; gcongr
    _ ≤ _ := by linarith [one_le 3]
  case size => calc
    _ ≤ 4 * (2 ^ z * (2 ^ z * (2 ^ z * 2 + (2 ^ z) ^ 1)) + (2 ^ z) ^ 3) :=
      Nat.mul_le_mul_left 4 <| Nat.add_le_add
        (Nat.mul_le_mul few (Nat.mul_le_mul (mono long) (Nat.add_le_add_left (one_le 1) _))) (one_le 3)
    _ ≤ _ := by linarith

end SecretSBoxes.Scheme
