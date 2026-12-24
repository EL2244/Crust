import RefutingSat.Encryption.Lookup
import RefutingSat.Encryption.Rekey

/-!
# The new generator is sparse (end of Proposition 9.3)

Let the old juntas read `2 ^ h` bits, and let `B` bound the size of the puzzle. The seed and the number of terms of the
new generator are at most `B ^ (h + 6)`. It matters that the exponent is only the logarithm of the degree: this is what
allows the constants to be chosen.
-/

noncomputable section
namespace RefutingSat
open Complexity Cryptography Finset Rekey
open Classical
set_option synthInstance.maxSize 2048

variable {R W V D A Terms T K Key : Type} [Bits R] [Fintype W] [Fintype V] [Fintype D] [Fintype A] [Fintype Terms]
  [Fintype T] [Fintype K] [Fintype Key] {l k h B N d n z L : ℕ}

/-- An output of the new generator is a short sum of low terms, high terms and masks, and each of them reads few bits of
the seed. -/
theorem isSparse_program (scopes : A × Terms → D → V) (q : A → Low V l)
    (data : MaskKey V D l → (A × Terms → T → Junta K Key) × (A × Terms → F2)) (α : A) (degree : l ≤ k)
    (reads : Fintype.card D + 2 ^ (l + 1) * Fintype.card K ≤ k) :
    IsSparse k ((Fintype.card V + 1) ^ l + Fintype.card Terms * Nat.card (High D l) * (1 + Fintype.card T))
      (program scopes q data · α) := by
  obtain ⟨c, expand⟩ := DegLE.exists_tuple (f := (q α).1) (q α).2
  have low := IsSparse.sum (k := k) univ fun J : Monomial V l =>
    .single (fun (seed : Seed V D Key l) i => (J i).elim 1 seed.1) (fun u => c J * ∏ i, u i)
      (.pi fun i => .elim _ (.const 1) IsProj.id.fst) (by simpa [len_fun] using degree)
  have high := IsSparse.sum (k := k) univ fun t : Terms => .sum univ fun I : High D l =>
    .single (fun (seed : Seed V D Key l) i => seed.1 (scopes (α, t) i))
      (fun X => (data (maskKey (scopes (α, t)) I)).2 (α, t) * monom I.1 X) (by fun_prop) (by simp [len_fun]; omega)
  have unmask := IsSparse.sum (k := k) univ fun t : Terms => .sum univ fun I : High D l => .sum univ fun t' : T =>
    let j := (data (maskKey (scopes (α, t)) I)).1 (α, t) t'
    .single (fun seed : Seed V D Key l =>
        (fun i => seed.1 (scopes (α, t) i), fun p i => seed.2 (maskKey (scopes (α, t)) I) p (j.reads i)))
      (fun y => High.mask I ⟨id, j.table⟩ y.2 y.1) (by fun_prop) (by simpa [len_prod, len_fun] using reads)
  refine (((low.add high).add unmask).congr fun seed => congrArg (· + _ + _) (expand seed.1)).mono (le_of_eq ?_)
  simp only [card_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_option, Fintype.card_fin]
  ring

/-- **A sparse cipher and a hard puzzle give a pseudorandom lookup matrix.** -/
theorem JuntaCipher.lookupMatrix [Nonempty T] (cipher : JuntaCipher T K Key (2 ^ n * 2 ^ z) N (d + 7))
    (C : HiddenBit R W Key N (d + 4)) (reads : Fintype.card K ≤ 2 ^ h) (deep : 2 ^ h + 10 ≤ d)
    (few_coordinates : Fintype.card (Coordinate W Key) + 1 ≤ B) (short_sums : Fintype.card T ≤ B)
    (few_positions : 2 ^ (h + (2 + 2 ^ h)) ≤ B) (short_key : Fintype.card Key ≤ B) (eight : 8 ≤ B)
    (wide : B ^ (h + 6) ≤ 2 ^ z) (few_tables : 2 ^ 2 ^ (2 * h + 4) ≤ z) (large : 2 ^ z ≤ N)
    (few_rows : 2 ^ n * 2 ^ n ≤ N)
    (few_juntas : juntaCount (Fintype.card K) (Fintype.card Key) ≤ N) (level : 2 ^ (L + 1) ≤ N) :
    Generic.LookupMatrix n (2 ^ (2 * h + 4)) z z L := by
  have power {e} (le : e ≤ h + 6) : B ^ e ≤ 2 ^ z := (Nat.pow_le_pow_right (by omega) le).trans wide
  have coordinates : Fintype.card (Coordinate W Key) ≤ B := by omega
  have monomials : Fintype.card (Monomial (Coordinate W Key) h) ≤ B ^ h := by
    rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin]
    gcongr
  have terms : Fintype.card (Term W Key T h) ≤ B ^ (h + 3) :=
    calc _ = _ * Fintype.card (Coordinate W Key) * Fintype.card (Option F2 × F2 × T) := by
          rw [Fintype.card_prod, Fintype.card_prod]
      _ ≤ B ^ h * B * (B * B) := Nat.mul_le_mul (Nat.mul_le_mul monomials coordinates) (by simp; nlinarith)
      _ = _ := by ring
  have high : Fintype.card (High (Position K h) (h + 1)) ≤ B :=
    (Fintype.card_subtype_le _).trans (le_trans (by simpa using Nat.pow_le_pow_right two_pos (by omega)) few_positions)
  have keys : Fintype.card (MaskKey (Coordinate W Key) (Position K h) (h + 1)) ≤ B ^ (h + 3) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, pow_succ' B]
    gcongr
  have shares : 2 ^ (h + 1 + 1) ≤ B := (Nat.pow_le_pow_right two_pos (by omega)).trans few_positions
  have room {e} (le : e ≤ h + 5) : B ^ e + 2 * (B ^ (h + 3) * B * B) + 2 ≤ 2 ^ z := by
    have := Nat.pow_le_pow_right (by omega : 0 < B) le
    have := Nat.pow_pos (n := h + 5) (by omega : 0 < B)
    have := (Nat.mul_le_mul_left (B ^ (h + 5)) eight).trans wide
    change _ + 2 * B ^ (h + 5) + 2 ≤ _
    omega
  obtain ⟨γ, _, garbling⟩ := cipher.exists_generator (Slots (Str n) W Key h) <|
    calc _ = 2 ^ n * (Fintype.card (Monomial (Coordinate W Key) h) * Fintype.card (Coordinate W Key) * 3) := by
          simp [mul_assoc]
      _ ≤ 2 ^ n * (B ^ h * B * B) := by gcongr; omega
      _ ≤ _ := Nat.mul_le_mul_left _ (power (e := h + 2) (by omega))
  obtain ⟨γ', ideal, masking⟩ := cipher.exists_generator (Str n × Term W Key T h)
    ((Fintype.card_prod ..).trans_le (Nat.mul_le_mul (by simp) (terms.trans (power (by omega)))))
  have below {a} (e) (le : a ≤ B ^ e) (low : e ≤ h + 6) : a ≤ N := (le.trans (power low)).trans large
  have small : Small W Key T K h N :=
    ⟨below 2 (by simp at coordinates; nlinarith) (by omega), below _ keys (by omega),
      below 1 (by rwa [pow_one]) (by omega), below _ terms (by omega), below 1 (by rwa [pow_one]) (by omega), few_juntas⟩
  have exponential : h < 2 ^ h := Nat.lt_two_pow_self
  have secure : 2 ^ (L + 1) ≤ budget N d := le_budget (by omega)
  refine lookupMatrix_of_sparse (generator := generator C γ ideal) (fun G mem α => ?_) ?_ few_tables
    (Indist.mono (generator_pseudorandom C small (d := d) (by omega) (by rw [pow_add]; omega) garbling
      (Alike.mono masking) le_rfl (by simpa using few_rows)) (by omega)
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast secure)))
  · simp only [generator, programs, Law.mem_support_bind, Law.mem_support_map] at mem
    obtain ⟨coins, -, q, -, data, -, rfl⟩ := mem
    have lookups : h + (2 + Fintype.card K) + 2 ^ (h + 1 + 1) * Fintype.card K ≤ 2 ^ (2 * h + 4) := by
      rw [show 2 ^ (2 * h + 4) = 16 * (2 ^ h * 2 ^ h) by ring, pow_succ, pow_succ]
      linarith [Nat.mul_le_mul_left (2 ^ h) reads, Nat.le_mul_self (2 ^ h), Nat.zero_le h]
    refine (isSparse_program _ q data α (le_trans (le_add_right (by omega)) lookups) (by simpa using lookups)).mono ?_
    calc _ ≤ B ^ (h + 1) + B ^ (h + 3) * B * (2 * B) := by rw [Nat.card_eq_fintype_card]; gcongr; omega
      _ ≤ _ := by linarith [room (e := h + 1) (by omega)]
  · calc _ = Fintype.card (Coordinate W Key) +
          Fintype.card (MaskKey (Coordinate W Key) (Position K h) (h + 1)) *
            (2 ^ (h + 1 + 1) * Fintype.card Key) + 2 := by
          simp [len_prod, len_fun]
      _ ≤ B + B ^ (h + 3) * (B * B) + 2 := by gcongr
      _ ≤ _ := by linarith [room (e := 1) (by omega), Nat.zero_le (B ^ (h + 3) * B * B)]

end RefutingSat
