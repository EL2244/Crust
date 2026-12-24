import Standards.Fips186
import Theorems.Sp80056a.ECC

/-! The method with extra random bits is that of FIPS 186-5, A.2.1, for `t = 64`. The string that the testing of
candidates accepts gives the key pair of A.2.2. -/
namespace Standards.Sp80056a.ECC
variable {K : Fq} (D : Domain K)

theorem extraRandomBits_fips186 {s bits} {k : KeyPair D} (h : extraRandomBits D s bits = some k) :
    Fips186.keyPairExtraBits D 64 bits = some (k.d, some k.Q) := by
  obtain ⟨hs, m, b, rfl, e⟩ := (extraRandomBits_eq_some_iff D).1 h
  have : ∀ r ∈ table24, 224 ≤ len r.1.2.n := by decide +kernel
  have l : 224 ≤ len D.n := this _ (strength_eq_some D hs)
  have l' : Fips186.len D.n = len D.n := if_no (NeZero.ne _) ..
  have two := two_le_n (D := D) (by simp [hs])
  have lt := (len_le_iff D.n _).1 le_rfl
  have bias (r : ℕ) : ¬(2 * (r / (D.n - 1 : ℚ)) * (1 - r / (D.n - 1)) * (D.n - 1) > 1 / 2 ^ 64 * (2 ^ (len D.n + 64) : ℕ)) := by
    have : (D.n : ℚ) < 2 ^ len D.n := by exact_mod_cast lt
    have : (2 : ℚ) ≤ D.n := by exact_mod_cast two
    push_cast
    rw [pow_add, show (1 : ℚ) / 2 ^ 64 * (2 ^ len D.n * 2 ^ 64) = 2 ^ len D.n by field_simp]
    generalize r / (D.n - 1 : ℚ) = ρ
    generalize (2 : ℚ) ^ len D.n = B, (D.n : ℚ) = n at *
    have := mul_nonneg (sq_nonneg (ρ - 1 / 2)) (show 0 ≤ n - 1 by linarith)
    rw [gt_iff_lt, not_lt]; linarith
  have le : ¬2 ^ (len D.n + 64) < D.n := by rw [pow_add]; omega
  obtain ⟨⟨d, _⟩, Q⟩ := k
  obtain rfl : d = _ := e
  simp only [Fips186.keyPairExtraBits, Fips186.modularReduction, l', l.not_gt, Vector.length_toList, le, bias, dite_false,
    ite_false, gt_iff_lt, lt_irrefl, or_self, Option.bind_eq_bind, Option.bind_some, val_mod, ← Int.natCast_mod, Int.toNat_natCast]
  exact congrArg (fun Q => some (_, Q)) m.symm

theorem testingCandidates_fips186 {s bits} {k : KeyPair D} (h : testingCandidates D s bits = some (some k)) :
    ∃ j b e, bits j = some b ∧ Fips186.keyPairRejection D (some (b.cast e)) = some (k.d, some k.Q) := by
  obtain ⟨hs, m, j, b, -, e, le, e'⟩ := (testingCandidates_eq_some_iff D).1 h
  have : ∀ r ∈ table24, 224 ≤ len r.1.2.n := by decide +kernel
  have l : 224 ≤ len D.n := this _ (strength_eq_some D hs)
  have l' : Fips186.len D.n = len D.n := if_no (NeZero.ne _) ..
  have two := two_le_n (D := D) (by simp [hs])
  have lt := (len_le_iff D.n _).1 le_rfl
  obtain ⟨⟨d, _⟩, Q⟩ := k
  obtain rfl : d = _ := e'
  refine ⟨j, b, l'.symm, e, ?_⟩
  have c (X : Bits) (e : X = b.toList) : Fips186.discard X D.n = some ⟨natOfBitsMsb b + 1, by omega⟩ := by
    simp [e, Fips186.discard, Fips186.bitStringToInteger, le, lt.not_ge, show ¬D.n ≤ 1 by omega]
  simp only [Fips186.keyPairRejection, l', l.not_gt, ite_false, Option.bind_eq_bind, Option.bind_some]
  rw [c _ (Vector.toList_cast ..)]
  exact congrArg (fun Q => some (_, Q)) m.symm

end Standards.Sp80056a.ECC
