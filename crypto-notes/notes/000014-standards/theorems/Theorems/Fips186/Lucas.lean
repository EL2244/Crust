import Theorems.Fips186.Numbers
import Mathlib.NumberTheory.Zsqrtd.Basic

/-! FIPS 186-5, B.3.3: the Lucas test. -/
namespace Standards.Fips186
open scoped NumberTheorySymbols
variable {C : ℕ}

namespace Lucas

/-! ## Halving -/

/-- B.3.3, last paragraph: `A/2 mod C` is the one residue whose double is `A` modulo `C`. -/
theorem half_eq_iff [NeZero C] (odd : C % 2 = 1) {A x : ℤ} :
    half A C = x ↔ 0 ≤ x ∧ x < C ∧ 2 * x ≡ A [ZMOD C] := by
  have hC : (0 : ℤ) < C := by omega
  have two : IsCoprime (C : ℤ) 2 := ⟨1, -(C / 2), by omega⟩
  obtain ⟨B, e, hB⟩ : ∃ B, half A C = B % C ∧ 2 * B ≡ A [ZMOD C] := by
    refine ⟨_, coe_mod .., ?_⟩
    split
    · rw [show 2 * (A / 2) = A by omega]
    · rw [show 2 * ((A + C) / 2) = A + C by omega]; simp
  refine e ▸ ⟨?_, fun ⟨h0, h1, h⟩ => ?_⟩
  · rintro rfl
    exact ⟨Int.emod_nonneg _ hC.ne', Int.emod_lt_of_pos _ hC, ((Int.mod_modEq ..).mul_left 2).trans hB⟩
  · have := (hB.trans h.symm).dvd
    rw [← mul_sub] at this
    exact Eq.trans (Int.modEq_of_dvd (two.dvd_of_dvd_mul_left this)) (Int.emod_eq_of_lt h0 h1)

/-- B.3.3, last paragraph: the two ways agree. -/
theorem half_eq_half' [NeZero C] (odd : C % 2 = 1) (A : ℤ) : half A C = half' A C := by
  have hC : (0 : ℤ) < C := by omega
  rw [half_eq_iff odd, half', coe_mod]
  refine ⟨Int.emod_nonneg _ hC.ne', Int.emod_lt_of_pos _ hC, ((Int.mod_modEq ..).mul_left 2).trans ?_⟩
  rw [mul_left_comm, show 2 * ((C + 1 : ℤ) / 2) = C + 1 by omega, mul_add]
  simp

/-! ## Lucas sequences -/

/-- The Lucas sequences of the first and the second kind with the parameters `P = 1` and `Q`. -/
def U (Q : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | k + 2 => U Q (k + 1) - Q * U Q k

@[inherit_doc U]
def V (Q : ℤ) : ℕ → ℤ
  | 0 => 2
  | 1 => 1
  | k + 2 => V Q (k + 1) - Q * V Q k

variable {D Q : ℤ}

/-- B.3.3, steps 6.3.1 and 6.3.2: from the index `k` to `k + 1`. -/
theorem succ_index (h : D = 1 - 4 * Q) (k : ℕ) :
    2 * U Q (k + 1) = U Q k + V Q k ∧ 2 * V Q (k + 1) = V Q k + D * U Q k := by
  induction k with
  | zero => simp [U, V]
  | succ k ih => simp only [U, V]; grind

private theorem add (h : D = 1 - 4 * Q) (m k : ℕ) :
    2 * U Q (m + k) = U Q m * V Q k + V Q m * U Q k ∧ 2 * V Q (m + k) = V Q m * V Q k + D * U Q m * U Q k := by
  induction k with
  | zero => simp [U, V, mul_comm]
  | succ k ih => have := succ_index h k; have := succ_index h (m + k); rw [← add_assoc]; grind

/-- B.3.3, steps 6.1 and 6.2: from the index `k` to `2 k`. -/
theorem two_mul_index (h : D = 1 - 4 * Q) (k : ℕ) :
    U Q (2 * k) = U Q k * V Q k ∧ 2 * V Q (2 * k) = V Q k ^ 2 + D * U Q k ^ 2 := by
  have := add h k k; rw [two_mul k]; grind

/-- A prime `p` modulo which `D` is no square divides `U (p + 1)`. -/
private theorem dvd_U {p : ℕ} (hp : p.Prime) (odd : p % 2 = 1) (h : D = 1 - 4 * Q) (hD : J(D | p) = -1) :
    (p : ℤ) ∣ U Q (p + 1) := by
  have := Fact.mk hp
  have pow (k) : 2 * (1 + Zsqrtd.sqrtd : ℤ√D) ^ k = 2 ^ k * ⟨V Q k, U Q k⟩ := by
    induction k with
    | zero => ext <;> simp [U, V]
    | succ k ih =>
      have := succ_index h k
      rw [pow_succ, ← mul_assoc, ih, pow_succ, mul_assoc, mul_assoc]
      congr 1; ext <;> simp <;> grind
  obtain ⟨c, hc⟩ : (p : ℤ) ∣ D ^ (p / 2) + 1 := by
    have := legendreSym.eq_pow p D
    rw [← jacobiSym.legendreSym.to_jacobiSym] at hD
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [← this, hD]; simp
  have root : (Zsqrtd.sqrtd : ℤ√D) ^ p = ⟨0, p * c - 1⟩ := by
    rw [show (⟨0, p * c - 1⟩ : ℤ√D) = ((D ^ (p / 2) : ℤ) : ℤ√D) * Zsqrtd.sqrtd by ext <;> simp [← hc, -Int.cast_pow],
      Int.cast_pow, ← Zsqrtd.dmuld, ← sq, ← pow_mul, ← pow_succ, show 2 * (p / 2) + 1 = p by omega]
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp (1 : ℤ√D) Zsqrtd.sqrtd
  have e := pow (p + 1)
  rw [pow_succ, hr, root, show (2 : ℤ√D) ^ (p + 1) = (2 ^ (p + 1) : ℤ) by simp, Zsqrtd.smul_val] at e
  have := congrArg Zsqrtd.im e
  simp at this
  have two : IsCoprime (p : ℤ) 2 := ⟨1, -(p / 2), by omega⟩
  refine (two.pow_right (n := p + 1)).dvd_of_dvd_mul_left ?_
  exact ⟨2 * (D * r.im + c + r.re), by rw [← this]; ring⟩

/-! ## The choice of `D` -/

private theorem natAbs_sequence (i : ℕ) : (sequence i).natAbs = 5 + 2 * i := by
  rw [sequence, Int.natAbs_mul, Int.natAbs_pow]; simp; omega

private theorem sequence_emod (i : ℕ) : sequence i % 4 = 1 := by
  rcases i.even_or_odd with h | h <;> simp only [sequence, h.neg_one_pow] <;> obtain ⟨j, rfl⟩ := h <;> omega

/-- B.3.3, step 2: the sequence holds the integers `D ≡ 1` modulo 4 other than 1 and -3, by size. -/
theorem sequence_eq_iff {i : ℕ} : sequence i = D ↔ D % 4 = 1 ∧ D.natAbs = 5 + 2 * i := by
  have := natAbs_sequence i; have := sequence_emod i; omega

/-- B.3.3, step 2: the condition on the GCD holds whenever the search reaches a term. -/
theorem gcd_eq_one (odd : C % 2 = 1) {k : ℕ} (h : ∀ j < k, J(sequence j | C) ≠ 0) :
    Int.gcd C ((1 - sequence k) / 4) = 1 := by
  have : NeZero C := ⟨by omega⟩
  refine Nat.coprime_of_dvd fun p hp hC hQ => ?_
  have := natAbs_sequence k; have := sequence_emod k; have := hp.two_le
  have le := Nat.le_of_dvd (by omega) hQ
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by rintro rfl; simp at hC; omega)
  obtain ⟨j, hj, d⟩ : ∃ j < k, p ∣ 5 + 2 * j := by
    by_cases h3 : p = 3
    · exact ⟨2, by omega, by simp [h3]⟩
    · exact ⟨(p - 5) / 2, by omega, by rw [show 5 + 2 * ((p - 5) / 2) = p by omega]⟩
  refine h j hj (jacobiSym.eq_zero_iff_not_coprime.2 fun e => hp.one_lt.ne' ?_)
  exact Nat.eq_one_of_dvd_coprimes e (natAbs_sequence j ▸ d) hC

private theorem find_eq (i : ℕ) (h) (hi : ∀ j < i, J(sequence j | C) = 1) :
    ∃ k, (∀ j < k, J(sequence j | C) = 1) ∧ J(sequence k | C) ≠ 1 ∧
      find C i h = if J(sequence k | C) = -1 then some (sequence k) else none := by
  fun_induction find C i h with
  | case1 i h D hD => rw [Jacobi_eq] at hD; exact ⟨i, hi, by simp [D, hD.1], by simp [D, hD.1]⟩
  | case2 i h D _ h0 => rw [Jacobi_eq] at h0; exact ⟨i, hi, by simp [D, h0], by simp [D, h0]⟩
  | case3 i h D hD h0 ih =>
    rw [Jacobi_eq] at hD h0
    have := gcd_eq_one h.1 (k := i) fun j hj => by simp [hi j hj]
    have := jacobiSym.trichotomy D C
    exact ih fun j hj => by grind

/-- B.3.3, step 2: the search gives the first term whose Jacobi symbol is not 1, if that symbol is -1. -/
theorem find_eq_some (h) : find C 0 h = some D ↔
    ∃ k, D = sequence k ∧ J(sequence k | C) = -1 ∧ ∀ j < k, J(sequence j | C) = 1 := by
  obtain ⟨k, least, ne, e⟩ := find_eq 0 h nofun
  refine e ▸ ⟨fun h => ⟨k, by grind⟩, fun ⟨k', hk'⟩ => ?_⟩
  obtain rfl : k = k' := by grind
  grind

/-- B.3.3, step 2: the search returns COMPOSITE if that symbol is 0. -/
theorem find_eq_none (h) : find C 0 h = none ↔
    ∃ k, J(sequence k | C) = 0 ∧ ∀ j < k, J(sequence j | C) = 1 := by
  obtain ⟨k, least, ne, e⟩ := find_eq 0 h nofun
  have := jacobiSym.trichotomy (sequence k) C
  refine e ▸ ⟨fun h => ⟨k, by grind⟩, fun ⟨k', hk'⟩ => ?_⟩
  obtain rfl : k = k' := by grind
  grind

/-- B.3.3, step 1: the search would return COMPOSITE for a perfect square as well. -/
theorem find_of_isSquare (h) (sq : IsSquare C) : find C 0 h = none := by
  obtain ⟨x, rfl⟩ := sq
  refine Option.eq_none_iff_forall_ne_some.2 fun D e => ?_
  obtain ⟨k, -, hk, -⟩ := (find_eq_some h).1 e
  rw [← sq, jacobiSym.pow_right] at hk
  linarith [sq_nonneg J(sequence k | x)]

/-- A prime above 15 has a non-residue in the sequence before its first multiple. -/
private theorem exists_nonresidue {p : ℕ} (hp : p.Prime) (h15 : 15 < p) :
    ∃ i, 5 + 2 * i < p ∧ J(sequence i | p) = -1 := by
  have := Fact.mk hp
  have odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  by_contra! all
  have large (D : ℤ) (h4 : D % 4 = 1) (lt : D.natAbs < p) (h5 : 5 ≤ D.natAbs) : J(D | p) = 1 := by
    have e : sequence ((D.natAbs - 5) / 2) = D := sequence_eq_iff.2 (by omega)
    refine (jacobiSym.eq_one_or_neg_one ?_).resolve_right (e ▸ all _ (by omega))
    exact (Nat.coprime_of_lt_prime (by omega) lt hp).symm
  have one (D : ℤ) (h4 : D % 4 = 1) (lt : D.natAbs < p) : J(D | p) = 1 := by
    have := jacobiSym.mul_left 5 (-3) p
    rw [large _ (by omega) (by omega) (by omega), large 5 (by omega) (by omega) (by omega), one_mul] at this
    rcases show D = 1 ∨ D = -3 ∨ 5 ≤ D.natAbs by omega with rfl | rfl | h
    exacts [jacobiSym.one_left p, this.symm, large D h4 lt h]
  have shift (a : ℤ) : J(a - p | p) = J(a | p) := jacobiSym.mod_left' (by simp)
  have neg (a : ℤ) := jacobiSym.neg a (Nat.odd_iff.2 odd)
  rcases show p % 4 = 1 ∨ p % 4 = 3 by omega with h4 | h4
  · simp only [ZMod.χ₄_nat_one_mod_four h4, one_mul] at neg
    obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by rw [ZMod.ringChar_zmod_n]; omega)
    have lt := a.val_lt
    have ne : a.val ≠ 0 := fun e => ha (by simp [(ZMod.val_eq_zero a).1 e])
    refine ha ?_
    have : J(a.val | p) = 1 := by
      rcases show (a.val : ℤ) % 4 = 1 ∨ (-a.val : ℤ) % 4 = 1 ∨ (a.val - p : ℤ) % 4 = 1 ∨ (-(a.val - p) : ℤ) % 4 = 1 by
        omega with h | h | h | h <;> have := one _ h (by omega) <;> simpa only [neg, shift] using this
    simpa using ZMod.isSquare_of_jacobiSym_eq_one this
  · have h2 := one (-(2 - p)) (by omega) (by omega)
    have h6 := one (-(6 - p)) (by omega) (by omega)
    have h3 := one (-3) (by omega) (by omega)
    have := jacobiSym.mul_left 2 3 p
    simp only [neg, shift, ZMod.χ₄_nat_three_mod_four h4] at h2 h3 h6
    norm_num at this
    grind

/-! ## The test -/

private theorem foldl_down {α : Type} (P : ℕ → α → Prop) {r : ℕ} (f : α → Fin r → α) {s : α} (start : P r s)
    (step : ∀ (i : Fin r) s, P (i + 1) s → P i (f s i)) : P 0 ((List.finRange r).reverse.foldl f s) := by
  induction r generalizing s with
  | zero => exact start
  | succ r ih =>
    rw [List.finRange_succ_last, List.reverse_append, ← List.map_reverse]
    simpa [List.foldr_map] using ih _ (step (.last r) s start) fun i => step i.castSucc

end Lucas
open Lucas

/-- B.3.3: PROBABLY PRIME means that the first term `D` whose Jacobi symbol is not 1 has the symbol -1, and that `C`
divides the term `C + 1` of the Lucas sequence for `P = 1` and `Q = (1 - D) / 4`. -/
theorem Lucas_iff (odd : C % 2 = 1) : Lucas C ↔ ∃ k, J(sequence k | C) = -1 ∧ (∀ j < k, J(sequence j | C) = 1) ∧
    (C : ℤ) ∣ U ((1 - sequence k) / 4) (C + 1) := by
  simp only [Lucas, ite_pure_yield, List.forIn_pure_yield_eq_foldl]
  split
  next h =>
    simp only [perfectSquare, decide_eq_true_eq] at h
    refine iff_of_false nofun fun ⟨k, hk, _⟩ => ?_
    generalize Rat.floor _ = x at h
    rw [show C = x.natAbs ^ 2 by rw [← Int.natAbs_pow, ← h]; rfl, jacobiSym.pow_right] at hk
    linarith [sq_nonneg J(sequence k | x.natAbs)]
  split
  next _ D hD =>
    have : NeZero C := ⟨by omega⟩
    obtain ⟨k, rfl, hk, least⟩ := (find_eq_some _).1 hD
    have hC : (1 : ℤ) < C := by
      have : C ≠ 1 := by rintro rfl; simp at hk
      omega
    have hQ : sequence k = 1 - 4 * ((1 - sequence k) / 4) := by have := sequence_emod k; omega
    generalize hq : (1 - sequence k) / 4 = Q at hQ
    have halve {A B x : ℤ} (e : 2 * x = B) (h : B ≡ A [ZMOD C]) : half A C = x % C :=
      (half_eq_iff odd).2 ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega),
        ((Int.mod_modEq ..).mul_left 2).trans (e ▸ h)⟩
    generalize hs : List.foldl _ _ _ = s
    have : s = (U Q ((C + 1) / 2 ^ 0) % C, V Q ((C + 1) / 2 ^ 0) % C) := by
      refine hs ▸ foldl_down (fun i s => s = (U Q ((C + 1) / 2 ^ i) % C, V Q ((C + 1) / 2 ^ i) % C)) _ ?_ ?_
      · rw [Nat.div_eq_of_lt_le (k := 1) (by simpa using Nat.log2_self_le (by omega))
          (by simpa [pow_succ'] using Nat.lt_log2_self)]
        simp [U, V, Int.emod_eq_of_lt zero_le_one hC]
      · rintro i _ rfl
        have e := Nat.div_add_mod ((C + 1) / 2 ^ i.val) 2
        rw [Nat.div_div_eq_div_mul, ← pow_succ] at e
        generalize (C + 1) / 2 ^ (i.val + 1) = n at e
        have ⟨d1, d2⟩ := two_mul_index hQ n
        have ⟨s1, s2⟩ := succ_index hQ (2 * n)
        have m (x : ℤ) := (Int.mod_modEq x C).symm
        dsimp only
        rw [coe_mod, ← Int.mul_emod, ← d1, halve d2 (((m _).pow 2).add (((m _).pow 2).mul_left _)),
          halve s1 ((m _).add (m _)), halve s2 ((m _).add ((m _).mul_left _)), Nat.testBit_eq_decide_div_mod_eq, ← e]
        split <;> congr 3 <;> grind
    subst this
    simp only [pow_zero, Nat.div_one]
    refine ⟨fun h => ⟨k, hk, least, hq ▸ Int.dvd_of_emod_eq_zero (of_decide_eq_true h)⟩, fun ⟨k', hk'⟩ => ?_⟩
    obtain rfl : k = k' := by grind
    exact decide_eq_true (Int.emod_eq_zero_of_dvd (hq ▸ hk'.2.2))
  next no => exact iff_of_false nofun fun ⟨k, hk, least, _⟩ => no _ ((find_eq_some _).2 ⟨k, rfl, hk, least⟩)

/-- B.3.3: every odd prime passes but 5 and 11, for which step 2 meets the candidate itself in the sequence. -/
theorem Lucas_prime (hp : C.Prime) (odd : C % 2 = 1) : Lucas C ↔ C ≠ 5 ∧ C ≠ 11 := by
  by_cases h15 : C ≤ 15
  · revert hp odd; revert C; decide +kernel
  refine iff_of_true ((Lucas_iff odd).2 ?_) (by omega)
  have ex := exists_nonresidue hp (by omega)
  have ⟨lt, hk⟩ := Nat.find_spec ex
  refine ⟨_, hk, fun j hj => ?_, dvd_U hp odd (by have := sequence_emod (Nat.find ex); omega) hk⟩
  refine (jacobiSym.eq_one_or_neg_one ?_).resolve_right fun e => Nat.find_min ex hj ⟨by omega, e⟩
  have := natAbs_sequence j
  exact (Nat.coprime_of_lt_prime (by omega) (by omega) hp).symm

/-- B.3.3: the least composite number that passes is `323 = 17 · 19`. -/
theorem Lucas_pseudoprime : IsLeast {C | ¬C.Prime ∧ ∃ odd, Lucas C odd} 323 := by
  refine ⟨⟨by decide +kernel, by decide, by decide +kernel⟩, fun C ⟨hC, odd, h⟩ => by_contra fun lt => ?_⟩
  have : ∀ C < 323, ∀ odd, Lucas C odd → C.Prime := by decide +kernel
  exact hC (this C (by omega) odd h)

end Standards.Fips186
