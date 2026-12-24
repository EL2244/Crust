import Mathlib.Data.Int.CardIntervalMod
import Standards.Sec1
import Theorems.Fips186.Numbers

/-! A.2, A.3.1, A.3.2 and A.4: random numbers in `[1, n - 1]`. -/
namespace Standards.Fips186
variable {X : Bits} {n : ℕ} {ε : ℚ}

/-- A.4.1: `ρ` for strings of `l` bits. -/
def ρ (l n : ℕ) : ℚ := (2 ^ l % (n - 1) : ℕ) / (n - 1)

theorem modularReduction_eq_some {h} {x : Interval n} : modularReduction X n ε h = some x ↔
    n ≤ 2 ^ X.length ∧ 2 * ρ X.length n * (1 - ρ X.length n) * (n - 1) ≤ ε * 2 ^ X.length ∧ ε ≤ 1 / 2 ^ 64 ∧
      x = bitStringToInteger X % (n - 1) + 1 := by
  have : NeZero (n - 1) := ⟨by omega⟩
  have e : ((bitStringToInteger X : ℤ) mod (n - 1)).val = bitStringToInteger X % (n - 1) := by
    have := coe_mod (bitStringToInteger X) (n - 1); omega
  simp only [modularReduction, ρ, Option.ite_none_left_eq_some, Option.some.injEq, Subtype.ext_iff, e, not_or, not_lt,
    Nat.cast_pow, Nat.cast_ofNat, and_assoc, eq_comm (b := x.val)]

/-- 2.1, A.4.1: for a uniform string of `l` bits, the bias of the output is at most `ρ (1 - ρ) (n - 1) / 2^l`, which
step 2 keeps below `ε / 2`. -/
theorem bias (l : ℕ) (hn : 2 ≤ n) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 (n - 1)) :
    (((Finset.range (2 ^ l)).filter (· % (n - 1) + 1 ∈ S)).card : ℚ) / 2 ^ l - S.card / (n - 1) ≤
      ρ l n * (1 - ρ l n) * (n - 1) / 2 ^ l := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 0 < m := by omega
  simp only [ρ, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at *
  generalize hN : 2 ^ l = N
  have count : ((Finset.range N).filter (· % m + 1 ∈ S)).card = S.card * (N / m) + (S.filter (· ≤ N % m)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (s := Finset.filter _ (Finset.range N)) (f := (· % m + 1)) (t := S)
      (fun x hx => by simpa using (Finset.mem_filter.1 hx).2),
      Finset.card_filter (· ≤ N % m), ← smul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have := Finset.mem_Icc.1 (hS hj)
    have e := Nat.count_modEq_card N hm (j - 1)
    rw [Nat.count_eq_card_filter_range, Nat.mod_eq_of_lt (show j - 1 < m by omega)] at e
    rw [show (if j ≤ N % m then 1 else 0) = if j - 1 < N % m then 1 else 0 by congr 1; simp; omega, ← e,
      Finset.filter_filter]
    congr 1; ext x
    simp only [Finset.mem_filter, Nat.ModEq, Nat.mod_eq_of_lt (show j - 1 < m by omega)]
    exact and_congr_right fun _ => ⟨fun h => by omega, fun h => ⟨by rwa [h, Nat.sub_add_cancel this.1], by omega⟩⟩
  have h1 : (S.filter (· ≤ N % m)).card ≤ N % m := by
    simpa using Finset.card_le_card (t := Finset.Icc 1 (N % m)) fun j hj => by
      have := Finset.mem_filter.1 hj; have := Finset.mem_Icc.1 (hS this.1); simp; omega
  have h2 := Finset.card_filter_le S (· ≤ N % m)
  have h3 := (Nat.mod_lt N hm).le
  have h4 : (2 : ℚ) ^ l = m * (N / m : ℕ) + (N % m : ℕ) := by exact_mod_cast hN.trans (Nat.div_add_mod N m).symm
  rw [count]
  generalize (S.filter (· ≤ N % m)).card = a at *
  generalize S.card = s, N % m = r, N / m = q at *
  have : (0 : ℚ) < m := by exact_mod_cast hm
  qify at h1 h2 h3
  rw [sub_le_iff_le_add, div_add' _ _ _ (by positivity), div_le_div_iff_of_pos_right (by positivity), h4]
  field_simp
  push_cast
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h3), mul_nonneg (sub_nonneg.2 h2) (Nat.cast_nonneg (α := ℚ) r)]

/-- 2.1, A.4.1: over all strings of `l` bits, the bias of the output is at most half the threshold. -/
theorem modularReduction_bias (l : ℕ) (h) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 (n - 1)) :
    (((Finset.range (2 ^ l)).filter fun x =>
      (modularReduction (bitsMsb (.ofNat l x)) n ε h).any (·.val ∈ S)).card : ℚ) / 2 ^ l - S.card / (n - 1) ≤ ε / 2 := by
  have value {x} (hx : x ∈ Finset.range (2 ^ l)) : bitStringToInteger (bitsMsb (.ofNat l x)) = x := by
    rw [bitStringToInteger, natOfBitsMsb_bitsMsb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Finset.mem_range.1 hx)]
  by_cases takes : 2 * ρ l n * (1 - ρ l n) * (n - 1) ≤ ε * 2 ^ l
  · refine le_trans (sub_le_sub_right ?_ _) ((bias l h.1 S hS).trans ?_)
    · gcongr with x hx
      simp only [Option.any_eq_true, modularReduction_eq_some, value hx, decide_eq_true_eq]
      rintro ⟨y, ⟨-, -, -, e⟩, hy⟩; exact e ▸ hy
    · rw [div_le_iff₀ (by positivity)]; linarith
  · rw [Finset.filter_false_of_mem fun x _ => by
      simp only [Option.any_eq_true, modularReduction_eq_some, Vector.length_toList]; tauto]
    have : (2 : ℚ) ≤ n := by exact_mod_cast h.1
    have : (0 : ℚ) ≤ S.card / (n - 1) := div_nonneg (Nat.cast_nonneg _) (by linarith)
    simp only [Finset.card_empty, Nat.cast_zero, zero_div]; linarith [h.2]

/-- A.4.2: each output comes from one string. -/
theorem discard_eq_some {x : Interval n} : discard X n = some x ↔ n < 2 ^ X.length ∧ bitStringToInteger X + 1 = x := by
  have := x.2
  simp only [discard, Option.dite_none_left_eq_some, Option.some.injEq, Subtype.ext_iff]
  exact ⟨fun ⟨_, _, e⟩ => ⟨by omega, e⟩, fun ⟨_, e⟩ => ⟨by omega, by omega, e⟩⟩

/-- A.3.1: with `t` extra bits, A.4.1 never refuses. -/
theorem secretExtraBits_eq_some {t} {X : Returned (len n + t)} {k : Interval n} : secretExtraBits n t X = some k ↔
    224 ≤ len n ∧ 64 ≤ t ∧ ∃ b ∈ X, k = bitStringToInteger b % (n - 1) + 1 := by
  simp only [secretExtraBits, Option.dite_none_left_eq_some, Option.ite_none_left_eq_some, Option.bind_eq_bind,
    Option.bind_eq_some_iff, modularReduction_eq_some, not_lt, exists_prop, Option.mem_def, Vector.length_toList]
  refine and_congr_right fun _ => and_congr_right fun ht => exists_congr fun b => and_congr_right fun _ =>
    ⟨fun h => h.2.2.2, fun h => ⟨?_, ?_, ?_, h⟩⟩
  · exact (lt_two_pow_len n).le.trans (Nat.pow_le_pow_right two_pos (by omega))
  · have : (n : ℚ) < 2 ^ len n := by exact_mod_cast lt_two_pow_len n
    have : (1 : ℚ) ≤ n := by have := k.2; exact_mod_cast (show 1 ≤ n by omega)
    rw [pow_add, show (1 / 2 ^ t * (2 ^ len n * 2 ^ t) : ℚ) = 2 ^ len n by field_simp]
    nlinarith [mul_nonneg (sq_nonneg (2 * ρ (len n + t) n - 1)) (sub_nonneg.2 this)]
  · exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two ht)

theorem secretRejection_eq_some {X : Returned (len n)} {k : Interval n} : secretRejection n X = some k ↔
    224 ≤ len n ∧ ∃ b ∈ X, bitStringToInteger b + 1 = k := by
  simp [secretRejection, Option.bind_eq_some_iff, discard_eq_some, lt_two_pow_len]

variable {K : Fq} {D : Domain K} {d : Interval D.n} {Q : Point K}

/-- A.2.1, A.2.2: the pair is that of SEC 1, 3.2.1, for the number that A.4 returns. -/
theorem keyPairExtraBits_eq_some {l t h} {X : Returned l} : keyPairExtraBits D t X h = some (d, Q) ↔
    224 ≤ len D.n ∧ (∃ b ∈ X, ∃ h, modularReduction b D.n (1 / 2 ^ t) h = some d) ∧ Q = (Sec1.generateKeyPair D d).Q := by
  simp only [keyPairExtraBits, Option.dite_none_left_eq_some, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq, Prod.mk.injEq, not_lt, Sec1.generateKeyPair, Option.mem_def]
  exact ⟨fun ⟨h, b, hb, _, e, rfl, e'⟩ => ⟨h, ⟨b, hb, _, e⟩, e'.symm⟩, fun ⟨h, ⟨b, hb, _, e⟩, e'⟩ => ⟨h, b, hb, _, e,
    rfl, e'.symm⟩⟩

theorem keyPairRejection_eq_some {X} : keyPairRejection D X = some (d, Q) ↔
    secretRejection D.n X = some d ∧ Q = (Sec1.generateKeyPair D d).Q := by
  simp only [keyPairRejection, secretRejection, Option.ite_none_left_eq_some, Option.bind_eq_bind,
    Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq, Prod.mk.injEq, Sec1.generateKeyPair]
  exact ⟨fun ⟨h, b, hb, _, e, rfl, e'⟩ => ⟨⟨h, b, hb, e⟩, e'.symm⟩, fun ⟨⟨h, b, hb, e⟩, e'⟩ => ⟨h, b, hb, _, e, rfl,
    e'.symm⟩⟩

/-- A.4.2: the alternative method in SEC 1, 3.10.3, with `len(n)` bits repeats this one until it succeeds. -/
theorem randomNumber_eq [NeZero (n - 1)] (hn : 2 ^ len n < 2 * (n - 1)) (draw i h) :
    Sec1.randomNumber n (len n) draw i h = match draw i with
      | none => some none
      | some B => (discard B n).elim (Sec1.randomNumber n (len n) draw (i + 1) h) (some ∘ some) := by
  have lt := lt_two_pow_len n
  have q : 2 ^ len n / (n - 1) = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
  rw [Sec1.randomNumber]
  cases draw i with
  | none => rfl
  | some B =>
    have := coe_mod (natOfBitsMsb B) (n - 1)
    simp only [q, one_mul]
    split
    next c =>
      rw [(discard_eq_some (x := ⟨natOfBitsMsb B + 1, by omega⟩)).2 ⟨by simpa, rfl⟩]
      have := Nat.mod_eq_of_lt c
      simp; omega
    next c =>
      rw [(Option.eq_none_iff_forall_ne_some (o := discard B n)).2 fun x e => ?_]; rfl
      have := (discard_eq_some.1 e).2; have := x.2; unfold bitStringToInteger at *; omega

/-- Whether A.4.1 takes strings of `l` bits with `ε = 2^-64`. -/
abbrev Takes64 (n l : ℕ) : Prop := n ≤ 2 ^ l ∧ 2 * ρ l n * (1 - ρ l n) * (n - 1) ≤ 1 / 2 ^ 64 * 2 ^ l

/-- A.2.1: no key comes from a size that A.4.1 refuses at the weakest threshold. -/
theorem keyPairExtraBits_eq_none {l t h} {X : Returned l} (short : ¬Takes64 D.n l) : keyPairExtraBits D t X h = none := by
  refine Option.eq_none_iff_forall_ne_some.2 fun ⟨d, Q⟩ e => short ?_
  obtain ⟨-, ⟨b, -, _, e⟩, -⟩ := keyPairExtraBits_eq_some.1 e
  simp only [modularReduction_eq_some, Vector.length_toList] at e
  exact ⟨e.1, e.2.1.trans (mul_le_mul_of_nonneg_right e.2.2.1 (by positivity))⟩

open Sp800186 in
/-- Table A.2: A.4.1 refuses every size below the required one. It takes both sizes of each row but the fifth, where
`2^252 < n` and the least size is 253. -/
theorem TableA2_sizes :
    let rows := TableA2.zip [P224.n, P256.n, P384.n, P521.n, W25519.n, W448.n]
    (∀ row ∈ rows, ∀ l < row.1.2.1, ¬Takes64 row.2 l) ∧
    rows.map (fun ((_, l, l'), n) => decide (Takes64 n l ∧ Takes64 n l')) = [true, true, true, true, false, true] ∧
    2 ^ 252 < W25519.n ∧ Takes64 W25519.n 253 := by
  decide +kernel

/-- Table 1: the strength is at most half the length, and the table has an entry exactly where A.2 and A.3 go on. -/
theorem Table1_spec (N : ℕ) : (Table1 N = none ↔ N < 224) ∧ ∀ s ∈ Table1 N, 2 * s ≤ N := by
  unfold Table1; split_ifs <;> simp <;> omega

end Standards.Fips186
