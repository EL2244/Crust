import Standards.Fips204.Lemmas.Norm
import Standards.Fips204.Requirements
import Mathlib.Data.Nat.Size
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.NormNum.Prime

/-! The constants, tables and integer arithmetic of FIPS 204. -/
namespace Standards.Fips204

/-! ## Symbols -/

theorem q_prime : q.Prime ∧ q = 2 ^ 23 - 2 ^ 13 + 1 := ⟨by norm_num, rfl⟩

theorem ζ_primitive : IsPrimitiveRoot (ζ : ZMod q) 512 :=
  (IsPrimitiveRoot.iff_orderOf ..).2 (orderOf_eq_prime_pow (p := 2) (n := 8) (by decide +kernel) (by decide +kernel))

/-- The constant `f` of Algorithm 42 is the inverse of 256. -/
theorem inv_256 : (8347681 : Z q) * 256 = 1 := by decide +kernel

/-- `bitlen a` is the number of binary digits of `a`. -/
theorem bitlen_eq {a : ℕ} (pos : 0 < a) : bitlen a = a.size :=
  le_antisymm (Nat.lt_size.2 (Nat.log2_self_le pos.ne')) (Nat.size_le.2 Nat.lt_log2_self)

/-- `m mod± α` is the only number in the range of 2.3 that is congruent to `m`. -/
theorem modPM_eq_iff (m r : ℤ) (α : ℕ) [NeZero α] :
    m mod± α = r ↔ (-ceilDiv α 2 < r ∧ r ≤ (α / 2 : ℕ)) ∧ m ≡ r [ZMOD α] := by
  have := modPM_spec m α
  rw [Int.modEq_comm, Int.modEq_iff_dvd, ceilDiv]
  exact ⟨fun h => h ▸ ⟨by omega, this.2.2⟩, fun h => modPM_unique (by omega) h.2⟩

theorem modPM_eq_valMinAbs (m : ℤ) (α : ℕ) [NeZero α] : m mod± α = (m : ZMod α).valMinAbs := by
  have := modPM_spec m α
  refine ((ZMod.valMinAbs_spec ..).2 ⟨?_, by constructor <;> omega⟩).symm
  exact ((ZMod.intCast_eq_intCast_iff_dvd_sub ..).2 this.2.2).symm

/-- The norm of a polynomial or vector is the maximum of the norms of its entries. -/
theorem norm_eq_sup {S : Type} {m : ℕ} [InfinityNorm S] (w : Vector S m) :
    ‖w‖∞ = Finset.univ.sup fun i : Fin m => ‖w[i]‖∞ :=
  eq_of_forall_ge_iff fun b => by simp [norm_le_iff]

/-! ## Packing -/

/-- 7.1: BitPack subtracts `w` from the polynomial whose coefficients are all `b`. -/
theorem BitPack_sub (w : R) (a b : ℕ) (h h') : BitPack w a b h = SimpleBitPack (.replicate 256 b - w) (a + b) h' := by
  have (f : ℤ → Vector Bool (bitlen (a + b))) : (.replicate 256 b - w : R).flatMap f = w.flatMap fun x => f (b - x) := by
    rw [show (.replicate 256 b - w : R) = w.map fun x : ℤ => b - x by ext i hi; simp, Vector.flatMap_map]
  simp only [BitPack, SimpleBitPack, this]

/-- 7.1: for `b = 2`, the string of ones decodes to coefficients above `b`. -/
theorem SimpleBitUnpack_malformed : ¬Within 0 2 (SimpleBitUnpack 2 (.replicate _ 255)) := by decide +kernel

/-! ## Montgomery multiplication -/

/-- `QINV` is the inverse of `q` modulo `2^32`. -/
theorem QINV_mul : 58728449 * q % 2 ^ 32 = 1 := by decide +kernel

private theorem exact_division {a t : ℤ} (h : 2 ^ 32 ∣ a % 2 ^ 32 * 58728449 - t) :
    (a - t * q) / 2 ^ 32 * 2 ^ 32 = a - t * q := by
  obtain ⟨u, hu⟩ := h
  refine Int.ediv_mul_cancel ⟨a / 2 ^ 32 + u * q - a % 2 ^ 32 * 114592, ?_⟩
  have := Int.mul_ediv_add_emod a (2 ^ 32)
  simp only [q]; push_cast at *; omega

/-- The division at step 3 is exact, so `r ⋅ 2^32 ≡ a`, and `r` is less than `2q` in size. -/
theorem MontgomeryReduce_spec (a : ℤ) (h) : (∃ t, MontgomeryReduce a h * 2 ^ 32 = a - t * q) ∧
    MontgomeryReduce a h * 2 ^ 32 ≡ a [ZMOD q] ∧ |MontgomeryReduce a h| < 2 * q := by
  obtain ⟨t, ht, e⟩ : ∃ t, (0 ≤ t ∧ t < 2 ^ 32) ∧ MontgomeryReduce a h * 2 ^ 32 = a - t * q :=
    ⟨_, by simp only [val_mod]; omega, exact_division (by simp only [val_mod]; omega)⟩
  refine ⟨⟨t, e⟩, Int.modEq_iff_dvd.2 ⟨t, by rw [e]; ring⟩, ?_⟩
  have : (q : ℤ) = 8380417 := rfl
  simp only [q, abs_lt] at e ⊢; omega

/-- The result can exceed `q` in size. -/
theorem MontgomeryReduce_large : MontgomeryReduce (-q - 2 ^ 32) (by decide) = -q - 1 := by decide +kernel

/-- With the signed representative, the result is less than `q` in size. -/
theorem MontgomeryReduce.signed_spec (a : ℤ) (h) : (∃ t, signed a h * 2 ^ 32 = a - t * q) ∧
    signed a h * 2 ^ 32 ≡ a [ZMOD q] ∧ |signed a h| < q := by
  obtain ⟨t, ht, e⟩ : ∃ t, (-2 ^ 31 ≤ t ∧ t < 2 ^ 31) ∧ signed a h * 2 ^ 32 = a - t * q :=
    ⟨_, ⟨BitVec.le_toInt _, BitVec.toInt_lt⟩, exact_division (by
      simp only [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofFin, val_mod]; omega)⟩
  refine ⟨⟨t, e⟩, Int.modEq_iff_dvd.2 ⟨t, by rw [e]; ring⟩, ?_⟩
  have : (q : ℤ) = 8380417 := rfl
  simp only [q, abs_lt] at e ⊢; omega

/-- The reduced product of two Montgomery forms is the Montgomery form of the product. -/
theorem MontgomeryReduce_mul {a b u v : ℤ} (hu : u ≡ a * 2 ^ 32 [ZMOD q]) (hv : v ≡ b * 2 ^ 32 [ZMOD q]) (h) :
    MontgomeryReduce (u * v) h ≡ a * b * 2 ^ 32 [ZMOD q] := by
  have := (MontgomeryReduce_spec _ h).2.1.trans (hu.mul hv)
  rw [show a * 2 ^ 32 * (b * 2 ^ 32) = a * b * 2 ^ 32 * 2 ^ 32 by ring] at this
  have := this.cancel_right_div_gcd (by decide)
  rwa [show (q : ℤ) / Int.gcd q (2 ^ 32) = q by decide +kernel] at this

theorem MontgomeryForm_iff (a r : ℤ) : MontgomeryForm a r ↔ r ≡ a * 2 ^ 32 [ZMOD q] := by
  simp only [MontgomeryForm, Fin.ext_iff, Standards.mod, Int.ModEq, q]; omega

theorem MontgomeryForm_mul {a b u v : ℤ} (hu : MontgomeryForm a u) (hv : MontgomeryForm b v) (h) :
    MontgomeryForm (a * b) (MontgomeryMultiply u v h) := by
  rw [MontgomeryForm_iff] at *; exact MontgomeryReduce_mul hu hv h

/-- One comparison and one addition bring the result into `(-q, q)`. -/
theorem normalize_spec (a : ℤ) (h) : normalize (MontgomeryReduce a h) ≡ MontgomeryReduce a h [ZMOD q] ∧
    |normalize (MontgomeryReduce a h)| < q := by
  obtain ⟨t, ht, e⟩ : ∃ t, (0 ≤ t ∧ t < 2 ^ 32) ∧ MontgomeryReduce a h * 2 ^ 32 = a - t * q :=
    ⟨_, by simp only [val_mod]; omega, exact_division (by simp only [val_mod]; omega)⟩
  have : (q : ℤ) = 8380417 := rfl
  generalize MontgomeryReduce a h = r at *
  simp only [normalize, Int.ModEq, abs_lt, this] at *; split <;> omega

/-! ## Tables -/

/-- 3.3 and 4: the suffix of a name gives `k` and `ℓ`. -/
theorem names : [ML_DSA_44, ML_DSA_65, ML_DSA_87].map (fun P => 10 * P.k + P.ℓ) = [44, 65, 87] := rfl

/-- Table 1: `β`, and the challenge entropy rounded down. -/
theorem table1 : [ML_DSA_44, ML_DSA_65, ML_DSA_87].map (fun P => [@β P, (Nat.choose 256 P.τ).log2 + P.τ]) =
    [[78, 192], [196, 225], [120, 257]] := by
  simp only [Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

/-- What the definitions use of the ranges: the divisions are exact, `β` is below `γ₁` and `γ₂`, and `ω` is a byte. -/
theorem parameters [P : ParameterSet] : 4 ∣ lam ∧ 2 * γ₂ ∣ q - 1 ∧ β ≤ 256 ∧ β < γ₁ ∧ β < γ₂ ∧ ω < 256 ∧
    bitlen (q - 1) - d = 10 := by
  obtain ⟨hτ, h₀, h₁, h₂, hη, -, hω⟩ := P.range
  have : β ≤ 256 := Nat.mul_le_mul hτ (show η ≤ 4 by omega)
  simp only [q] at *
  exact ⟨h₀, by rcases h₂ with h | h <;> simp [h], this, by omega, by omega, hω, by decide +kernel⟩

/-- Table 2: the sizes of private keys, public keys and signatures. -/
theorem table2 : @PrivateKey ML_DSA_44 = 𝔹 2560 ∧ @PublicKey ML_DSA_44 = 𝔹 1312 ∧ @Signature ML_DSA_44 = 𝔹 2420 ∧
    @PrivateKey ML_DSA_65 = 𝔹 4032 ∧ @PublicKey ML_DSA_65 = 𝔹 1952 ∧ @Signature ML_DSA_65 = 𝔹 3309 ∧
    @PrivateKey ML_DSA_87 = 𝔹 4896 ∧ @PublicKey ML_DSA_87 = 𝔹 2592 ∧ @Signature ML_DSA_87 = 𝔹 4627 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact congrArg 𝔹 (by decide +kernel)

/-- `n` is where the falling probability `p` passes `2^-256`. -/
def Limit (p : ℕ → ℚ) (n : ℕ) : Prop := p n < 1 / 2 ^ 256 ∧ 1 / 2 ^ 256 < p (n - 1)

/-- The probability of fewer than 256 successes in `n` independent trials that succeed with probability `θ`. -/
def fewer (θ : ℚ) (n : ℕ) : ℚ := ∑ i ∈ Finset.range 256, n.choose i * θ ^ i * (1 - θ) ^ (n - i)

/-- Appendix C: the probability `P(n, τ)` that SampleInBall needs more than `n` bytes, which is defined for `τ ≥ 1`. -/
def more : ℕ → ℕ → ℚ
  | 0, _ => 1
  | n + 1, τ => if n + 1 ≤ 8 then 1 else if τ ≤ 1 then 0 else
    (257 - τ) / 256 * more n (τ - 1) + (τ - 1) / 256 * more n τ

/-- `P(n, τ)` falls as `n` grows. -/
theorem more_succ_le (n τ : ℕ) (h : τ ≤ 257) : more (n + 1) τ ≤ more n τ := by
  have : (τ : ℚ) ≤ 257 := by exact_mod_cast h
  induction n generalizing τ with
  | zero => simp [more]
  | succ n ih =>
    have low (τ) (h : n + 1 ≤ 8) : more (n + 1) τ = 1 := by simp [more, h]
    rw [more.eq_2 τ (n + 1)]
    split_ifs with h₁ h₂
    · rw [low _ (by omega)]
    · rw [more]; split_ifs <;> norm_num
    by_cases h₃ : n + 1 ≤ 8
    · simp only [low _ h₃]; linarith
    · have : (1 : ℚ) ≤ τ := by exact_mod_cast (by omega : 1 ≤ τ)
      have := ih (τ - 1) (by omega) (by exact_mod_cast (by omega : τ - 1 ≤ 257))
      have := ih τ h ‹_›
      refine le_trans ?_ (by rw [more, if_no h₃, if_no h₂])
      gcongr <;> linarith

/-- Table 3: the limit for signing, with 5.1 expected repetitions as printed and with 5.14 as updated. -/
theorem table3_sign : Limit (((5.1 - 1) / 5.1) ^ ·) 814 ∧ Limit (((5.14 - 1) / 5.14) ^ ·) 821 := by
  unfold Limit; decide +kernel

/-- Table 3: the limits for RejBoundedPoly and RejNTTPoly. -/
theorem table3_reject : Limit (fun n => fewer (9 / 16) (2 * n)) 481 ∧ fewer (15 / 16) (2 * 481) < 1 / 2 ^ 256 ∧
    Limit (fewer (q / 2 ^ 23)) 298 := by
  simp only [Limit, fewer, Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

/-- Table 3: the limit for the inner loop of SampleInBall comes from `(τ - 1) / 256`, and not from `τ / 256`. -/
theorem table3_while : Limit ((59 / 256) ^ ·) 121 ∧ Limit ((60 / 256) ^ ·) 123 := by
  unfold Limit; decide +kernel

/-- The numerators of `more n τ` over `256^n`, for `τ ≤ 60`. -/
private def rows : ℕ → List ℤ
  | 0 => .replicate 61 1
  | n + 1 => let row := rows n; (List.range 61).map fun τ : ℕ =>
    if n + 1 ≤ 8 then 256 ^ (n + 1) else if τ ≤ 1 then 0 else (257 - τ) * row[τ - 1]?.getD 0 + (τ - 1) * row[τ]?.getD 0

/-- Table 3: the limit for the bytes that SampleInBall extracts. -/
theorem table3_bytes : Limit (more · 60) 221 ∧ more 221 39 < 1 / 2 ^ 256 ∧ more 221 49 < 1 / 2 ^ 256 := by
  have table (n : ℕ) : ∀ τ < 61, more n τ = (rows n)[τ]?.getD 0 / 256 ^ n := by
    induction n with
    | zero => intro τ h; simp only [more, rows, List.getElem?_replicate, h]; simp
    | succ n ih =>
      intro τ h
      simp only [more, rows, List.getElem?_map, List.getElem?_range h, Option.map_some, Option.getD_some]
      split_ifs
      · simp
      · simp
      · rw [ih _ h, ih _ (by omega)]; push_cast; ring
  simp only [Limit, table _ 60 (by decide), table _ 39 (by decide), table _ 49 (by decide)]
  decide +kernel

end Standards.Fips204
