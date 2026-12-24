import Theorems.Sec1.Conversions
import Theorems.Sec1.Schemes
import Theorems.Sp800186.BinaryCurves
import Theorems.Sp800186.Generation
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Section 3.1: domain parameters. -/
namespace Standards.Sec1
open Sp800186

/-- An exact test of primality. -/
abbrev prime (n : ℕ) : Bool := decide n.Prime

theorem cofactor_eq (q n : ℕ) : cofactor q n = ⌊(√q + 1) ^ 2 / n⌋₊ := by
  have e : (√q + 1) ^ 2 = √((4 * q : ℕ) : ℝ) + (q + 1 : ℕ) := by
    rw [Nat.cast_mul, Real.sqrt_mul (by positivity), show √((4 : ℕ) : ℝ) = 2 by
      rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two], add_sq, Real.sq_sqrt (by positivity)]
    push_cast; ring
  rw [Nat.floor_div_natCast, e, Nat.floor_add_natCast (Real.sqrt_nonneg _), Real.nat_floor_real_sqrt_eq_nat_sqrt, cofactor,
    add_comm]

theorem largeFactor_iff {n : ℕ} (hn : 1 < n) (x r : ℕ) :
    largeFactor prime n x r ↔ r.Prime ∧ r ∣ x ∧ 19 / 20 < Real.logb n r := by
  simp only [largeFactor, decide_eq_true_eq]
  refine and_congr_right fun hr => and_congr_right fun _ => ?_
  have h1 : (1 : ℝ) < n := by exact_mod_cast hn
  have h2 : (0 : ℝ) < r := by exact_mod_cast hr.pos
  have : 0 < n := by omega
  rw [Real.logb, div_lt_div_iff₀ (by norm_num) (Real.log_pos h1), gt_iff_lt, ← Nat.cast_lt (α := ℝ),
    Nat.cast_pow, Nat.cast_pow, ← Real.log_lt_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow, mul_comm _ 20]
  rfl

/-- Parameters that pass are those of a smooth curve with a point of the prime order `n`. -/
theorem validatePrime_sound {t p a b x y n h} [NeZero p] [NeZero n] (e : validatePrime prime t p a b x y n h) :
    ∃ (_ : GF.OddPrime p) (E : Curve (.prime p)) (_ : E.Smooth) (G : E.Point),
      (E.a.val, E.b.val) = (a, b) ∧ Point.val G.1 = some (x, y) ∧ n.Prime ∧ addOrderOf G = n := by
  simp only [validatePrime] at e
  split_ifs at e with c
  swap
  · cases e
  split at e
  swap
  · cases e
  rename_i a b x y eq
  simp only [Prod.mk.injEq, GF.ofNat?_eq_some] at eq
  obtain ⟨rfl, rfl, rfl, rfl⟩ := eq
  simp only [Id.run_pure, decide_eq_true_eq] at e c
  obtain ⟨h₃, h₄, h₅, -, h₇, -⟩ := e
  have hp : GF.OddPrime p := ⟨c.1, by have := c.1.two_le; omega⟩
  have hs : Curve.Smooth (K := .prime p) ⟨a, b⟩ := ⟨h₃⟩
  have := Fact.mk h₅
  refine ⟨hp, ⟨a, b⟩, hs, ⟨some (x, y), h₄⟩, rfl, rfl, h₅, addOrderOf_eq_prime ?_ (mt Curve.Point.val_eq_none.2 nofun)⟩
  rw [← Curve.Point.val_eq_none, Curve.Point.val_nsmul]; exact h₇

private theorem accepts {p} [NeZero p] [hp : GF.OddPrime p] (T : Domain (.prime p)) [v : T.Valid] (t : Level)
    (c : (p % 2 = 1 ∧ clog2 p = primeSize t) ∧ (T.h ≤ 2 ^ (t.val / 8) ∧ T.h = cofactor p T.n) ∧
      (∀ B ∈ between 1 99, GF.ofNat T.n p ^ B.val ≠ 1) ∧ T.n ≠ p) :
    validatePrime prime t p T.a.val T.b.val T.G.1.val T.G.2.val T.n T.h := by
  have e (a : GF p) : GF.ofNat? p a.val = some a := GF.ofNat?_eq_some.2 rfl
  simp only [validatePrime, e]
  rw [if_no (by simp [hp.prime, c.1])]
  exact decide_eq_true ⟨v.smooth.out, v.onCurve, decide_eq_true v.prime, c.2.1, mul_base T, c.2.2⟩

/-- Whether the parameters pass at the level `t`. -/
def PassesPrime {p} [NeZero p] (T : Domain (.prime p)) (t : ℕ) (h : t ∈ [80, 112, 128, 192, 256] := by decide) : Prop :=
  validatePrime prime ⟨t, h⟩ p T.a.val T.b.val T.G.1.val T.G.2.val T.n T.h

theorem validatePrime_recommended : PassesPrime P192 80 ∧ PassesPrime P224 112 ∧ PassesPrime P256 128 ∧
    PassesPrime secp256k1 128 ∧ PassesPrime P384 192 ∧ PassesPrime P521 256 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact accepts _ _ (by decide +kernel)

private theorem small {n x a : ℕ} (h : a ∣ x ∧ 0 < a ∧ 0 < x / a ∧ a ^ 20 ≤ n ^ 19 ∧ (x / a) ^ 20 ≤ n ^ 19) (r) :
    ¬largeFactor prime n x r := by
  simp only [largeFactor, decide_eq_true_eq]
  rintro ⟨hr, d, lt⟩
  rw [← Nat.mul_div_cancel' h.1, hr.dvd_mul] at d
  rcases d with d | d <;> have := Nat.pow_le_pow_left (Nat.le_of_dvd (by omega) d) 20 <;> omega

/-- These curves pass validation, but `n - 1` or `n + 1` has no prime factor that is large in the sense of 3.1.1.1.
The condition guards against the algorithms of Brown and Gallant (ePrint 2004/306) and Cheon (Eurocrypt 2006), which need a static
Diffie-Hellman oracle or powers of the key. -/
theorem not_largeFactor (r) : ¬largeFactor prime P192.n (P192.n - 1) r ∧ ¬largeFactor prime P224.n (P224.n - 1) r ∧
    ¬largeFactor prime P256.n (P256.n + 1) r ∧ ¬largeFactor prime secp256k1.n (secp256k1.n - 1) r ∧
    ¬largeFactor prime P384.n (P384.n + 1) r ∧ ¬largeFactor prime P521.n (P521.n - 1) r :=
  ⟨small (a := 191120) (by decide +kernel) r, small (a := 533642580) (by decide +kernel) r,
    small (a := 18790) (by decide +kernel) r, small (a := 18051648) (by decide +kernel) r,
    small (a := 25298732) (by decide +kernel) r, small (a := 1152381574361864) (by decide +kernel) r⟩

/-- A selection that meets 3.1.1.1, with the true number of points, gives valid parameters. -/
theorem generatedPrime_sound {t p} [NeZero p] {T : Domain (.prime p)} {r₁ r₂} (e : generatedPrime prime t T T.card r₁ r₂) :
    ∃ _ : GF.OddPrime p, T.Valid := by
  simp only [generatedPrime, largeFactor, decide_eq_true_eq] at e
  obtain ⟨⟨hp, size⟩, ⟨on, hn, ord, card⟩, disc, -, -, -, ⟨hr, d, -⟩, -⟩ := e
  have : GF.OddPrime p := ⟨hp, by_contra fun h => by
    obtain rfl : p = 2 := by have := hp.two_le; omega
    revert size t; decide⟩
  have : T.toCurve.Smooth := ⟨disc⟩
  have := Fact.mk hn
  refine ⟨‹_›, on, hn, by_contra fun h => ?_, addOrderOf_eq_prime ?_ (mt Curve.Point.val_eq_none.2 nofun),
    T.card_eq.trans card⟩
  · have : T.n = 2 := by have := hn.two_le; omega
    rw [this] at d; exact hr.not_dvd_one d
  · rw [← Curve.Point.val_eq_none, Curve.Point.val_nsmul]; exact ord

variable {K : Fq}

theorem coefficient_prime {p} [NeZero p] [GF.OddPrime p] (a r : GF p) :
    (∀ b, coefficient (K := .prime p) a r = some b → b ^ 2 * r = a ^ 3 ∧ Curve.Smooth (K := .prime p) ⟨a, b⟩) ∧
    (coefficient (K := .prime p) a r = none ↔ a = 0 ∨ r = 0 ∨ 4 * r + 27 = 0 ∨ ¬IsSquare (a ^ 3 / r)) := by
  simp only [coefficient]
  split_ifs with h₁ h₂
  · simp [h₁]
  · simp; tauto
  push Not at h₂
  refine ⟨fun b e => ?_, by simp [h₁, h₂, sqrt_eq_none_iff]⟩
  have e : b ^ 2 * r = a ^ 3 := by rw [sqrt_sound e, div_mul_cancel₀ _ h₂.1]
  refine ⟨e, ⟨fun z => ?_⟩⟩
  have : b ^ 2 * (4 * r + 27) = 0 := by linear_combination z + 4 * e
  rcases mul_eq_zero.1 this with z | z
  exacts [h₁ (pow_eq_zero_iff three_ne_zero |>.1 (by rw [← e, z, zero_mul])), h₂.2 z]

theorem coefficient_binary {m r odd} (a c b : GF2 m r) :
    coefficient (K := .binary m r odd) a c = some b ↔ b = c ∧ Curve.Smooth (K := .binary m r odd) ⟨a, b⟩ := by
  simp only [coefficient]; split_ifs with h
  · exact ⟨nofun, fun ⟨e, s⟩ => absurd (e.trans h) s.out⟩
  · exact ⟨fun e => Option.some.inj e ▸ ⟨rfl, ⟨h⟩⟩, fun e => e.1 ▸ rfl⟩

/-- 3.1.3.2: the result is a point of the curve, and the number of points divided by `h` kills it. -/
theorem selectPoint_sound [K.Valid] {E : Curve K} [E.Smooth] {S H h n c G} (card : Nat.card E.Point = h * n)
    (e : selectPoint S H E h c = some (some G)) : ∃ P : E.Point, G = P.1 ∧ n • P = 0 := by
  refine selectPoint.partial_correctness S H E h (fun _ o => o = some G → ∃ P : E.Point, G = P.1 ∧ n • P = 0) ?_ c _ e rfl
  rintro f ih c _ e rfl
  dsimp only at e
  split at e
  · cases e
  split at e
  · exact ih _ _ e rfl
  rename_i y hy
  cases e
  have on := ((recoverY_eq_some_iff E).1 hy).1
  exact ⟨h • ⟨_, on⟩, (Curve.Point.val_nsmul h ⟨_, on⟩).symm,
    by rw [← mul_nsmul, ← card, card_nsmul_eq_zero']⟩

/-! ## Binary fields -/

/-- On these curves `n - 1` has no prime factor that is large in the sense of 3.1.2.1. -/
theorem not_largeFactor_binary (r) : ∀ n ∈ [K163.n, K233.n, K283.n, K409.n, K571.n, B163.n, B233.n, B283.n, B409.n, B571.n],
    ¬largeFactor prime n (n - 1) r := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨small (a := 609294) (by decide +kernel) r, small (a := 46134) (by decide +kernel) r,
    small (a := 7658122801923094322976) (by decide +kernel) r, small (a := 647124246742507797690) (by decide +kernel) r,
    small (a := 58715622518784) (by decide +kernel) r, small (a := 859825042) (by decide +kernel) r,
    small (a := 75728939260025674) (by decide +kernel) r, small (a := 757297410) (by decide +kernel) r,
    small (a := 2930088920270) (by decide +kernel) r, small (a := 21805261347861553882) (by decide +kernel) r⟩

theorem generatedBinary_sound {t m r odd} {T : Domain (.binary m r odd)} {r₁ r₂}
    (e : generatedBinary prime t T T.card r₁ r₂) : ∃ _ : (Fq.binary m r odd).Valid, T.Valid := by
  simp only [generatedBinary, largeFactor, decide_eq_true_eq] at e
  obtain ⟨-, listed, ⟨on, hn, ord, card⟩, hb, -, -, -, ⟨hr, d, -⟩, -⟩ := e
  have er : BitVec.ofNat m (2 ^ m + r.toNat) = r := BitVec.eq_of_toNat_eq (by simp [Nat.mod_eq_of_lt r.isLt])
  have : Fact (Irreducible (modulus r)) := ⟨er ▸ (table1_irreducible _ listed).2⟩
  have : T.toCurve.Smooth := ⟨hb⟩
  have := Fact.mk hn
  refine ⟨inferInstance, on, hn, by_contra fun h => ?_, addOrderOf_eq_prime ?_ (mt Curve.Point.val_eq_none.2 nofun),
    T.card_eq.trans card⟩
  · have : T.n = 2 := by have := hn.two_le; omega
    rw [this] at d; exact hr.not_dvd_one d
  · rw [← Curve.Point.val_eq_none, Curve.Point.val_nsmul]; exact ord

theorem validateBinary_sound {t m f a b x y n h} [NeZero n] (e : validateBinary prime t m f a b x y n h) :
    ∃ (odd : m % 2 = 1) (_ : (Fq.binary m (.ofNat m f) odd).Valid) (E : Curve (.binary m (.ofNat m f) odd))
      (_ : E.Smooth) (G : E.Point),
      (E.a.val, E.b.val) = (a, b) ∧ Point.val G.1 = some (x, y) ∧ n.Prime ∧ addOrderOf G = n := by
  simp only [validateBinary] at e
  split_ifs at e with c
  swap
  · cases e
  split at e
  swap
  · cases e
  rename_i a b x y eq
  simp only [Prod.mk.injEq] at eq
  obtain ⟨rfl, rfl, rfl, rfl⟩ := eq.imp Fq.ofNat?_eq_some.1 (And.imp Fq.ofNat?_eq_some.1 (And.imp Fq.ofNat?_eq_some.1 Fq.ofNat?_eq_some.1))
  simp only [Id.run_pure, decide_eq_true_eq] at e
  obtain ⟨h₄, h₅, h₆, -, h₈, -⟩ := e
  have := Fact.mk (table1_irreducible _ c.2).2
  have hs : Curve.Smooth ⟨a, b⟩ := ⟨h₄⟩
  have := Fact.mk h₆
  refine ⟨_, inferInstance, ⟨a, b⟩, hs, ⟨some (x, y), h₅⟩, rfl, rfl, h₆,
    addOrderOf_eq_prime ?_ (mt Curve.Point.val_eq_none.2 nofun)⟩
  rw [← Curve.Point.val_eq_none, Curve.Point.val_nsmul]; exact h₈

/-- `2^k x` modulo `n`, or 0 if one of `2 x, 4 x, …, 2^k x` is 1. -/
def doubled (n x : ℕ) : ℕ → ℕ
  | 0 => x
  | k + 1 => match 2 * x % n with
    | 0 | 1 => 0
    | y + 2 => doubled n (y + 2) k

/-- None of `2 x, 4 x, …, 2^(k m) x` is 1 modulo `n`. The powers are taken `m` at a time, to keep each evaluation short. -/
def avoids (n m x : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => match doubled n x m with
    | 0 => false
    | y + 1 => avoids n m (y + 1) k

section
variable {n : ℕ} [NeZero n] [GF.OddPrime n]

private theorem doubled_spec {k x : ℕ} (h : doubled n x k ≠ 0) :
    (doubled n x k : GF n) = 2 ^ k * x ∧ ∀ B, 1 ≤ B → B ≤ k → (2 : GF n) ^ B * x ≠ 1 := by
  induction k generalizing x with
  | zero => exact ⟨by simp [doubled], by omega⟩
  | succ k ih =>
    have e (B) : (2 : GF n) ^ (B + 1) * x = 2 ^ B * (2 * x % n : ℕ) := by
      rw [CharP.cast_eq_mod (GF n) n (2 * x) |>.symm]; push_cast; ring
    have := Nat.mod_lt (2 * x) n.pos_of_neZero
    rw [doubled] at h ⊢
    split at h
    · contradiction
    · contradiction
    rename_i y hy
    refine ⟨by rw [e, hy, (ih h).1], fun B _ _ => ?_⟩
    obtain ⟨B, rfl⟩ : ∃ C, B = C + 1 := ⟨B - 1, by omega⟩
    rw [e, hy]
    rcases eq_or_ne B 0 with rfl | _
    · rw [pow_zero, one_mul, ← Nat.cast_one, Ne, CharP.natCast_eq_natCast (GF n) n, Nat.ModEq,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    · exact (ih h).2 B (by omega) (by omega)

private theorem avoids_spec {m k x : ℕ} (h : avoids n m x k) (B) (h₁ : 1 ≤ B) (h₂ : B ≤ k * m) : (2 : GF n) ^ B * x ≠ 1 := by
  induction k generalizing x B with
  | zero => omega
  | succ k ih =>
    rw [avoids] at h
    split at h
    · contradiction
    rename_i y hy
    obtain ⟨e, small⟩ := doubled_spec (n := n) (hy ▸ y.succ_ne_zero)
    rcases le_or_gt B m with c | c
    · exact small B h₁ c
    · have := ih h (B - m) (by omega) (by rw [Nat.succ_mul] at h₂; omega)
      rwa [← Nat.succ_eq_add_one, ← hy, e, ← mul_assoc, ← pow_add, Nat.sub_add_cancel c.le] at this

theorem two_pow_ne_one {m : ℕ} (h : avoids n m 1 100) : ∀ B ∈ between 1 (100 * m - 1), (2 : GF n) ^ B.val ≠ 1 :=
  fun B _ => by simpa using avoids_spec h B B.2.1 (by have := B.2.2; omega)
end

/-- Whether the parameters pass at the level `t`. -/
def PassesBinary {m r odd} (T : Domain (.binary m r odd)) (t : ℕ) (h : t ∈ [80, 112, 128, 192, 256] := by decide) : Prop :=
  validateBinary prime ⟨t, h⟩ m (2 ^ m + r.toNat) T.a.val T.b.val T.G.1.val T.G.2.val T.n T.h

private theorem acceptsBinary {m r odd} [(Fq.binary m r odd).Valid] (T : Domain (.binary m r odd)) [v : T.Valid] {t ht}
    (c : (binarySize ⟨t, ht⟩ m ∧ (m, 2 ^ m + r.toNat) ∈ table1) ∧ (T.h ≤ 2 ^ (t / 8) ∧ T.h = cofactor (2 ^ m) T.n) ∧
      avoids T.n m 1 100 ∧ T.n * T.h ≠ 2 ^ m) : PassesBinary T t ht := by
  have er : BitVec.ofNat m (2 ^ m + r.toNat) = r := BitVec.eq_of_toNat_eq (by simp [Nat.mod_eq_of_lt r.isLt])
  simp only [PassesBinary, validateBinary]
  rw [dif_yes c.1]
  generalize_proofs odd'
  revert odd'; rw [er]; intro _
  have e (a : GF2 m r) : (Fq.binary m r odd).ofNat? a.val = some a := Fq.ofNat?_val (K := .binary m r odd) a
  simp only [e]
  exact decide_eq_true ⟨v.smooth.out, v.onCurve, decide_eq_true v.prime, c.2.1, mul_base T,
    two_pow_ne_one c.2.2.1, c.2.2.2⟩

theorem validateBinary_K163 : PassesBinary K163 80 := acceptsBinary _ (by decide +kernel)
theorem validateBinary_B163 : PassesBinary B163 80 := acceptsBinary _ (by decide +kernel)
theorem validateBinary_K233 : PassesBinary K233 112 := acceptsBinary _ (by decide +kernel)
theorem validateBinary_B233 : PassesBinary B233 112 := acceptsBinary _ (by decide +kernel)
theorem validateBinary_K283 : PassesBinary K283 128 := acceptsBinary _ (by decide +kernel)
theorem validateBinary_B283 : PassesBinary B283 128 := acceptsBinary _ (by decide +kernel)
theorem validateBinary_K409 : PassesBinary K409 192 := acceptsBinary _ (by decide +kernel)
theorem validateBinary_B409 : PassesBinary B409 192 := acceptsBinary _ (by decide +kernel)
theorem validateBinary_K571 : PassesBinary K571 256 := acceptsBinary _ (by decide +kernel)
theorem validateBinary_B571 : PassesBinary B571 256 := acceptsBinary _ (by decide +kernel)

/-- The hypothesis of `recover_complete`. -/
theorem q_le_recommended : ∀ T ∈ ([⟨_, P192⟩, ⟨_, P224⟩, ⟨_, P256⟩, ⟨_, P384⟩, ⟨_, P521⟩, ⟨_, W25519⟩, ⟨_, W448⟩,
    ⟨_, secp256k1⟩, ⟨_, K163⟩, ⟨_, K233⟩, ⟨_, K283⟩, ⟨_, K409⟩, ⟨_, K571⟩, ⟨_, B163⟩, ⟨_, B233⟩, ⟨_, B283⟩, ⟨_, B409⟩,
    ⟨_, B571⟩] : List (Σ K, Domain K)), T.1.q ≤ (T.2.h + 1) * T.2.n := by decide +kernel

end Standards.Sec1
