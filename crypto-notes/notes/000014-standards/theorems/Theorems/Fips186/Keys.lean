import Theorems.Fips186.Probable
import Theorems.Fips186.Provable
import Theorems.Rfc8017.Primitives
import Mathlib.NumberTheory.LucasLehmer

/-! A.1: the criteria for RSA keys, and what each method of generation establishes. -/
namespace Standards.Fips186
open Rfc8017 (Positive)
variable {nlen n e d p q : ℕ}

/-! ## A.1.1 -/

/-- A.1.1: criteria 1 (b) and 2, for a valid length. -/
structure PrimeCriteria (nlen e p q : ℕ) : Prop where
  length : validLength nlen
  exponent : validExponent e
  coprime : (p - 1).gcd e = 1 ∧ (q - 1).gcd e = 1
  range : InRange (nlen / 2) p ∧ InRange (nlen / 2) q
  apart : ¬close nlen p q

/-- 5.1 and A.1.1. -/
theorem keyPair_iff : KeyPair nlen n e d p q ↔ p.Prime ∧ q.Prime ∧ n = p * q ∧ PrimeCriteria nlen e p q ∧
    2 ^ (nlen / 2) < d ∧ d < (p - 1).lcm (q - 1) ∧ e * d % (p - 1).lcm (q - 1) = 1 := by
  simp only [KeyPair, isPrime_iff, criteria, decide_eq_true_eq]
  exact ⟨fun ⟨a, b, c, d, e, f, g, h, i, j, k⟩ => ⟨b, c, d, ⟨a, e, f, ⟨g, h⟩, i⟩, j.1, j.2, k⟩,
    fun ⟨b, c, d, ⟨a, e, f, ⟨g, h⟩, i⟩, j, j', k⟩ => ⟨a, b, c, d, e, f, g, h, i, ⟨j, j'⟩, k⟩⟩

private theorem two_pow_lt {L x : ℕ} (h : InRange L x) : 2 ^ (L - 1) < x :=
  lt_of_pow_lt_pow_left₀ 2 x.zero_le (by have := floorRoot_lt_iff.1 h.1; omega)

namespace PrimeCriteria

private theorem sizes (h : PrimeCriteria nlen e p q) : 2 ^ 16 < e ∧ e < p - 1 ∧ e < q - 1 := by
  have := h.length; have := h.exponent
  simp only [validLength, validExponent, decide_eq_true_eq] at *
  have := two_pow_lt h.range.1; have := two_pow_lt h.range.2
  have := Nat.pow_le_pow_right (n := 2) (by omega) (show 256 ≤ nlen / 2 - 1 by omega)
  omega

/-- A.1.1: the modulus has `nlen` bits. -/
theorem len_mul (h : PrimeCriteria nlen e p q) : len (p * q) = nlen := by
  have := h.length
  simp only [validLength, decide_eq_true_eq] at this
  obtain ⟨k, rfl⟩ : ∃ k, nlen = 2 * (k + 1) := ⟨nlen / 2 - 1, by omega⟩
  obtain ⟨⟨p1, p2⟩, q1, q2⟩ := h.range
  rw [floorRoot_lt_iff] at p1 q1
  simp only [Nat.mul_div_cancel_left _ two_pos, Nat.add_sub_cancel] at *
  have := Nat.two_pow_pos (k + 1)
  refine (len_eq_succ (n := 2 * k + 1)).2 ⟨le_of_lt (lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) ?_), ?_⟩
  · have := Nat.mul_lt_mul'' p1 q1; ring_nf at this ⊢; exact this
  · have := Nat.mul_lt_mul'' (show p < 2 ^ (k + 1) by omega) (show q < 2 ^ (k + 1) by omega)
    ring_nf at this ⊢; exact this

/-- A.1.1, 3 (b): the inverse exists and is unique. -/
theorem inverse_eq (h : PrimeCriteria nlen e p q) : ∃ d, inverse e ((p - 1).lcm (q - 1)) = some d ∧
    ∀ d', d' = d ↔ d' < (p - 1).lcm (q - 1) ∧ e * d' % (p - 1).lcm (q - 1) = 1 := by
  have := h.sizes
  have := Nat.le_of_dvd (Nat.lcm_pos (by omega) (by omega)) (Nat.dvd_lcm_left (p - 1) (q - 1))
  have co : e.Coprime ((p - 1).lcm (q - 1)) := (Nat.Coprime.mul_right (Nat.Coprime.symm h.coprime.1)
    (Nat.Coprime.symm h.coprime.2)).coprime_dvd_right (Nat.lcm_dvd_mul ..)
  obtain ⟨d, hd⟩ := Nat.exists_mul_mod_eq_one_of_coprime co (by omega)
  have := fun d' => (inverse_eq_some (z := e) (a := (p - 1).lcm (q - 1)) (x := d')).trans
    ((and_iff_right (by omega)).trans (and_iff_right (by omega)))
  exact ⟨d, (this d).2 hd, fun d' => by rw [← this, (this d).2 hd, Option.some_inj, eq_comm]⟩

/-- A.1.1, 3: the value returned is the one that meets the criteria. -/
theorem privateExponent_eq_some (h : PrimeCriteria nlen e p q) :
    privateExponent nlen e p q = some d ↔ criteria nlen e p q d := by
  obtain ⟨d₀, e₀, spec⟩ := h.inverse_eq
  have := spec d
  simp [privateExponent, e₀, criteria, h.exponent, h.coprime, h.range.1, h.range.2, h.apart]; grind

/-- A.1.1, 3: new values are needed only if the inverse is at most `2^(nlen/2)`. -/
theorem privateExponent_eq_none (h : PrimeCriteria nlen e p q) :
    privateExponent nlen e p q = none ↔
      ∃ d ≤ 2 ^ (nlen / 2), d < (p - 1).lcm (q - 1) ∧ e * d % (p - 1).lcm (q - 1) = 1 := by
  obtain ⟨d₀, e₀, spec⟩ := h.inverse_eq
  simp [privateExponent, e₀, ← spec]

/-- A.1.1: two primes that meet the criteria, with the private exponent, form a key pair. -/
theorem keyPair (h : PrimeCriteria nlen e p q) (hp : p.Prime) (hq : q.Prime)
    (hd : privateExponent nlen e p q = some d) : KeyPair nlen (p * q) e d p q :=
  ⟨h.length, isPrime_iff.2 hp, isPrime_iff.2 hq, rfl, h.privateExponent_eq_some.1 hd⟩

end PrimeCriteria

/-- 5.1: the modulus has `nlen` bits. -/
theorem KeyPair.len_eq (h : KeyPair nlen n e d p q) : len n = nlen := by
  obtain ⟨-, -, rfl, h, -⟩ := keyPair_iff.1 h; exact h.len_mul

/-- 5.1: a key pair is one in the sense of RFC 8017. -/
theorem KeyPair.rfc8017 {n e d : Positive} (h : KeyPair nlen n e d p q) : Rfc8017.KeyPair ⟨n, e⟩ (.first n d) := by
  obtain ⟨hp, hq, hn, h, -, hd, hed⟩ := keyPair_iff.1 h
  have := h.sizes
  have l : Rfc8017.lambda [p, q] = (p - 1).lcm (q - 1) := by simp [Rfc8017.lambda]
  have one : e * d ≡ 1 [MOD (p - 1).lcm (q - 1)] := hed.trans (Nat.mod_eq_of_lt (by have := d.2; omega)).symm
  have := Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) (Nat.lcm_dvd_mul (p - 1) (q - 1))
  have := Nat.mul_le_mul (Nat.sub_le p 1) (Nat.sub_le q 1)
  have := Nat.le_mul_of_pos_right p hq.pos
  have : p ≠ q := by rintro rfl; exact h.apart (by simp [close])
  refine ⟨[p, q], ⟨⟨by simp, by simpa, ?_, by simpa⟩, by dsimp only; omega, by dsimp only; omega,
    l ▸ Nat.coprime_of_mul_modEq_one _ one⟩, rfl, by omega, l ▸ Rfc8017.congruent_one.2 one⟩
  simp [isPrime_iff, hp, hq, hp.eq_two_or_odd.resolve_left (by omega), hq.eq_two_or_odd.resolve_left (by omega)]

/-- A key pair of 2048 bits, whose primes have the Mersenne prime `2^521 - 1` for Pocklington's criterion. -/
theorem KeyPair.witness : ∃ n d p q, KeyPair 2048 n 65537 d p q := by
  have c₀ : (mersenne 521).Prime := lucas_lehmer_sufficiency _ (by simp) (by norm_num)
  let p : Positive := ⟨2 * (3 * 2 ^ 500 + 410) * mersenne 521 + 1, by omega⟩
  let q : Positive := ⟨2 * (7 * 2 ^ 499 + 735) * mersenne 521 + 1, by omega⟩
  have prime (c : Positive) (h : let z := powMod 2 (c / mersenne 521) c
      1 < c.val ∧ c.val < (mersenne 521 + 1) ^ 2 ∧ Int.gcd (z - 1) c = 1 ∧ powMod z (mersenne 521) c = 1) :
      c.val.Prime := pocklington c₀ h.1 h.2.1 h.2.2.1 ((powMod_eq ..).symm.trans h.2.2.2)
  have h : PrimeCriteria 2048 65537 p q := by constructor <;> decide +kernel
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 (show (privateExponent 2048 65537 p q).isSome by decide +kernel)
  exact ⟨_, d, p, q, h.keyPair (prime p (by decide +kernel)) (prime q (by decide +kernel)) hd⟩

/-! ## A.1.2 and A.1.4 -/

/-- A.1.2.1. -/
theorem getSeed_eq_some {security_strength seedlen : ℕ} {DRBG seed : BitVec seedlen} (h) :
    getSeed nlen security_strength DRBG h = some seed ↔ validLength nlen ∧ seed = DRBG := by
  simp [getSeed, eq_comm (a := seed)]

/-- A.1.1, B: `p` has auxiliary primes of these lengths. -/
def Conditions (p bitlen₁ bitlen₂ : ℕ) : Prop := ∃ p₁ p₂, Auxiliary p p₁ p₂ ∧ len p₁ = bitlen₁ ∧ len p₂ = bitlen₂

section
open Provable_Prime_Construction (Output)
variable (H : HashFunction) {seedlen : ℕ} [Takes H seedlen] {security_strength : ℕ} {seed : BitVec seedlen}

private theorem provableQ_success {N₁ N₂ : ℕ} (h : provableQ H nlen e N₁ N₂ p seed = some (some q)) :
    ¬close nlen p q ∧ ∃ q₁ q₂, Output (nlen / 2) N₁ N₂ e q q₁ q₂ := by
  refine provableQ.partial_correctness H nlen e N₁ N₂ p
    (fun _ r => r = some q → ¬close nlen p q ∧ ∃ q₁ q₂, Output (nlen / 2) N₁ N₂ e q q₁ q₂) ?_ seed _ h rfl
  rintro next ih seed _ h rfl
  split at h
  · cases h
  next found =>
    dsimp only at h
    split at h
    · exact ih _ _ h rfl
    · cases h; exact ⟨‹_›, _, _, Provable_Prime_Construction_success H found⟩

/-- The steps of A.1.4 for any lengths. -/
def provableSteps (nlen e security_strength : ℕ) (seed : BitVec seedlen) (N₁ N₂ N₃ N₄ : ℕ) :
    IfEnds (Option (ℕ × ℕ)) :=
  if nlen < 2048 ∨ ¬validExponent e ∨ seedlen < 2 * security_strength then some none else
  match Provable_Prime_Construction H (nlen / 2) N₁ N₂ seed e with
  | none => some none
  | some (p, _, _, pseed) => (provableQ H nlen e N₃ N₄ p pseed).map (·.map (p, ·))

/-- A.1.2.2 and A.1.4 have the same steps, with the lengths 1 in A.1.2.2. -/
theorem provable_eq (suits) : provablePrimes H nlen e security_strength seed suits =
      provableSteps H nlen e security_strength seed 1 1 1 1 ∧
    ∀ N₁ N₂ N₃ N₄ h, provableWithProvable H nlen e security_strength seed N₁ N₂ N₃ N₄ suits h =
      provableSteps H nlen e security_strength seed N₁ N₂ N₃ N₄ := by
  refine ⟨?_, fun N₁ N₂ N₃ N₄ h => ?_⟩
  all_goals
    simp only [provablePrimes, provableWithProvable, provableSteps]
    split_ifs <;> first | rfl | omega | tauto | skip
    rcases Provable_Prime_Construction .. with _ | ⟨p, _, _, s⟩
    · rfl
    · dsimp only; rcases provableQ .. with _ | _ | _ <;> rfl

private theorem provableSteps_success {N₁ N₂ N₃ N₄ : ℕ} (even : nlen % 2 = 0)
    (h : provableSteps H nlen e security_strength seed N₁ N₂ N₃ N₄ = some (some (p, q))) :
    PrimeCriteria nlen e p q ∧ (∃ p₁ p₂, Output (nlen / 2) N₁ N₂ e p p₁ p₂) ∧
      (∃ q₁ q₂, Output (nlen / 2) N₃ N₄ e q q₁ q₂) ∧ 2 * security_strength ≤ seedlen := by
  unfold provableSteps at h
  split at h
  · cases h
  split at h
  · cases h
  next checks _ _ _ _ _ found =>
  have hp := Provable_Prime_Construction_success H found
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨_, h, _, rfl, rfl, rfl⟩ := h
  obtain ⟨apart, _, _, hq⟩ := provableQ_success H h
  exact ⟨⟨by simp [validLength]; omega, by tauto, ⟨hp.coprime, hq.coprime⟩, ⟨hp.range, hq.range⟩, apart⟩,
    ⟨_, _, hp⟩, ⟨_, _, hq⟩, by omega⟩

/-- A.1.2.2: what SUCCESS implies. -/
theorem provablePrimes_success {suits} (h : provablePrimes H nlen e security_strength seed suits = some (some (p, q))) :
    p.Prime ∧ q.Prime ∧ PrimeCriteria nlen e p q ∧ 2 * security_strength ≤ seedlen := by
  obtain ⟨h, ⟨_, _, hp⟩, ⟨_, _, hq⟩, hs⟩ := provableSteps_success H suits.1 ((provable_eq H suits).1.symm.trans h)
  exact ⟨hp.prime, hq.prime, h, hs⟩

private theorem min_pos (c : Residue) : 140 ≤ (TableA1 nlen c).min := by
  unfold TableA1; split_ifs <;> simp

/-- A.1.4: what SUCCESS implies. -/
theorem provableWithProvable_success {bitlen₁ bitlen₂ bitlen₃ bitlen₄ : ℕ} {suits lengths}
    (h : provableWithProvable H nlen e security_strength seed bitlen₁ bitlen₂ bitlen₃ bitlen₄ suits lengths =
      some (some (p, q))) :
    p.Prime ∧ q.Prime ∧ PrimeCriteria nlen e p q ∧ Conditions p bitlen₁ bitlen₂ ∧ Conditions q bitlen₃ bitlen₄ ∧
      2 * security_strength ≤ seedlen := by
  obtain ⟨h, ⟨_, _, hp⟩, ⟨_, _, hq⟩, hs⟩ := provableSteps_success H suits.1 (((provable_eq H suits).2 ..).symm.trans h)
  have conditions {N₁ N₂ p p₁ p₂} (h : Output (nlen / 2) N₁ N₂ e p p₁ p₂) (T : (TableA1 nlen).Provable N₁ N₂) :
      Conditions p N₁ N₂ := by
    have := min_pos (nlen := nlen) none; have := T.1; have := T.2.1
    have h₁ := h.prime₁; have h₂ := h.prime₂
    rw [if_no (by omega)] at h₁ h₂
    exact ⟨p₁, p₂, ⟨isPrime_iff.2 h₁.1, isPrime_iff.2 h₂.1, h.dvd₁, h.dvd₂⟩, h.len₁, h.len₂⟩
  exact ⟨hp.prime, hq.prime, h, conditions hp lengths.1, conditions hq lengths.2, hs⟩

end

/-! ## A.1.3, A.1.5 and A.1.6 -/

variable {a b : Residue}

/-- A.1.3. -/
theorem probablePrimes_eq_some {DRBGp DRBGq : Candidates nlen} {even} :
    probablePrimes nlen e a b DRBGp DRBGq even = some (some (p, q)) ↔ 2048 ≤ nlen ∧ validExponent e ∧
      First (DRBGp · |>.test) e (candidate a DRBGp) (floorRoot (nlen / 2) < ·) (5 * nlen) p ∧
      First (DRBGq · |>.test) e (candidate b DRBGq) (fun q => floorRoot (nlen / 2) < q ∧ ¬close nlen p q)
        (10 * nlen) q := by
  unfold probablePrimes
  split
  · simp; omega
  rw [← probableP_eq_some (by omega), ← probableQ_eq_some (by omega)]
  split
  · simp [*]
  rcases probableP .. with _ | _ | p' <;> simp
  rcases hq : probableQ nlen e b p' DRBGq 0 0 with _ | _ | q' <;> grind

/-- A.1.3: what SUCCESS implies. No step checks the upper bound in 2 (b) and (c) of A.1.1 after steps 4.3 and 5.3. -/
theorem probablePrimes_success {DRBGp DRBGq : Candidates nlen} {even}
    (h : probablePrimes nlen e a b DRBGp DRBGq even = some (some (p, q))) :
    (∃ i, (DRBGp i).test p = some true) ∧ (∃ j, (DRBGq j).test q = some true) ∧
      (∀ c ∈ a, p % 8 = c) ∧ (∀ c ∈ b, q % 8 = c) ∧
      (p < 2 ^ (nlen / 2) ∨ ∃ c ∈ a, c.val ≠ 7 ∧ p = 2 ^ (nlen / 2) + c) ∧
      (q < 2 ^ (nlen / 2) ∨ ∃ c ∈ b, c.val ≠ 7 ∧ q = 2 ^ (nlen / 2) + c) ∧
      (p < 2 ^ (nlen / 2) → q < 2 ^ (nlen / 2) → PrimeCriteria nlen e p q) := by
  obtain ⟨h, he, ⟨i, rfl, p1, p2, -⟩, j, rfl, q1, q2, -⟩ := probablePrimes_eq_some.1 h
  have hp := (candidate_spec a DRBGp i (by omega)).2
  have hq := (candidate_spec b DRBGq j (by omega)).2
  exact ⟨⟨i, p2.2⟩, ⟨j, q2.2⟩, hp.1, hq.1, hp.2, hq.2, fun _ _ =>
    ⟨by simp [validLength]; omega, he, ⟨p2.1, q2.1⟩, ⟨⟨p1, by omega⟩, q1.1, by omega⟩, q1.2⟩⟩

variable {bitlen₁ bitlen₂ bitlen₃ bitlen₄ : ℕ} {startsp : Starts nlen} {startsq : ℕ → Starts nlen}

/-- A.1.5 and A.1.6: what both methods establish, with the values `Xp` and `Xq` from B.9. -/
structure Probable (e : ℕ) (a b : Residue) (startsp : Starts nlen) (startsq : ℕ → Starts nlen) (p q : ℕ) : Prop where
  criteria : PrimeCriteria nlen e p q
  residues : (∀ c ∈ a, p % 8 = c) ∧ ∀ c ∈ b, q % 8 = c
  passed : ∃ i j k, (startsp i).X ≤ p ∧ (startsq j k).X ≤ q ∧ ¬close nlen (startsp i).X (startsq j k).X ∧
    (∃ m, (startsp i).test m p = some true) ∧ ∃ m, (startsq j k).test m q = some true

private theorem probable {p₁ p₂ q₁ q₂ : Positive} {Xp Xq j : ℕ} (even : nlen % 2 = 0) (h : ¬nlen < 2048)
    (he : validExponent e) (hp : probablePrimeFactor p₁ p₂ nlen e a startsp = some (some (p, Xp)))
    (hq : probablePrimeFactor q₁ q₂ nlen e b (startsq j) = some (some (q, Xq)))
    (hX : ¬close nlen Xp Xq) (apart : ¬close nlen p q) : Probable e a b startsp startsq p q := by
  obtain ⟨p2, -, p3, p4, i, _, rfl, p1⟩ := probablePrimeFactor.success hp
  obtain ⟨q2, -, q3, q4, k, _, rfl, q1⟩ := probablePrimeFactor.success hq
  exact ⟨⟨by simp [validLength]; omega, he, ⟨p1.1, q1.1⟩, ⟨p2, q2⟩, apart⟩, ⟨p3, q3⟩,
    i, j, k, p4, q4, hX, ⟨_, p1.2⟩, _, q1.2⟩

section
variable (H : HashFunction) {seedlen : ℕ} [Takes H seedlen] {security_strength : ℕ} {seed : BitVec seedlen}

private theorem conditions {N₁ N₂ X : ℕ} {p₁ p₂ : Positive} {starts : Starts nlen} {s₁ s₂ : BitVec seedlen} {r₁ r₂}
    (h₁ : ST_Random_Prime H N₁ s₁ = some (p₁, r₁)) (h₂ : ST_Random_Prime H N₂ s₂ = some (p₂, r₂))
    (h : probablePrimeFactor p₁ p₂ nlen e a starts = some (some (p, X))) : Conditions p N₁ N₂ :=
  have h₁ := ST_Random_Prime_success H h₁
  have h₂ := ST_Random_Prime_success H h₂
  ⟨p₁, p₂, ⟨isPrime_iff.2 h₁.1, isPrime_iff.2 h₂.1, (probablePrimeFactor.success h).2.1.2⟩, h₁.2.2.1, h₂.2.2.1⟩

private theorem q_success {Xp j : ℕ}
    (h : probableWithProvable.q H nlen e b bitlen₃ bitlen₄ p Xp startsq seed j = some (some q)) :
    Conditions q bitlen₃ bitlen₄ ∧ ∃ j q₁ q₂ Xq,
      probablePrimeFactor q₁ q₂ nlen e b (startsq j) = some (some (q, Xq)) ∧
      ¬close nlen p q ∧ ¬close nlen Xp Xq := by
  refine probableWithProvable.q.partial_correctness H nlen e b bitlen₃ bitlen₄ p Xp startsq
    (fun _ _ r => r = some q → Conditions q bitlen₃ bitlen₄ ∧ ∃ j q₁ q₂ Xq,
      probablePrimeFactor q₁ q₂ nlen e b (startsq j) = some (some (q, Xq)) ∧ ¬close nlen p q ∧ ¬close nlen Xp Xq)
    ?_ seed j _ h rfl
  rintro next ih seed j _ h rfl
  split at h
  on_goal 2 => cases h
  split at h
  on_goal 2 => cases h
  next h₁ _ _ _ _ h₂ =>
  obtain ⟨_ | ⟨q, Xq⟩, h₃, h⟩ := Option.bind_eq_some_iff.1 h
  · cases h
  dsimp only at h
  split at h
  · exact ih _ _ _ h rfl
  next far => cases h; exact ⟨conditions H h₁ h₂ h₃, j, _, _, Xq, h₃, not_or.1 far⟩

/-- A.1.5: what SUCCESS implies. -/
theorem probableWithProvable_success {suits lengths} (h : probableWithProvable H nlen e security_strength seed a b
      bitlen₁ bitlen₂ bitlen₃ bitlen₄ startsp startsq suits lengths = some (some (p, q))) :
    Probable e a b startsp startsq p q ∧ Conditions p bitlen₁ bitlen₂ ∧ Conditions q bitlen₃ bitlen₄ ∧
      2 * security_strength ≤ seedlen := by
  unfold probableWithProvable at h
  split_ifs at h with h1 h2 h3
  any_goals cases h
  split at h
  on_goal 2 => cases h
  split at h
  on_goal 2 => cases h
  next h₁ _ _ _ _ h₂ =>
  obtain ⟨_ | ⟨p, Xp⟩, hp, h⟩ := Option.bind_eq_some_iff.1 h
  · cases h
  obtain ⟨_ | q, hq, ⟨⟩⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨c, _, _, _, _, hq, apart, hX⟩ := q_success H hq
  exact ⟨probable suits.1 h1 h2 hp hq hX apart, conditions H h₁ h₂ hp, c, by omega⟩

end

/-- A.1.6: what SUCCESS implies. -/
theorem probableWithProbable_success {Xp₁ : Search bitlen₁} {Xp₂ : Search bitlen₂}
    {Xq₁ : ℕ → Search bitlen₃} {Xq₂ : ℕ → Search bitlen₄} {even lengths}
    (h : probableWithProbable nlen e a b Xp₁ Xp₂ startsp Xq₁ Xq₂ startsq even lengths = some (some (p, q))) :
    Probable e a b startsp startsq p q ∧
      (∃ p₁ ∈ Xp₁.prime, ∃ p₂ ∈ Xp₂.prime, p₁.val ∣ p - 1 ∧ p₂.val ∣ p + 1) ∧
      ∃ j, ∃ q₁ ∈ (Xq₁ j).prime, ∃ q₂ ∈ (Xq₂ j).prime, q₁.val ∣ q - 1 ∧ q₂.val ∣ q + 1 := by
  unfold probableWithProbable at h
  split_ifs at h with h1 h2
  any_goals cases h
  obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨p₂, h₂, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_ | ⟨p, Xp⟩, hp, h⟩ := Option.bind_eq_some_iff.1 h
  · cases h
  obtain ⟨_ | q, hq, ⟨⟩⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨j, q₁, q₂, _, h₃, h₄, hq, hX, apart⟩ := probableWithProbable.q_success hq
  exact ⟨probable even h1 h2 hp hq hX apart, ⟨p₁, h₁, p₂, h₂, (probablePrimeFactor.success hp).2.1.2⟩,
    j, q₁, h₃, q₂, h₄, (probablePrimeFactor.success hq).2.1.2⟩

end Standards.Fips186
