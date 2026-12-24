import Agree.Fips186.Primality
import Theorems.Fips186.Keys

/-! FIPS 186-5, 5.1, A.1.1 and A.1.3. The outside procedure sets the two leading bits of each candidate, as steps 4.2.1
and 5.2.1 allow, has no residues `a` and `b`, and gives up after `5 (nlen / 2)` candidates. -/
namespace Agree.Fips186
open Standards Standards.Fips186 VG.Spec
open Standards.Rfc8017 (OS2IP)
variable {bits nlen e p q : ℕ}

/-! ## Parameters -/

/-- All exponents. -/
theorem exponentValid : RsaKeyGen.exponentValid e ∧ 2 ^ 16 < e ↔ validExponent e ∧ e < 2 ^ 32 := by
  simp only [RsaKeyGen.exponentValid, validExponent, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  have : 2 ^ 32 < 2 ^ 256 := by decide
  omega

/-- All lengths and exponents. Theirs rounds the length down. -/
theorem params_eq_some : RsaKeyGen.params bits e = some nlen ↔
    RsaKeyGen.exponentValid e ∧ 512 ≤ bits ∧ bits ≤ 8192 ∧ nlen = bits / 128 * 128 := by
  grind [RsaKeyGen.params, RsaKeyGen.modulusBits, RsaKeyGen.maxBits, RsaKeyGen.minBits]

/-- The lengths and exponents that both take. -/
theorem params : RsaKeyGen.params nlen e = some nlen ∧ 2048 ≤ nlen ∧ 2 ^ 16 < e ↔
    validLength nlen ∧ validExponent e ∧ nlen % 128 = 0 ∧ nlen ≤ 8192 ∧ e < 2 ^ 32 := by
  have := @exponentValid e
  simp only [params_eq_some, validLength, decide_eq_true_eq]
  grind

/-- All numbers. -/
theorem tooClose : RsaKeyGen.tooClose (nlen / 2) (some p) q = close nlen p q := by
  simp only [RsaKeyGen.tooClose, close, RsaKeyGen.absDiff]
  congr 2; split <;> omega

/-! ## Primes -/

/-- The string for a candidate from the number `x`, with the two leading bits set. -/
def string (bits x : ℕ) : Vector Bool bits := bitsMsb (.ofNat _ (x ||| 3 * 2 ^ (bits - 2)))

/-- All numbers, and lengths from 2 on. No candidate of theirs is refused in step 4.4 or 5.4. -/
theorem candidate (h : 2 ≤ bits) (x : ℕ) :
    RsaKeyGen.candidate bits x = adjust none (bitStringToInteger (string bits x)) ∧
    floorRoot bits < RsaKeyGen.candidate bits x := by
  obtain ⟨n, rfl⟩ : ∃ n, bits = n + 2 := ⟨bits - 2, by omega⟩
  have pos := Nat.two_pow_pos n
  have one (y : ℕ) : y ||| 1 = if y % 2 ≠ 1 then y + 1 else y := by
    have : (y ||| 1) % 2 = 1 := by simp
    have : (y ||| 1) / 2 = y / 2 := by simp [Nat.or_div_two]
    split <;> omega
  constructor
  · rw [RsaKeyGen.candidate, one, string, bitStringToInteger, natOfBitsMsb_bitsMsb, BitVec.toNat_ofNat,
      Nat.or_mod_two_pow, Nat.mod_eq_of_lt (a := 3 * _) (by simp [pow_succ]; omega)]; rfl
  · have : 3 * 2 ^ n ≤ RsaKeyGen.candidate (n + 2) x := Nat.right_le_or.trans Nat.left_le_or
    rw [floorRoot_lt_iff, show n + 2 - 1 = n + 1 from rfl, pow_succ 2 n]
    nlinarith

section
variable (nlen e : ℕ) (p : Option ℕ) (r : Bytes)

/-- The octets that they have left after `j` candidates. -/
def left : ℕ → Bytes
  | 0 => r
  | j + 1 => ((RsaKeyGen.candidateStep (nlen / 2) e p (left j)).map (·.2)).getD []

/-- The strings and tests that `r` gives. -/
def candidates : Candidates nlen := fun j =>
  let r := left nlen e p r j
  ⟨string _ (OS2IP (r.take (nlen / 2 / 8))), test (nlen / 2) (r.drop (nlen / 2 / 8))⟩

/-- Step 4 of A.1.3, or step 5 if `p` is given. -/
def probable (i j : ℕ) : IfEnds (Option ℕ) :=
  match p with
  | none => probableP nlen e none (candidates nlen e none r) i j
  | some p => probableQ nlen e none p (candidates nlen e p r) i j

end

/-- One turn, for all lengths from 6 on and all octets that suffice. -/
theorem candidateStep (h : 6 ≤ nlen) {p r r' j c}
    (step : RsaKeyGen.candidateStep (nlen / 2) e p (left nlen e p r j) = some (c, r')) (i : ℕ) :
    r' <:+ (left nlen e p r j).drop (nlen / 2 / 8) ∧ probable nlen e p r i j = match (generalizing := false) c with
      | .prime c => some (some c)
      | .close => probable nlen e p r i (j + 1)
      | .rejected =>
        if i + 1 ≥ (if p.isSome then 10 else 5) * nlen then some none else probable nlen e p r (i + 1) (j + 1) := by
  simp only [RsaKeyGen.candidateStep, draw, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.ite_none_right_eq_some, Option.some.injEq] at step
  obtain ⟨_, ⟨-, rfl⟩, step⟩ := step
  obtain ⟨e₀, root⟩ := candidate (bits := nlen / 2) (by omega) (OS2IP ((left nlen e p r j).take (nlen / 2 / 8)))
  have odd := Nat.odd_iff.1 (adjust_isLeast none (bitStringToInteger (candidates nlen e p r j).string)).1.2.1
  have turn : probable nlen e p r i j = let w := adjust none (bitStringToInteger (candidates nlen e p r j).string)
      if RsaKeyGen.tooClose (nlen / 2) p w then probable nlen e p r i (j + 1) else
      (if (w - 1).gcd e = 1 then (candidates nlen e p r j).test w else pure false) >>= fun b =>
      if b then some (some w) else
      if i + 1 ≥ (if p.isSome then 10 else 5) * nlen then some none else probable nlen e p r (i + 1) (j + 1) := by
    rw [e₀] at root
    cases p
    · rw [probable, probableP]; exact if_no root.not_ge ..
    · simp only [tooClose]; rw [probable, probableQ]; exact if_no root.not_ge ..
  rw [turn]
  simp only [candidates, ← e₀] at odd ⊢
  clear turn e₀
  dsimp only at step
  generalize RsaKeyGen.candidate .. = w at *
  have big : 3 < w := by
    have := Nat.pow_le_pow_right two_pos (show 2 ≤ nlen / 2 - 1 by omega)
    rw [floorRoot_lt_iff] at root; nlinarith
  generalize (left nlen e p r j).drop (nlen / 2 / 8) = r₀ at *
  split at step
  · cases step; simp [*]
  rw [← apply_ite (Option.bind · _), Option.bind_eq_some_iff] at step
  obtain ⟨⟨b, r₁⟩, t, step⟩ := step
  have : r₁ <:+ r₀ ∧ (if (w - 1).gcd e = 1 then test (nlen / 2) r₀ w else pure false) = some b := by
    by_cases g : (w - 1).gcd e = 1 <;> simp only [g, ite_true, ite_false]
    · have := test_eq_some (nlen / 2) odd big (r := r₀) (r' := r₁) (b := b)
        (by rw [← t]; cases RsaKeyGen.obviouslyComposite .. <;> simp [g])
      exact this.symm
    · simp [g] at t; exact ⟨t.2 ▸ List.suffix_rfl, congrArg some t.1.symm⟩
  rw [if_no ‹_›, this.2]
  cases b <;> cases step <;> exact ⟨this.1, rfl⟩

/-- Their limit for both primes. -/
theorem primeLimit (he : validExponent e) : RsaKeyGen.primeLimit (nlen / 2) e = 5 * (nlen / 2) :=
  if_no (by rintro rfl; cases he) ..

/-- Their prime is ours. Where they give up, we have counted as many candidates as their limit, and go on. -/
def Outcome (nlen e : ℕ) (p : Option ℕ) (r r' : Bytes) : Except RsaKeyGen.Failure ℕ → Prop
  | .ok c => probable nlen e p r 0 0 = some (some c)
  | .error .tooManyIterations => ∃ j, r' = left nlen e p r j ∧
    probable nlen e p r 0 0 = probable nlen e p r (RsaKeyGen.primeLimit (nlen / 2) e) j
  | .error f => f = .internal ∧ (nlen / 2 < 128 ∨ nlen / 2 % 64 ≠ 0)

/-- All lengths from 6 on, exponents and octets that suffice. -/
theorem generatePrime (h : 6 ≤ nlen) {p r r' result}
    (run : RsaKeyGen.generatePrime (nlen / 2) e p r = some (result, r')) :
    r' <:+ r ∧ Outcome nlen e p r r' result := by
  rw [RsaKeyGen.generatePrime] at run
  split at run
  · cases run; exact ⟨List.suffix_rfl, rfl, ‹_›⟩
  refine loop_some (fun i r₁ => r₁ <:+ r ∧ ∃ j, r₁ = left nlen e p r j ∧
    probable nlen e p r 0 0 = probable nlen e p r i j ∧ i < RsaKeyGen.primeLimit (nlen / 2) e)
    (fun x r₁ => r₁ <:+ r ∧ Outcome nlen e p r r₁ x) ?_
    ⟨List.suffix_rfl, 0, rfl, rfl, by unfold RsaKeyGen.primeLimit; split <;> omega⟩ run
  rintro i _ x r₂ ⟨suffix, j, rfl, e₀, hi⟩ e₁
  simp only [RsaKeyGen.primeStep, Option.bind_eq_bind, Option.bind_eq_some_iff] at e₁
  obtain ⟨⟨c, r₃⟩, step, e₁⟩ := e₁
  have next : r₃ = left nlen e p r (j + 1) := by rw [left, step]; rfl
  obtain ⟨suffix', turn⟩ := candidateStep h step i
  replace suffix' := suffix'.trans (List.drop_suffix ..)
  have lt : ¬i + 1 ≥ (if p.isSome then 10 else 5) * nlen := by
    unfold RsaKeyGen.primeLimit at hi; split <;> split at hi <;> omega
  rw [← e₀] at turn
  cases c <;> simp only [if_no lt] at turn e₁
  · cases e₁; exact ⟨suffix'.trans suffix, turn⟩
  · cases e₁; exact ⟨suffix'.trans suffix, _, next, turn, hi⟩
  · split at e₁ <;> cases e₁
    · exact ⟨suffix'.trans suffix, _, next, by rwa [show RsaKeyGen.primeLimit _ e = i + 1 by omega]⟩
    · exact ⟨suffix'.trans suffix, _, next, turn, by omega⟩

/-- Theirs has no value only if the octets do not last for some candidate and all its rounds. -/
theorem generatePrime_none {p r} (run : RsaKeyGen.generatePrime (nlen / 2) e p r = none) : ∃ j,
    let w := adjust none (bitStringToInteger (candidates nlen e p r j).string)
    let r := left nlen e p r j
    r.length < nlen / 2 / 8 + rounds w (r.drop (nlen / 2 / 8)) * size w := by
  rw [RsaKeyGen.generatePrime] at run
  split at run <;> try contradiction
  refine by_contra fun h => Option.isSome_iff_ne_none.1 (loop_isSome (fun _ r₁ => ∃ j, r₁ = left nlen e p r j) ?_
    ⟨0, rfl⟩) run
  rintro i _ ⟨j, rfl⟩
  obtain ⟨e₀, root⟩ := candidate (bits := nlen / 2) (by omega) (OS2IP ((left nlen e p r j).take (nlen / 2 / 8)))
  have l := not_lt.1 (not_exists.1 h j)
  have odd := Nat.odd_iff.1 (adjust_isLeast none (bitStringToInteger (candidates nlen e p r j).string)).1.2.1
  simp only [candidates, ← e₀] at l odd
  obtain ⟨⟨c, r₁⟩, step⟩ : ∃ x, RsaKeyGen.candidateStep (nlen / 2) e p (left nlen e p r j) = some x := by
    have := Nat.pow_le_pow_right two_pos (show 2 ≤ nlen / 2 - 1 by omega)
    obtain ⟨⟨b, _⟩, t⟩ := Option.isSome_iff_exists.1 (primalityTest_isSome odd (by
      rw [floorRoot_lt_iff] at root; nlinarith) (r := (left nlen e p r j).drop (nlen / 2 / 8)) (by simp; omega))
    simp only [RsaKeyGen.candidateStep, draw, if_yes (Nat.le_of_add_right_le l), Option.bind_eq_bind,
      Option.bind_some, t]
    split_ifs <;> exact ⟨_, rfl⟩
  have := (candidateStep (by omega) step i).1.length_le
  have next : (∃ j, r₁ = left nlen e p r j) ∧ r₁.length < (left nlen e p r j).length :=
    ⟨⟨j + 1, by rw [left, step]; rfl⟩, by simp at this; omega⟩
  simp only [RsaKeyGen.primeStep, step, Option.bind_eq_bind, Option.bind_some]
  cases c <;> dsimp only <;> try split
  all_goals exact ⟨_, _, rfl, fun _ _ => next⟩

/-- All valid lengths and exponents: two primes of theirs are those of A.1.3, and meet the criteria. -/
theorem probablePrimes_eq (hn : validLength nlen) (he : validExponent e) {r r₁ r₂}
    (hp : RsaKeyGen.generatePrime (nlen / 2) e none r = some (.ok p, r₁))
    (hq : RsaKeyGen.generatePrime (nlen / 2) e p r₁ = some (.ok q, r₂)) (even) :
    probablePrimes nlen e none none (candidates nlen e none r) (candidates nlen e p r₁) even = some (some (p, q)) ∧
      PrimeCriteria nlen e p q ∧ Odd p ∧ Odd q := by
  have : 2048 ≤ nlen := by simp [validLength] at hn; omega
  have hp : probableP .. = _ := (generatePrime (by omega) hp).2
  have hq : probableQ .. = _ := (generatePrime (by omega) hq).2
  have e : probablePrimes nlen e none none (candidates nlen e none r) (candidates nlen e p r₁) even =
      some (some (p, q)) := by simp [probablePrimes, *]
  obtain ⟨⟨_, hp, -⟩, ⟨_, hq, -⟩⟩ := (probablePrimes_eq_some.1 e).2.2
  obtain ⟨-, -, -, -, lp, lq, h⟩ := probablePrimes_success e
  exact ⟨e, h (by simpa using lp) (by simpa using lq), hp ▸ (candidate_spec _ _ _ (by omega)).1,
    hq ▸ (candidate_spec _ _ _ (by omega)).1⟩

/-! ## Keys -/

/-- Their form of a key, with the greater prime first. -/
def key (e p q d qInv : ℕ) : RsaKeyGen.Key :=
  ⟨p * q, e, d, max p q, min p q, d % (max p q - 1), d % (min p q - 1), qInv⟩

private theorem symm (h : PrimeCriteria nlen e p q) : PrimeCriteria nlen e q p :=
  ⟨h.length, h.exponent, h.coprime.symm, h.range.symm, by
    rw [close, ← Int.natAbs_neg, neg_sub]; exact h.apart⟩

/-- All odd numbers that meet the criteria, within their limits. Their checks of the key fail only if `p` and `q` have
a common factor. -/
theorem keyFromPrimes (h : PrimeCriteria nlen e p q) (odd : Odd p ∧ Odd q) (limits : nlen ≤ 8192 ∧ e < 2 ^ 33) :
    RsaKeyGen.keyFromPrimes nlen e p q = match privateExponent nlen e p q, inverse (min p q) (max p q) with
      | none, _ => .inr ()
      | some _, none => .inl (.error .internal)
      | some d, some qInv => .inl (.ok (key e p q d qInv)) := by
  wlog lt : q < p generalizing p q
  · have ne : p ≠ q := fun c => h.apart (by simp [close, c])
    have := this (symm h) odd.symm (by omega)
    rw [RsaKeyGen.keyFromPrimes, if_no (by omega)] at this
    rw [RsaKeyGen.keyFromPrimes, if_yes (by omega), this]
    simp only [privateExponent, key, Nat.lcm_comm, min_comm, max_comm, mul_comm]
  have hl := h.len_mul
  have ⟨hn, he, _, ⟨⟨hp, _⟩, hq, _⟩, _⟩ := h
  simp only [validLength, validExponent, decide_eq_true_eq, floorRoot_lt_iff] at hn he hp hq
  have : 2 ^ 33 ≤ 2 ^ (nlen / 2 - 1) := Nat.pow_le_pow_right two_pos (by omega)
  have : 2 ^ 33 < q := by nlinarith
  have le := Nat.le_of_dvd (Nat.lcm_pos (by omega) (by omega)) (Nat.dvd_lcm_left (p - 1) (q - 1))
  obtain ⟨d, ed, -⟩ := h.inverse_eq
  obtain ⟨-, -, hd, one⟩ := inverse_eq_some.1 ed
  simp only [RsaKeyGen.keyFromPrimes, if_no lt.not_gt, privateExponent, min_eq_right lt.le, max_eq_left lt.le, key,
    inverse_eq e (show 0 < (p - 1).lcm (q - 1) by omega), inverse_eq q (show 0 < p by omega), Nat.mod_eq_of_lt lt,
    Nat.mod_eq_of_lt (show e < (p - 1).lcm (q - 1) by omega), ed, Option.bind_eq_bind, Option.bind_some]
  split
  · rfl
  cases ei : inverse q p
  · rfl
  obtain ⟨-, -, hi, one'⟩ := inverse_eq_some.1 ei
  refine if_yes ⟨hl, ?_⟩ ..
  have octets {x} (hx : x ≤ p * q) : Rsa.os2ip (Rsa.i2osp x (octetLength (p * q))) = x := by
    have := integerToOctetString_eq_I2OSP (lt_pow_octetLength hx)
    rw [Rfc8017.os2ip, Rfc8017.i2osp this.1, this.2]
  have unit {x} (hx : x ∣ (p - 1).lcm (q - 1)) (h : 1 < x) : e * d % x = 1 := by
    rw [← Nat.mod_mod_of_dvd _ hx, one, Nat.mod_eq_of_lt h]
  have mp := unit (Nat.dvd_lcm_left ..) (by omega)
  have mq := unit (Nat.dvd_lcm_right ..) (by omega)
  have := Nat.mod_lt d (show 0 < p - 1 by omega); have := Nat.mod_lt d (show 0 < q - 1 by omega)
  have : p < p * q := by nlinarith
  have : d < p * q := hd.trans_le ((Nat.lcm_le_mul (by omega) (by omega)).trans (Nat.mul_le_mul (by omega) (by omega)))
  have : Rsa.modulusValid (p * q) (octetLength (p * q)) := by
    have e : len (p * q) = Standards.Rfc8017.modBits (p * q) := if_no (by omega) ..
    rw [Rfc8017.modulusValid (lt_pow_octetLength le_rfl), Standards.Rfc8017.k, octetLength, ← e]
    exact ⟨Nat.odd_iff.1 (odd.1.mul odd.2), by omega, by omega, rfl⟩
  simp (disch := omega) only [RsaKeyGen.keyValid, Rsa.checkKey, RsaKeyGen.Key.octets,
    show ∀ k : RsaKeyGen.Key, k.len = octetLength k.n from fun _ => rfl, octets, Rfc8017.length_i2osp]
  simp [Rsa.keyValid, Rsa.exponentValid, mul_comm d, *]
  omega

/-- Every key pair within their limits comes from its primes. -/
theorem keyFromPrimes_keyPair {n d : ℕ} (h : KeyPair nlen n e d p q) (limits : nlen ≤ 8192 ∧ e < 2 ^ 33) :
    ∃ qInv, RsaKeyGen.keyFromPrimes nlen e p q = .inl (.ok (key e p q d qInv)) := by
  obtain ⟨hp, hq, -, c, -⟩ := keyPair_iff.1 h
  have ne : p ≠ q := fun e => c.apart (by simp [close, e])
  have odd {x} (hx : x.Prime) (r : InRange (nlen / 2) x) : Odd x := hx.odd_of_ne_two <| by
    have : 2048 ≤ nlen := by have := c.length; simp [validLength] at this; omega
    have := Nat.pow_le_pow_right two_pos (show 1 ≤ nlen / 2 - 1 by omega)
    have := floorRoot_lt_iff.1 r.1
    rintro rfl; nlinarith
  obtain ⟨qInv, e⟩ : ∃ x, inverse (min p q) (max p q) = some x := Option.ne_none_iff_exists'.1 <|
    inverse_eq_none.not_left.2 ⟨by have := hp.pos; have := hq.pos; omega, by omega, by
      have := (Nat.coprime_primes hp hq).2 ne
      rcases le_total p q with l | l <;> simp [l, this, this.symm]⟩
  exact ⟨qInv, by rw [keyFromPrimes c ⟨odd hp c.range.1, odd hq c.range.2⟩ limits,
    c.privateExponent_eq_some.2 h.2.2.2.2, e]⟩

/-- A key of theirs, from the primes that A.1.3 finds in `r₁` and `r₂`. -/
structure Generated (nlen e : ℕ) (r₁ r₂ : Bytes) (p q : ℕ) (k : RsaKeyGen.Key) : Prop where
  primes : ∀ even, probablePrimes nlen e none none (candidates nlen e none r₁) (candidates nlen e p r₂) even =
    some (some (p, q))
  exponent : privateExponent nlen e p q = some k.d
  coefficient : inverse (min p q) (max p q) = some k.qInv
  form : k = key e p q k.d k.qInv
  criteria : criteria nlen e p q k.d
  pair : p.Prime → q.Prime → KeyPair nlen k.n e k.d p q

section
variable (hn : validLength nlen) (he : validExponent e) (limits : nlen ≤ 8192 ∧ e < 2 ^ 33)
include hn he limits

private theorem keyStep {r r' x} (step : RsaKeyGen.keyStep nlen e () r = some (x, r')) : r' <:+ r ∧
    ∀ k, x = .inl (.ok k) → ∃ r₂ p q, r₂ <:+ r ∧ Generated nlen e r r₂ p q k := by
  have : 6 ≤ nlen := by simp [validLength] at hn; omega
  simp only [RsaKeyGen.keyStep, Option.bind_eq_bind, Option.bind_eq_some_iff] at step
  obtain ⟨⟨_ | p, r₁⟩, hp, step⟩ := step
  · cases step; exact ⟨(generatePrime this hp).1, nofun⟩
  simp only [Option.bind_eq_some_iff] at step
  obtain ⟨⟨_ | q, r₂⟩, hq, step⟩ := step <;> cases step <;>
    refine ⟨(generatePrime this hq).1.trans (generatePrime this hp).1, fun k e => ?_⟩
  · cases e
  have primes := probablePrimes_eq hn he hp hq
  obtain ⟨-, c, odd⟩ := primes (by simp [validLength] at hn; omega)
  rw [keyFromPrimes c odd limits] at e
  split at e <;> cases e
  exact ⟨_, _, _, (generatePrime this hp).1, fun _ => (primes _).1, ‹_›, ‹_›, rfl, c.privateExponent_eq_some.1 ‹_›,
    fun hp hq => c.keyPair hp hq ‹_›⟩

private theorem generateOnce {r r' x} (run : RsaKeyGen.generateOnce nlen e r = some (x, r')) : r' <:+ r ∧
    ∀ k, x = .ok k → ∃ r₁ r₂ p q, r₂ <:+ r₁ ∧ r₁ <:+ r ∧ Generated nlen e r₁ r₂ p q k := by
  refine loop_some (fun _ r₁ => r₁ <:+ r) (fun x r₁ => r₁ <:+ r ∧
    ∀ k, x = .ok k → ∃ r₁ r₂ p q, r₂ <:+ r₁ ∧ r₁ <:+ r ∧ Generated nlen e r₁ r₂ p q k) ?_ List.suffix_rfl run
  rintro _ r₁ (x | _) r₂ suffix step <;> obtain ⟨a, b⟩ := keyStep hn he limits step
  · refine ⟨a.trans suffix, fun k e => ?_⟩
    obtain ⟨_, _, _, s, g⟩ := b k (congrArg _ e)
    exact ⟨_, _, _, _, s, suffix, g⟩
  · exact a.trans suffix

end

/-- All lengths and exponents that both take, and all octets: each key of theirs comes from A.1.3 and A.1.1, on what is
left of the octets after their earlier attempts. -/
theorem generate (params : RsaKeyGen.params bits e = some nlen) (h : 2048 ≤ bits ∧ 2 ^ 16 < e) {r k}
    (run : RsaKeyGen.generate bits e r = some (.ok k)) :
    ∃ r₁ r₂ p q, r₂ <:+ r₁ ∧ r₁ <:+ r ∧ Generated nlen e r₁ r₂ p q k := by
  obtain ⟨he, _, _, hn⟩ := params_eq_some.1 params
  have he := exponentValid.1 ⟨he, h.2⟩
  have once := @generateOnce nlen e (by simp [validLength]; omega) he.1 (by omega)
  simp only [RsaKeyGen.generate, params] at run
  generalize 4 = n at run
  induction n generalizing r with
  | zero => cases run
  | succ n ih =>
    rw [RsaKeyGen.generate.attempts] at run
    split at run <;> try cases run
    · obtain ⟨_, _, _, _, a, b, g⟩ := ih run
      exact ⟨_, _, _, _, a, b.trans (once ‹_›).1, g⟩
    · exact (once ‹_›).2 _ rfl

/-- The first attempt: two primes without a common factor give the key of A.1.1, unless new values are needed. -/
theorem generate_first (params : RsaKeyGen.params bits e = some nlen) (h : 2048 ≤ bits ∧ 2 ^ 16 < e) {r r₁ r₂}
    (hp : RsaKeyGen.generatePrime (nlen / 2) e none r = some (.ok p, r₁))
    (hq : RsaKeyGen.generatePrime (nlen / 2) e p r₁ = some (.ok q, r₂)) {d qInv}
    (hd : privateExponent nlen e p q = some d) (hi : inverse (min p q) (max p q) = some qInv) :
    RsaKeyGen.generate bits e r = some (.ok (key e p q d qInv)) := by
  obtain ⟨he, _, _, hn⟩ := params_eq_some.1 params
  have he := exponentValid.1 ⟨he, h.2⟩
  obtain ⟨-, c, odd⟩ := probablePrimes_eq (by simp [validLength]; omega) he.1 hp hq (by omega)
  simp only [RsaKeyGen.generate, params, RsaKeyGen.generate.attempts, RsaKeyGen.generateOnce]
  rw [RsaKeyGen.loop]
  simp [RsaKeyGen.keyStep, hp, hq, keyFromPrimes c odd (by omega), hd, hi]

set_option exponentiation.threshold 1024 in
/-- Octets that give a key: each prime is followed by 16 times the base 2. -/
theorem witness_generate : ∃ r k, RsaKeyGen.generate 2048 65537 r = some (.ok k) := by
  have prime (p : Option ℕ) (c : ℕ) (r : Bytes)
      (h : (List.range' 2 3670).all (c % · ≠ 0) ∧ RsaKeyGen.candidate 1024 c = c ∧ ¬RsaKeyGen.tooClose 1024 p c ∧
        (c - 1).gcd 65537 = 1 ∧ c < 256 ^ 128) {r'} (t : RsaKeyGen.primalityTest c r = some (true, r')) :
      RsaKeyGen.generatePrime (2048 / 2) 65537 p (Rsa.i2osp c 128 ++ r) = some (.ok c, r') := by
    have e := integerToOctetString_eq_I2OSP h.2.2.2.2
    have : ¬RsaKeyGen.obviouslyComposite 1024 c := fun o => by
      obtain ⟨s, hs, d, -⟩ := (obviouslyComposite 1024 (by rw [← h.2.1]; simp [RsaKeyGen.candidate])).1 o
      have : s.val ≤ 3671 := (mem_primesUpTo.1 hs).1
      have := (mem_primesUpTo.1 hs).2.two_le
      simpa [Nat.mod_eq_zero_of_dvd d] using List.all_eq_true.1 h.1 s (by simp; omega)
    rw [RsaKeyGen.generatePrime, if_no (by decide), RsaKeyGen.loop]
    simp [RsaKeyGen.primeStep, RsaKeyGen.candidateStep, draw, Rfc8017.i2osp e.1, *]
  let two := (List.replicate 16 (Rsa.i2osp 2 128)).flatten
  let p := 2 ^ 1024 - 105
  let q := 3 * 2 ^ 1022 + 1037
  obtain ⟨⟨d, hd⟩, qInv, hi⟩ : (∃ d, privateExponent 2048 65537 p q = some d) ∧
      ∃ x, inverse (min p q) (max p q) = some x := by
    simp only [← Option.isSome_iff_exists]; decide +kernel
  exact ⟨_, _, generate_first (by decide) (by decide)
    (prime none p (two ++ (Rsa.i2osp q 128 ++ two)) (by decide +kernel) (r' := Rsa.i2osp q 128 ++ two)
      (by decide +kernel))
    (prime p q two (by decide +kernel) (r' := []) (by decide +kernel)) hd hi⟩

/-- Theirs refuses all other lengths and exponents. -/
theorem generate_refused (h : RsaKeyGen.params bits e = none) (r : Bytes) :
    RsaKeyGen.generate bits e r = some (.error .badParameters) := by rw [RsaKeyGen.generate, h]

end Agree.Fips186
