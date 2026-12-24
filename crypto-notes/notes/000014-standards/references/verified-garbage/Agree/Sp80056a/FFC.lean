import Agree.Loops
import Agree.Rfc7919
import Theorems.Sp80056a.Groups

/-! SP 800-56A, Diffie-Hellman over `GF(p)`. Their parameters may leave `q` out, which selects partial validation.
Theirs has no MQV, key derivation or key confirmation. -/
namespace Agree.Sp80056a
open Standards Standards.Sp80056a VG.Spec
open Standards.Sec1 (Interval)
open Ffdh (exchangeOp)

/-! ## 3.2 and C -/

/-- All positive numbers. -/
theorem bitLength (x : ℕ) [NeZero x] : RsaKeyGen.bitLength x = len x := if_no (NeZero.ne x) ..

/-- All numbers that fit. -/
theorem i2osp (C n : ℕ) (h) : Rsa.i2osp C n = (integerToByteString C n h).toList := by
  rw [integerToByteString_eq]
  exact Rfc8017.i2osp (Rfc8017.I2OSP_eq_some.2 (Sec1.octetsToInteger_integerToOctets ..))

/-- All strings of whole bytes. -/
theorem os2ip (X : Bytes) {n} (b : Vector Bool n) (h : b.toList = bitsOfBytesMsb X) :
    Rsa.os2ip X = bitStringToInteger b := by
  rw [bitStringToInteger_eq, h, natOfBitsMsb_bitsOfBytesMsb]; exact Rfc8017.os2ip X

/-- All odd numbers above 1. -/
theorem byteLength_eq {p : ℕ} (odd : p % 2 = 1) (h : 1 < p) : (RsaKeyGen.bitLength p + 7) / 8 = byteLength p := by
  have : (p - 1).log2 = p.log2 := by
    have lo := Nat.log2_self_le (show p ≠ 0 by omega)
    have : p.log2 ≠ 0 := fun e => by have := (Nat.log2_lt (n := p) (k := 1) (by omega)).1 (by omega); omega
    have := Nat.two_pow_mod_two_eq_zero.2 (Nat.pos_of_ne_zero this)
    have := @Nat.lt_log2_self p
    exact (Nat.log2_eq_iff (by omega)).2 (by omega)
  rw [RsaKeyGen.bitLength, if_no (by omega), byteLength, Sec1.clog2, if_no (by omega), this]; rfl

variable {D : FFC}

/-! ## 5.5 and D -/

/-- Domain parameters as theirs, for a method of validation. -/
def parameters {D : FFC} : D.Method → Ffdh.Parameters
  | .partially _ => ⟨D.p, D.g.val, none⟩
  | .fully => ⟨D.p, D.g.val, some D.q⟩

abbrev full (D : FFC) := parameters (D := D) .fully

private theorem pow (a : GF D.p) (e : ℕ) : Rsa.powMod a.val e D.p = (a ^ e).val :=
  (Rfc8017.powMod ..).trans (GF.val_pow ..).symm

/-- All parameters. Theirs recognizes the approved safe-prime groups and no others. -/
theorem safeStrength (m : D.Method) : (Ffdh.vettedExponentBits (parameters m)).isSome = D.safeStrength.isSome := by
  have known : ∀ r ∈ safePrimes, (Ffdh.vettedExponentBits ⟨r.1, 2 % r.1, none⟩).isSome ∧
      (Ffdh.vettedExponentBits ⟨r.1, 2 % r.1, some ((r.1 - 1) / 2)⟩).isSome := by decide +kernel
  have listed : ∀ G ∈ Rfc7919.groups, (safePrimes.lookup G.p.toNat).isSome ∧ ∀ r ∈ Rfc3526.estimates,
      r.1.bits = G.b → (safePrimes.lookup r.1.prime.toNat).isSome := by decide +kernel
  have safe (h : D.safeStrength.isSome) : (Ffdh.vettedExponentBits (parameters m)).isSome := by
    obtain ⟨s, e⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨q, g, r⟩ := FFC.safeStrength_eq_some e
    cases m <;> simp only [parameters, q, g]
    exacts [(known _ r).1, (known _ r).2]
  refine Bool.eq_iff_iff.2 ⟨fun h => ?_, safe⟩
  cases m with | partially a => exact a | fully => ?_
  obtain ⟨N, e⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨⟨g, q⟩, G, m, -, p⟩ := (Rfc7919.vettedExponentBits ..).1 e
  have two : D.g = 2 := GF.ext (g.trans (Nat.mod_eq_of_lt (g ▸ D.g.val_lt)).symm)
  rw [FFC.safeStrength, if_yes ⟨q _ rfl, two⟩]
  obtain p | ⟨r, n, b, p⟩ := p <;> rw [show D.p = _ from p]
  exacts [(listed G m).1, (listed G m).2 r n b]

/-! ## 5.6.2 Assurances -/

/-- 5.6.2.3.1, 5.6.2.3.2: all parameters and all numbers. -/
theorem validate (m : D.Method) (y : ℕ) :
    m.validate y = if Ffdh.publicValid ⟨parameters m, y⟩ then some (.ofNat D.p y) else none := by
  by_cases h : 2 ≤ y ∧ y ≤ D.p - 2
  · have e : (GF.ofNat D.p y).val = y := Nat.mod_eq_of_lt (by omega)
    have one : (1 : GF D.p).val = 1 := Nat.mod_eq_of_lt (show 1 < D.p by omega)
    have : Rsa.powMod y D.q D.p = 1 ↔ 1 = GF.ofNat D.p y ^ D.q := by
      rw [← e, pow, e, ← one]; exact ⟨fun e => (GF.ext e).symm, fun e => e ▸ rfl⟩
    cases m <;> simp [FFC.Method.validate, FFC.partialValidation, FFC.fullValidation, Ffdh.publicValid, parameters,
      guard, h, this, show 1 < y by omega, show y < D.p - 1 by omega]
    split <;> rfl
  · rw [if_no (by
      simp only [Ffdh.publicValid, Bool.and_eq_true, decide_eq_true_eq]; cases m <;> simp only [parameters] <;> omega)]
    cases m <;> simp only [FFC.Method.validate, FFC.partialValidation, FFC.fullValidation, guard, h] <;> rfl

/-- 5.5.1.1, 5.5.2: all parameters. Theirs bounds the length of `p` and tests neither number for primality. -/
theorem parametersValid_iff : Ffdh.parametersValid (full D) ∧ D.p.Prime ∧ D.q.Prime ↔
    D.Valid ∧ 512 ≤ len D.p ∧ len D.p ≤ 8192 := by
  simp only [Ffdh.parametersValid, parameters, bitLength, pow, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨a, b⟩, -⟩, g⟩, _⟩, ⟨⟨⟨⟨q, -⟩, -⟩, -⟩, e⟩⟩, hp, hq⟩
    have : GF.OddPrime D.p := ⟨hp, by omega⟩
    have := Fact.mk hq
    have one : (1 : GF D.p).val = 1 := Nat.mod_eq_of_lt (show 1 < D.p by omega)
    exact ⟨⟨hq, q, orderOf_eq_prime (GF.ext (e.trans one.symm)) fun n => by rw [n, one] at g; omega⟩, a, b⟩
  · rintro ⟨v, a, b⟩
    have g := (validate .fully D.g.val).symm.trans (FFC.fullValidation_eq_some_iff.2 ⟨rfl, v.order⟩)
    have g := (Option.ite_none_right_eq_some.1 g).1
    simp only [Ffdh.publicValid, Bool.and_eq_true, decide_eq_true_eq] at g
    simp only [parameters, pow, beq_iff_eq] at g
    have := v.two_lt; have := v.prime.eq_two_or_odd; have := v.field.prime.eq_two_or_odd
    have := Nat.le_of_dvd (by omega) v.dvd
    have := Nat.mod_eq_zero_of_dvd v.dvd
    exact ⟨by omega, v.field.prime, v.prime⟩

private theorem strength_cases {s} (h : D.strength = some s) :
    D.safeStrength = some s ∨ D.safeStrength = none ∧ len D.p = 2048 ∧ D.fips186Inputs (len D.q) s := by
  simp only [FFC.strength, Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_eq_some_iff] at h
  refine h.imp_right fun ⟨n, e⟩ => ⟨n, ?_⟩
  simp only [FFC.fips186Inputs, e]
  simp only [FFC.fips186Strength, FB, FC, List.find?_cons] at e
  grind

/-- All valid parameters of the two approved classes pass. The safe-prime groups are valid by
`FFC.valid_of_approved`. -/
theorem parametersValid [v : D.Valid] {s} (h : D.strength = some s) (m : D.Method) :
    Ffdh.parametersValid (parameters m) := by
  have sizes : ∀ r ∈ safePrimes, 512 ≤ RsaKeyGen.bitLength r.1 ∧ RsaKeyGen.bitLength r.1 ≤ 8192 := by decide +kernel
  have : Ffdh.parametersValid (full D) := (parametersValid_iff.2 ⟨v, by
    obtain e | ⟨-, e, -⟩ := strength_cases h
    exacts [bitLength D.p ▸ sizes _ (FFC.safeStrength_eq_some e).2.2, by omega]⟩).1
  cases m <;> simp_all [Ffdh.parametersValid, parameters]

/-- 5.6.2.1.2: all parameters and all numbers. Theirs does not know `N`. -/
theorem privateValid (N x : ℕ) : Ffdh.privateValid (full D) x = D.fips186PrivateKey x ∧
    (Ffdh.privateValid (full D) x && x < 2 ^ N) = D.safePrivateKey N x := by
  constructor <;> rw [Bool.eq_iff_iff] <;>
    simp [Ffdh.privateValid, parameters, FFC.fips186PrivateKey, FFC.safePrivateKey] <;> omega

/-- 5.6.2.1.2 to 5.6.2.1.4: all parameters and all pairs of numbers, here and in the next. -/
theorem privateFrom (y x : ℕ) : Ffdh.privateFrom (full D) y x =
    if Ffdh.parametersValid (full D) ∧ (D.fullValidation y).isSome ∧ D.fips186PrivateKey x ∧ D.consistent x y then
      some ⟨⟨full D, y⟩, x⟩ else none := by
  rw [Ffdh.privateFrom, Ffdh.publicFrom, show D.fullValidation y = _ from validate .fully y, (privateValid 0 x).1]
  cases Ffdh.parametersValid _ <;> cases Ffdh.publicValid _ <;> simp [parameters, pow, FFC.consistent]

theorem privateStatus (y x : ℕ) : Ffdh.privateStatus (full D) y x = if ¬D.fips186PrivateKey x then 2 else
    if Ffdh.parametersValid (full D) ∧ (D.fullValidation y).isSome ∧ D.consistent x y then 1 else 0 := by
  rw [Ffdh.privateStatus, privateFrom, (privateValid 0 x).1]
  cases D.fips186PrivateKey x <;> simp

/-! ## 5.6.1.1 Key-pair generation -/

/-- 5.6.1.1.1, 5.6.1.1.2: on approved parameters, both of their lengths are among the values of `N`. -/
theorem inputs {s} (h : D.strength = some s) (m : D.Method) :
    ∀ N ∈ [len D.q, Ffdh.generationScalarBits (parameters m)], D.safeInputs N s ∨ D.fips186Inputs N s := by
  have known : ∀ r ∈ safePrimes, 2 * r.2 ≤ RsaKeyGen.bitLength ((r.1 - 1) / 2) ∧ ∀ q ∈ [none, some ((r.1 - 1) / 2)],
      2 * r.2 ≤ Ffdh.generationScalarBits ⟨r.1, 2 % r.1, q⟩ ∧
        Ffdh.generationScalarBits ⟨r.1, 2 % r.1, q⟩ ≤ RsaKeyGen.bitLength ((r.1 - 1) / 2) := by decide +kernel
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  obtain e | ⟨e, -, i⟩ := strength_cases h
  · obtain ⟨q, g, r⟩ := FFC.safeStrength_eq_some e
    have := known _ r
    simp only [← q, bitLength, List.forall_mem_cons] at this
    cases m <;> simp [FFC.safeInputs, e, parameters, g, show (2 : GF D.p).val = 2 % D.p from rfl, this]
  · have := safeStrength m
    cases m with | partially a => simp [e] at a | fully => ?_
    rw [e, Option.isSome_none, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at this
    rw [Ffdh.generationScalarBits, this]
    exact ⟨.inr i, .inr (bitLength D.q ▸ i)⟩

private theorem keyStatus_one [v : D.Valid] {s} (h : D.strength = some s) (m : D.Method) (x : Interval D.q) :
    Ffdh.keyStatus (parameters m) x = 1 := by
  have y := (validate m _).symm.trans (m.validate_matches (k := ⟨x, D.g ^ x.val⟩) rfl)
  have y := (Option.ite_none_right_eq_some.1 y).1
  have p := parametersValid h m
  have := Nat.le_of_dvd (by have := v.field.two_lt; omega) v.dvd
  have := x.2
  have : Ffdh.privateValid (parameters m) x := by
    simp only [Ffdh.privateValid, Bool.and_eq_true, decide_eq_true_eq]
    cases m <;> simp only [parameters, Option.getD] <;> omega
  cases m <;> simp only [parameters] at * <;> simp [Ffdh.keyStatus, Ffdh.privateFrom, Ffdh.publicFrom, pow, *]

/-- The strings for 5.6.1.1.4 from their random bytes. Their candidate is the number in the next `l` bytes modulo
`2 ^ N`, and the string holds the candidate less one, again modulo `2 ^ N`. -/
def returned (N l : ℕ) (rand : Bytes) (i : ℕ) : Returned N :=
  let r := rand.drop (l * i)
  if r.length < l then none else
    some (binary ((natOfBytesBE (r.take l) + (2 ^ N - 1)) % 2 ^ N) N (Nat.mod_lt _ (Nat.two_pow_pos N)))

/-- Every string occurs, if `l` bytes have `N` bits. -/
theorem returned_surjective {N l : ℕ} (h : N ≤ 8 * l) (b : Vector Bool N) :
    ∃ r : Vector Byte l, returned N l r 0 = some b := by
  have lt := bitStringToInteger_lt b
  obtain ⟨r, e⟩ : ∃ r : Vector Byte l, natOfBytesBE r = (bitStringToInteger b + 1) % 2 ^ N :=
    ⟨_, Sec1.octetsToInteger_integerToOctets _ _ ((Nat.mod_lt _ (by omega)).trans_le (Nat.pow_le_pow_right two_pos h))⟩
  have c : (natOfBytesBE (r.toList.take l) + (2 ^ N - 1)) % 2 ^ N = int b := by
    rw [List.take_of_length_le (by simp), e, Nat.mod_add_mod, show _ + 1 + _ = bitStringToInteger b + 2 ^ N by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt lt, bitStringToInteger_eq, int]
  refine ⟨r, (if_no (by simp) ..).trans (congrArg some (Vector.toList_inj.1 ?_))⟩
  simp only [Nat.mul_zero, List.drop_zero, c]
  obtain ⟨⟨b⟩, rfl⟩ := b
  exact binary_int b

/-- A lack of random bytes is the ERROR indication, and a spent bound is no result. -/
def result (r : Ffdh.KeySearchResult) : IfEnds (Option (ℕ × ℕ)) :=
  match r.outcome with
  | .accepted x y => some (some (x, y))
  | .entropy _ => some none
  | .exhausted => none

def numbers (r : Option D.KeyPair) : Option (ℕ × ℕ) := r.map fun k => (k.x, k.y.val)

private def turn (D : FFC) (N l : ℕ) (r : Bytes) (again : IfEnds (Option (ℕ × ℕ))) : IfEnds (Option (ℕ × ℕ)) :=
  if r.length < l then some none else
  let x := Rsa.os2ip (r.take l) % 2 ^ N
  if 1 ≤ x ∧ x < D.q then some (some (x, (D.g ^ x).val)) else again

/-- The body of our loop. -/
private def body (D : FFC) {N : ℕ} (h : 2 ≤ min (2 ^ N) D.q) (b : Returned N) (again : IfEnds (Option D.KeyPair)) :
    IfEnds (Option D.KeyPair) :=
  match b with
  | none => some none
  | some b =>
    if _ : bitStringToInteger b > min (2 ^ N) D.q - 2 then again else
    some (some ⟨⟨bitStringToInteger b + 1, by omega⟩, D.g ^ (bitStringToInteger b + 1)⟩)

private theorem pass {N} (h) (l rand i again) : (body D h (returned N l rand i) again).map numbers =
    turn D N l (rand.drop (l * i)) (again.map numbers) := by
  simp only [returned, turn, Rfc8017.os2ip, Rfc8017.OS2IP]
  split; · rfl
  have lt := Nat.mod_lt (natOfBytesBE ((rand.drop (l * i)).take l)) (Nat.two_pow_pos N)
  rw [body, apply_dite (Option.map numbers)]
  simp only [Option.map_some, numbers, dite_eq_ite, bitStringToInteger_binary, ← Nat.mod_add_mod (natOfBytesBE _)]
  generalize natOfBytesBE _ % _ = x at *
  obtain _ | x := x
  · rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega), if_yes (by omega), if_no (by omega)]
  · rw [show x + 1 + (2 ^ N - 1) = x + 2 ^ N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), ← ite_not]
    exact if_congr (by omega) rfl rfl

private theorem limit {N l} {S : ℕ → Bytes → IfEnds (Option (ℕ × ℕ))} (zero : ∀ r, S 0 r = none)
    (succ : ∀ n r, S (n + 1) r = turn D N l r (S n (r.drop l))) {s}
    (h : D.safeInputs N s ∨ D.fips186Inputs N s) (rand : Bytes) :
    Limit (S · rand) ((D.testingCandidates N s (returned N l rand)).map numbers) := by
  obtain ⟨a, b⟩ := D.inputs_pass h
  rw [FFC.testingCandidates, dif_no (not_not_intro a), dif_no (by omega)]
  generalize_proofs h
  have next (i) : (rand.drop (l * i)).drop l = rand.drop (l * (i + 1)) := List.drop_drop
  refine ⟨fun n y => ?_, fun y e => ?_⟩
  · suffices ∀ i, S n (rand.drop (l * i)) = some y →
      (FFC.testingCandidates.loop D N h (returned N l rand) i).map numbers = some y from this 0
    induction n with
    | zero => simp [zero]
    | succ n ih =>
      intro i
      rw [succ, next, FFC.testingCandidates.loop]
      refine fun e => (pass h ..).trans ?_
      simp only [turn] at e ⊢
      split_ifs at e ⊢
      exacts [e, e, ih _ e]
  · replace e := Option.map_eq_some_iff.1 e
    obtain ⟨r, e, rfl⟩ := e
    refine FFC.testingCandidates.loop.partial_correctness D N h (returned N l rand)
      (fun i r => ∃ t₀, ∀ t ≥ t₀, S t (rand.drop (l * i)) = some (numbers r)) ?_ 0 r e
    intro f ih i r e
    replace e := (pass h l rand i (f (i + 1))).symm.trans (congrArg (Option.map numbers) e)
    have (t₀) (h : ∀ t ≥ t₀, turn D N l (rand.drop (l * i)) (S t (rand.drop (l * (i + 1)))) = some (numbers r)) :
        ∃ t₀, ∀ t ≥ t₀, S t (rand.drop (l * i)) = some (numbers r) :=
      ⟨t₀ + 1, by rintro (_ | t) ht; exacts [by omega, by rw [succ, next, h t (by omega)]]⟩
    simp only [turn] at e this
    split_ifs at e this
    iterate 2 exact this 0 fun _ _ => e
    obtain ⟨r', e', e⟩ := Option.map_eq_some_iff.1 e
    exact (ih _ _ e').elim fun t₀ h => this t₀ (e ▸ h)

section
variable [D.Valid] {s : ℕ} (h : D.strength = some s) (l k : ℕ) (rand : Bytes)
include h

/-- All valid and approved parameters, and all numbers, below `q` if their parameters leave it out. Their status 3, a
public key that is refused, does not occur. -/
theorem keyStatus (m : D.Method) {x} (le : x < D.q ∨ m = .fully) :
    Ffdh.keyStatus (parameters m) x = if 1 ≤ x ∧ x < D.q then 1 else 2 := by
  split
  · exact keyStatus_one h m ⟨x, by omega⟩
  · refine if_yes ?_ ..
    obtain _ | rfl := le
    · simp [Ffdh.privateValid, show x = 0 by omega]
    · simp [(privateValid 0 x).1, FFC.fips186PrivateKey]; omega

/-- 5.6.1.1.4 with `N = len(q)`, for all valid and approved parameters and all random bytes. Theirs stops after a given
number `n` of candidates. -/
theorem keySearch : Limit (fun n => result (Ffdh.keySearch (full D) l ⟨k + 1, n⟩ rand))
    ((D.testingCandidates (len D.q) s (returned _ l rand)).map numbers) := by
  have zero (r) : result (Ffdh.keySearch (full D) l ⟨k + 1, 0⟩ r) = none := by rw [Ffdh.keySearch]; rfl
  refine limit (S := fun n r => result (Ffdh.keySearch (full D) l ⟨k + 1, n⟩ r)) zero (fun n r => ?_)
    (inputs h .fully _ (.head _)) rand
  rw [Ffdh.keySearch, if_no (by simp), turn, ← bitLength]
  split; · rfl
  dsimp only
  rw [keyStatus h .fully (.inr rfl)]
  change _ = if 1 ≤ Ffdh.scalarOfOctets (full D) _ ∧ Ffdh.scalarOfOctets (full D) _ < _ then _ else _
  split
  · exact congrArg (fun y => some (some (_, y))) (pow ..)
  · cases n; exacts [(zero _).symm, rfl]

/-- The same with their short exponents, where the parameters may leave `q` out. -/
theorem vettedKeySearch (m : D.Method) : Limit (fun n => result (Ffdh.vettedKeySearch (parameters m) l ⟨k + 1, n⟩ rand))
    ((D.testingCandidates (Ffdh.generationScalarBits (parameters m)) s (returned _ l rand)).map numbers) := by
  have zero (r) : result (Ffdh.vettedKeySearch (parameters m) l ⟨k + 1, 0⟩ r) = none := by
    rw [Ffdh.vettedKeySearch]; rfl
  refine limit (S := fun n r => result (Ffdh.vettedKeySearch (parameters m) l ⟨k + 1, n⟩ r)) zero (fun n r => ?_)
    (inputs h m _ (.tail _ (.head _))) rand
  have short : ∀ r ∈ safePrimes, 2 ^ Ffdh.generationScalarBits ⟨r.1, 2 % r.1, none⟩ ≤ (r.1 - 1) / 2 := by
    decide +kernel
  have le : Ffdh.vettedScalarOfOctets (parameters m) (r.take l) < D.q ∨ m = .fully := by
    cases m with | fully => exact .inr rfl | partially a => ?_
    obtain ⟨q, g, r⟩ := FFC.safeStrength_eq_some (Option.isSome_iff_exists.1 a).choose_spec
    exact .inl ((Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le (by rw [parameters, q, g]; exact short _ r))
  rw [Ffdh.vettedKeySearch, if_no (by simp), turn]
  split; · rfl
  dsimp only
  rw [keyStatus h m le]
  change _ = if 1 ≤ Ffdh.vettedScalarOfOctets _ _ ∧ Ffdh.vettedScalarOfOctets _ _ < _ then _ else _
  split
  · cases m <;> exact congrArg (fun y => some (some (_, y))) (pow ..)
  · cases n; exacts [(zero _).symm, rfl]

end

/-! ## 5.7.1.1 and 6 -/

variable (odd : D.p % 2 = 1)
include odd

/-- All parameters with an odd `p`, all private keys in range and all numbers `y`. -/
theorem exchange (m : D.Method) (x : Interval D.q) (own y : ℕ) :
    Ffdh.exchange ⟨⟨parameters m, own⟩, x⟩ ⟨parameters m, y⟩ =
      (m.validate y).bind fun y => (D.DH x y).map (·.toList) := by
  rw [validate, Ffdh.exchange]
  cases v : Ffdh.publicValid _; · simp
  have p : (parameters m).p = D.p := by cases m <;> rfl
  simp only [Ffdh.publicValid, p, Bool.and_eq_true, decide_eq_true_eq] at v
  have e : Rsa.powMod y x D.p = (GF.ofNat D.p y ^ x.val).val := by
    rw [← pow, show (GF.ofNat D.p y).val = y from Nat.mod_eq_of_lt (by omega)]
  simp [p, e, byteLength_eq odd (by omega), FFC.DH, FFC.byteString, ← i2osp, apply_ite (Option.map _)]

/-- The same. -/
theorem exchangeOp_eq (m : D.Method) (x : Interval D.q) (y : ℕ) : exchangeOp (parameters m) x y =
    (m.validate y).bind fun y => (D.DH x y).map (·.toList) := exchange odd ..

/-- The primitive alone, for all valid public keys. -/
theorem DH (m : D.Method) (x : Interval D.q) {y : GF D.p} (h : D.fullValidation y.val = some y) :
    exchangeOp (parameters m) x y.val = (D.DH x y).map (·.toList) := by
  have v := (Option.ite_none_right_eq_some.1 ((validate .fully _).symm.trans h)).1
  rw [exchangeOp_eq odd, validate, GF.ofNat_val,
    if_yes (by cases m; exacts [(Bool.and_true _).trans (Bool.and_eq_true_iff.1 v).1, v])]
  rfl

omit odd in
/-- Theirs also takes private keys out of range. With `q`, the value depends on the residue only. -/
theorem exchangeOp_mod (x y : ℕ) : exchangeOp (full D) x y = exchangeOp (full D) (x % D.q) y := by
  simp only [exchangeOp, Ffdh.exchange]
  cases v : Ffdh.publicValid _; · simp
  simp only [Ffdh.publicValid, parameters, Rfc8017.powMod, Bool.and_eq_true, beq_iff_eq] at v
  have : y ^ x % D.p = y ^ (x % D.q) % D.p := by
    conv_lhs => rw [← Nat.div_add_mod x D.q, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod, v.2]
    simp
  simp only [parameters, Rfc8017.powMod, this]

omit odd in
/-- Theirs refuses two keys with different parameters, which the types exclude here. -/
theorem exchange_ne {k : Ffdh.PrivateKey} {peer : Ffdh.PublicKey} (h : k.publicKey.params ≠ peer.params) :
    Ffdh.exchange k peer = none := if_yes (by simp [h]) ..

/-! The schemes are their operation followed by the key derivation, for all own keys, all numbers `t` that are
received and all valid static keys `y` of the other party. -/

variable {L : ℕ} (KDM : KeyDerivation L) (m : D.Method) (x : Interval D.q) (e : D.KeyPair) (t : ℕ)
  {y : GF D.p} (h : D.fullValidation y.val = some y)

/-- 6.1.2.1, and party V of 6.2.2.1. -/
theorem dhEphem_eq : dhEphem KDM D m e (some t) = (exchangeOp (parameters m) e.x t).bind KDM ∧
    dhOneFlow.V KDM D m x (some t) = (exchangeOp (parameters m) x t).bind KDM := by
  simp [dhEphem, dhOneFlow.V, exchangeOp_eq odd, Option.bind_assoc, Option.bind_map]

include h

/-- Party U of 6.2.2.1, and 6.3.1. -/
theorem dhStatic_eq (KDM' : Bits → KeyDerivation L) (Nonce : Bits) :
    dhOneFlow.U KDM D y e = (exchangeOp (parameters m) e.x y.val).bind KDM ∧
    dhStatic.U KDM' D x y Nonce = (exchangeOp (parameters m) x y.val).bind (KDM' Nonce) ∧
    dhStatic.V KDM' D x y (some Nonce) = (exchangeOp (parameters m) x y.val).bind (KDM' Nonce) := by
  simp [dhOneFlow.U, dhStatic.U, dhStatic.V, DH odd m _ h, Option.bind_map]

/-- 6.1.1.1 and 6.2.1.1. -/
theorem dhHybrid_eq :
    let Z := exchangeOp (parameters m)
    dhHybrid1 KDM D m x y e (some t) = (do KDM ((← Z e.x t) ++ (← Z x y.val))) ∧
    dhHybridOneFlow.U KDM D x y e = (do KDM ((← Z e.x y.val) ++ (← Z x y.val))) ∧
    dhHybridOneFlow.V KDM D m x y (some t) = (do KDM ((← Z x t) ++ (← Z x y.val))) := by
  simp only [dhHybrid1, dhHybridOneFlow.U, dhHybridOneFlow.V, DH odd m _ h]
  simp only [exchangeOp_eq odd, Option.bind_eq_bind, Option.bind_some]
  cases D.DH x y <;> cases m.validate t <;> simp [Option.bind_map]

end Agree.Sp80056a
