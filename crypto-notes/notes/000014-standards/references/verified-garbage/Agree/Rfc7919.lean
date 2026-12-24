import Agree.Rfc3526
import Agree.Rfc8017.Primitives
import Standards.Rfc7919
import VerifiedGarbage.Spec.Ffdh.VettedKeyGeneration

/-! RFC 7919. Theirs has the groups and the checks on numbers, and no negotiation. Their parameters `⟨p, g, none⟩`
have no group size. -/
namespace Agree.Rfc7919
open Standards Standards.Rfc7919 VG.Spec
set_option exponentiation.threshold 1023

/-! ## A Supported groups registry -/

theorem primes : Ffdh.ffdhe2048Prime = ffdhe2048.p.toNat ∧ Ffdh.ffdhe3072Prime = ffdhe3072.p.toNat ∧
    Ffdh.ffdhe4096Prime = ffdhe4096.p.toNat ∧ Ffdh.ffdhe6144Prime = ffdhe6144.p.toNat ∧
    Ffdh.ffdhe8192Prime = ffdhe8192.p.toNat := by decide +kernel

/-- A group as their parameters, with or without its size. -/
def parameters (G : Group) (size : Bool) : Ffdh.Parameters := ⟨G.p.toNat, G.g, if size then some G.q.toNat else none⟩

/-- The five groups. -/
theorem least : ∀ G ∈ groups, ∀ size, Ffdh.vettedExponentBits (parameters G size) = some G.least ∧
    Ffdh.generationScalarBits (parameters G size) = G.least := by decide +kernel

/-- All parameters. Theirs recognizes the five groups and those of RFC 3526 of the same sizes, and no others. -/
theorem vettedExponentBits (a : Ffdh.Parameters) (N : ℕ) : Ffdh.vettedExponentBits a = some N ↔
    (a.g = 2 ∧ ∀ q ∈ a.q, q = (a.p - 1) / 2) ∧ ∃ G ∈ groups, N = G.least ∧
      (a.p = G.p.toNat ∨ ∃ r ∈ Rfc3526.estimates, r.1.bits = G.b ∧ a.p = r.1.prime.toNat) := by
  obtain ⟨p, g, q⟩ := a
  dsimp only
  have first : Ffdh.vettedExponentBits ⟨p, g, q⟩ =
      if g = 2 ∧ ∀ n ∈ q, n = (p - 1) / 2 then Ffdh.vettedExponentBits ⟨p, 2, none⟩ else none := by
    by_cases g = 2 <;> cases q <;> simp [Ffdh.vettedExponentBits, *]
  have known : ∀ G ∈ groups, Ffdh.vettedExponentBits ⟨G.p.toNat, 2, none⟩ = some G.least ∧ ∀ r ∈ Rfc3526.estimates,
      r.1.bits = G.b → Ffdh.vettedExponentBits ⟨r.1.prime.toNat, 2, none⟩ = some G.least := by decide +kernel
  rw [first, Option.ite_none_right_eq_some]
  refine and_congr_right fun _ => ⟨fun e => ?_, ?_⟩
  · simp only [Ffdh.vettedExponentBits, Bool.or_eq_true, beq_iff_eq] at e
    split_ifs at e with _ h h h h h <;> cases e <;> rcases h with rfl | rfl <;> decide +kernel
  · rintro ⟨G, m, rfl, rfl | ⟨r, n, b, rfl⟩⟩
    exacts [(known G m).1, (known G m).2 r n b]

/-! ## 3 Client behavior and 5.1 -/

/-- All numbers. Their checks on parameters ask for 512 bits. -/
theorem sizes (p : ℕ) : allowedSize p = decide (768 ≤ RsaKeyGen.bitLength p) ∧
    advisedSize p = decide (1024 ≤ RsaKeyGen.bitLength p) := by
  have (k : ℕ) : ¬p < 2 ^ (k + 1 - 1) ↔ k + 1 ≤ RsaKeyGen.bitLength p := by
    rw [RsaKeyGen.bitLength]; split
    · simp [*]
    · rw [← Nat.log2_lt ‹_›]; omega
  exact ⟨decide_eq_decide.2 (this 767), decide_eq_decide.2 (this 1023)⟩

/-- All numbers. With a group size, theirs also checks the order. -/
theorem validate_eq (p g Y : ℕ) (q : Option ℕ) :
    Ffdh.publicValid ⟨⟨p, g, q⟩, Y⟩ = (validate p Y && q.all (Y ^ · % p = 1)) := by
  cases q <;> simp [Ffdh.publicValid, validate, Rfc8017.powMod, beq_eq_decide]

/-- All policies, all offers among the five groups, and all public values in an offered group. -/
theorem client_eq {offered : List Group} (h : offered ⊆ groups) {G} (m : G ∈ offered) (policy) (Y : ℕ) :
    client offered true policy G.p.toNat G.g Y =
      if (Ffdh.publicFrom (parameters G false) Y).isSome then .continue else .handshake_failure := by
  have valid : ∀ G ∈ groups, Ffdh.parametersValid (parameters G false) := by decide +kernel
  have any : offered.any fun G' => G'.p.toNat = G.p.toNat ∧ G'.g = G.g := List.any_eq_true.2 ⟨G, m, by simp⟩
  have : Ffdh.publicValid ⟨parameters G false, Y⟩ = validate G.p.toNat Y := (validate_eq ..).trans (Bool.and_true _)
  simp only [client, any, Ffdh.publicFrom, valid G (h m), this]
  cases validate .. <;> rfl

/-! ## 5.2 Exponents -/

/-- All numbers. Theirs also takes the exponent 1. -/
theorem traditional_eq (p g x : ℕ) : traditional p x = (Ffdh.privateValid ⟨p, g, none⟩ x && x != 1) := by
  rw [Bool.eq_iff_iff]; simp [traditional, Ffdh.privateValid]; omega

/-- The five groups and all strings. Their candidates have at most `G.least` bits, and are short exponents if the
first of these is 1. -/
theorem short_eq {G} (m : G ∈ groups) (size) (r : Bytes) :
    short G G.least (Ffdh.vettedScalarOfOctets (parameters G size) r) = (natOfBytesBE r).testBit (G.least - 1) := by
  have pos : ∀ G ∈ groups, G.least = G.least - 1 + 1 := by decide
  have lt := Nat.mod_lt (natOfBytesBE r) (Nat.two_pow_pos G.least)
  rw [Ffdh.vettedScalarOfOctets, (least G m size).2, Rfc8017.os2ip, Rfc8017.OS2IP, short, Bool.eq_iff_iff,
    decide_eq_true_iff, and_iff_left lt]
  obtain ⟨n, e⟩ : ∃ n, G.least = n + 1 := ⟨_, pos G m⟩
  rw [e] at lt ⊢
  rw [show Nat.testBit _ _ = (natOfBytesBE r % 2 ^ (n + 1)).testBit n by simp [Nat.testBit_mod_two_pow]]
  exact ⟨fun h => Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt h lt, Nat.ge_two_pow_of_testBit⟩

end Agree.Rfc7919
