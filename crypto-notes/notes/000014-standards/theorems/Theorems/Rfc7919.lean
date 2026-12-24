import Theorems.Field
import Theorems.Rfc3526.Constants
import Theorems.Rfc3526.SafePrime
import Theorems.Rfc7919.Negotiation
import Theorems.Rfc7919.ffdhe2048
import Theorems.Rfc7919.ffdhe3072
import Theorems.Rfc7919.ffdhe4096
import Theorems.Rfc7919.ffdhe6144
import Theorems.Rfc7919.ffdhe8192

/-! Each modulus is the value of its formula in e. It is a safe prime, and 2 generates the subgroup of order q. -/
namespace Standards.Rfc7919
open Real

/-- A.1. -/
theorem ffdhe2048.formula :
    (ffdhe2048.p.toNat : ℤ) = 2 ^ 2048 - 2 ^ 1984 + (⌊2 ^ 1918 * exp 1⌋ + 560316) * 2 ^ 64 - 1 := by
  rw [Constants.floor_e 1918]; decide +kernel
theorem ffdhe2048.safe : SafeGroup ffdhe2048.p.toNat ffdhe2048.g :=
  safeGroup_two q_prime (by decide +kernel)

/-- A.2. -/
theorem ffdhe3072.formula :
    (ffdhe3072.p.toNat : ℤ) = 2 ^ 3072 - 2 ^ 3008 + (⌊2 ^ 2942 * exp 1⌋ + 2625351) * 2 ^ 64 - 1 := by
  rw [Constants.floor_e 2942]; decide +kernel
theorem ffdhe3072.safe : SafeGroup ffdhe3072.p.toNat ffdhe3072.g :=
  safeGroup_two q_prime (by decide +kernel)

/-- A.3. -/
theorem ffdhe4096.formula :
    (ffdhe4096.p.toNat : ℤ) = 2 ^ 4096 - 2 ^ 4032 + (⌊2 ^ 3966 * exp 1⌋ + 5736041) * 2 ^ 64 - 1 := by
  rw [Constants.floor_e 3966]; decide +kernel
theorem ffdhe4096.safe : SafeGroup ffdhe4096.p.toNat ffdhe4096.g :=
  safeGroup_two q_prime (by decide +kernel)

/-- A.4. -/
theorem ffdhe6144.formula :
    (ffdhe6144.p.toNat : ℤ) = 2 ^ 6144 - 2 ^ 6080 + (⌊2 ^ 6014 * exp 1⌋ + 15705020) * 2 ^ 64 - 1 := by
  rw [Constants.floor_e 6014]; decide +kernel
theorem ffdhe6144.safe : SafeGroup ffdhe6144.p.toNat ffdhe6144.g :=
  safeGroup_two q_prime (by decide +kernel)

/-- A.5. -/
theorem ffdhe8192.formula :
    (ffdhe8192.p.toNat : ℤ) = 2 ^ 8192 - 2 ^ 8128 + (⌊2 ^ 8062 * exp 1⌋ + 10965728) * 2 ^ 64 - 1 := by
  rw [Constants.floor_e 8062]; decide +kernel
theorem ffdhe8192.safe : SafeGroup ffdhe8192.p.toNat ffdhe8192.g :=
  safeGroup_two q_prime (by decide +kernel)

/-- 2, A. -/
theorem safe : ∀ G ∈ groups, SafeGroup G.p.toNat G.g := by
  simp [groups, ffdhe2048.safe, ffdhe3072.safe, ffdhe4096.safe, ffdhe6144.safe, ffdhe8192.safe]

/-- A: the condition on new groups is that of a safe prime. -/
theorem permittedModulus_iff {p : ℕ} : PermittedModulus p ↔ SafePrime p := by
  simp only [PermittedModulus, isPrime_iff]; exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

/-- A: each modulus has the form that is given for the bit length `b`. -/
theorem derivation : ∀ G ∈ groups, ∃ X : ℤ, 0 < X ∧
    G.p.toNat = 2 ^ G.b - 2 ^ (G.b - 64) + (⌊2 ^ (G.b - 130) * exp 1⌋ + X) * 2 ^ 64 - 1 := by
  simp only [groups, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨_, by decide, ffdhe2048.formula⟩, ⟨_, by decide, ffdhe3072.formula⟩, ⟨_, by decide, ffdhe4096.formula⟩,
    ⟨_, by decide, ffdhe6144.formula⟩, ⟨_, by decide, ffdhe8192.formula⟩⟩

/-- A.1 to A.5. -/
theorem q_eq : ∀ G ∈ groups, G.q.toNat = (G.p.toNat - 1) / 2 := by decide +kernel

/-- 2: the high and low 64 bits are set to 1. -/
theorem ones : ∀ G ∈ groups, ∀ i < 64, G.p.getMsbD i ∧ G.p.getLsbD i := by decide +kernel

/-- 5.1: modulo a prime, the check refuses 0 and the subgroup {1, -1}, and no other residue. -/
theorem validate_iff {p Y : ℕ} (h : p.Prime) (hY : Y < p) : validate p Y ↔ (Y : ZMod p) ≠ 0 ∧ (Y : ZMod p) ^ 2 ≠ 1 := by
  have := Fact.mk h
  have := h.two_le
  have e {Z : ℕ} (hZ : Z < p) : (Y : ZMod p) = Z ↔ Y = Z := by
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hY, Nat.mod_eq_of_lt hZ]
  have e0 := e (Z := 0) (by omega); have e1 := e (Z := 1) (by omega); have e2 := e (Z := p - 1) (by omega)
  rw [Nat.cast_pred h.pos, ZMod.natCast_self, zero_sub] at e2
  push_cast at e0 e1
  rw [validate, decide_eq_true_eq, Ne, Ne, sq_eq_one_iff, e0, e1, e2]
  omega

/-- 5, 5.1: modulo a safe prime, what the check accepts has order (p - 1) / 2 or p - 1. -/
theorem orderOf_of_validate {p Y : ℕ} (h : SafePrime p) (hY : validate p Y) :
    orderOf (Y : ZMod p) = (p - 1) / 2 ∨ orderOf (Y : ZMod p) = p - 1 :=
  have := (validate_iff h.prime (by simp [validate] at hY; omega)).1 hY
  h.orderOf_eq this.1 this.2

end Standards.Rfc7919
