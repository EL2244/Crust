import Standards.Field

/-!
# RFC 7919, Negotiated Finite Field Diffie-Hellman Ephemeral Parameters for TLS (August 2016), second text

Each prime is computed from the derivation of Appendix A, which therefore comes first, and the printed hexadecimal
values serve as test vectors. The digits of e come from `e = 1 / 0! + 1 / 1! + 1 / 2! + …`. The rules for clients and
servers are relations that say which conduct the requirements at the level MUST leave open.
`Theorems/Rfc7919Second` states the formulas with the real number e.
-/
namespace Standards.Rfc7919Second

/-! ## Appendix A The groups -/

/-- A: `t + t / (n + 2) + t / ((n + 2) (n + 3)) + …`, each term rounded down. The terms are zero once `t` is used up. -/
def factorialSeries (t n : Nat) : Nat :=
  if t = 0 then 0 else t + factorialSeries (t / (n + 2)) (n + 1)
termination_by t
decreasing_by exact Nat.div_lt_self (by omega) (by omega)

/-- A: an approximation of `s e`. -/
def eTimes (s : Nat) : Nat := s + factorialSeries s 0

/-- A: `[2^k * e]`, from 64 more bits than are kept. -/
def floorE (k : Nat) : Nat := eTimes (2 ^ (k + 64)) / 2 ^ 64

/-- A: the number that the derivation gives for `b = k + 130` bits and the integer `X`. -/
def modulus (k X : Nat) : Nat := 2 ^ (k + 130) - 2 ^ (k + 66) + (floorE k + X) * 2 ^ 64 - 1

/-- A. -/
def SafePrime (p : Nat) : Prop := ∃ q, p = 2 * q + 1 ∧ IsPrime p ∧ IsPrime q

/-- A: `X` is the lowest positive integer that creates a safe prime. -/
def Lowest (k X : Nat) : Prop := (0 < X ∧ SafePrime (modulus k X)) ∧ ∀ Y, 0 < Y ∧ SafePrime (modulus k Y) → X ≤ Y

/-- A: the data of a section, with the estimated strength and the least length of a short exponent. -/
structure Group where
  value : Nat
  k : Nat
  X : Nat
  strength : Nat
  exponentBits : Nat
  deriving DecidableEq

def Group.b (G : Group) : Nat := G.k + 130
def Group.p (G : Group) : Nat := modulus G.k G.X
def Group.q (G : Group) : Nat := G.p / 2
def g : Nat := 2

/-- A.1. -/
def ffdhe2048 : Group := ⟨256, 1918, 560316, 103, 225⟩
/-- A.2. -/
def ffdhe3072 : Group := ⟨257, 2942, 2625351, 125, 275⟩
/-- A.3. -/
def ffdhe4096 : Group := ⟨258, 3966, 5736041, 150, 325⟩
/-- A.4. -/
def ffdhe6144 : Group := ⟨259, 6014, 15705020, 175, 375⟩
/-- A.5. -/
def ffdhe8192 : Group := ⟨260, 8062, 10965728, 192, 400⟩

/-! ## 2 and 7 Codepoints -/

/-- 2. -/
abbrev Codepoint := BitVec 16

/-- 2: the high byte is `0x01`. -/
def isFFDHE (c : Codepoint) : Bool := c >>> 8 = 0x01

/-- 7. -/
def groups : List Group := [ffdhe2048, ffdhe3072, ffdhe4096, ffdhe6144, ffdhe8192]

def named (c : Codepoint) : Option Group := groups.find? (·.value = c.toNat)

def isPrivateUse (c : Codepoint) : Bool := 508 ≤ c && c ≤ 511

/-! ## 5 Public keys and exponents -/

/-- 5.1. -/
def InRange (p Y : Nat) : Prop := 1 < Y ∧ Y + 1 < p

instance (p Y : Nat) : Decidable (InRange p Y) := inferInstanceAs (Decidable (_ ∧ _))

/-- 5.2: the traditional range of secret exponents, and that of the example for `m + 1` bits. -/
def Traditional (p x : Nat) : Prop := 2 ≤ x ∧ x + 2 ≤ p

def Short (m x : Nat) : Prop := 2 ^ m ≤ x ∧ x ≤ 2 ^ (m + 1)

/-! ## 3 and 4 Clients and servers -/

/-- 3: the fatal alerts that the text names, and an end of the connection for which it names none. -/
inductive Ending
  | insufficient_security | handshake_failure | unnamed
  deriving DecidableEq

/-- 3: the ServerKeyExchange as the client sees it. `signature` is `none` for an anonymous cipher suite, and
otherwise says whether the signature is valid. -/
structure ServerKeyExchange where
  signature : Option Bool
  (dh_p dh_g dh_Ys : Nat)

/-- 3.1: `|dh_p| < bits + 1`. -/
def Shorter (dh_p bits : Nat) : Prop := dh_p < 2 ^ bits

/-- 3.1: a policy says which custom groups `(dh_p, dh_g)` are acceptable. -/
structure Policy where
  accepts : Nat → Nat → Bool
  must : ∀ p g, Shorter p 767 → accepts p g = false

def Policy.Recommended (P : Policy) : Prop := ∀ p g, Shorter p 1023 → P.accepts p g = false

/-- 3: the client's steps, where `none` is to continue. -/
def client (offered : List Group) (P : Policy) (m : ServerKeyExchange) : Option Ending :=
  if m.signature = some false then some .unnamed
  else if ¬(offered.any (fun G => G.p = m.dh_p ∧ g = m.dh_g) ∨ P.accepts m.dh_p m.dh_g) then some .insufficient_security
  else if ¬InRange m.dh_p m.dh_Ys then some .handshake_failure
  else none

/-- 4: the cipher suites are of any type in which some are FFDHE suites. An absent extension is `none`. -/
structure ClientHello (Suite : Type) where
  suites : List Suite
  groups : Option (List Codepoint)

/-- 4: the FFDHE codepoints in the extension. -/
def ClientHello.offered {Suite : Type} (h : ClientHello Suite) : List Codepoint := h.groups.toList.flatten.filter isFFDHE

/-- 4: what a server knows and accepts. -/
structure Server (Suite : Type) where
  ffdhe : Suite → Bool
  suite : Suite → Bool
  group : Codepoint → Bool

/-- 4: a suite with a group from the registry, with a group of the server's choice or with none, or a refusal. -/
inductive Selection (Suite : Type)
  | named (s : Suite) (c : Codepoint)
  | custom (s : Suite)
  | other (s : Suite)
  | refuse (e : Ending)

/-- 4. -/
def Server.May {Suite : Type} (S : Server Suite) (h : ClientHello Suite) : Selection Suite → Prop
  | .named s c => s ∈ h.suites ∧ S.ffdhe s ∧ S.group c ∧ c ∈ h.offered
  | .custom s => s ∈ h.suites ∧ S.ffdhe s ∧ h.offered = []
  | .other s => s ∈ h.suites ∧ ¬S.ffdhe s ∧ S.suite s
  | .refuse e => h.offered ≠ [] → (∀ c ∈ h.offered, ¬S.group c) → (∀ s ∈ h.suites, ¬S.ffdhe s → ¬S.suite s) →
      e = .insufficient_security

/-- 4: the check of the ClientKeyExchange. -/
def server (dh_p dh_Yc : Nat) : Option Ending := if InRange dh_p dh_Yc then none else some .handshake_failure

/-- 6.1: the group of a server that respects the client's order. -/
def preferred (supported : Codepoint → Bool) (groups : List Codepoint) : Option Codepoint := groups.find? supported

end Standards.Rfc7919Second
