import Standards.Rfc7919
import Theorems.Rfc7919Second

/-! The two texts of RFC 7919 define the same groups and checks. -/
namespace Standards.Rfc7919Second.Agree
set_option exponentiation.threshold 1023
set_option synthInstance.maxSize 1024

def numbers (G : Group) := (G.value, G.b, G.p, g, G.q, G.strength, G.exponentBits)
def numbers' (G : Rfc7919.Group) := (G.value, G.b, G.p.toNat, G.g, G.q.toNat, G.strength, G.least)

/-- The computed primes are the printed ones. -/
theorem groups : groups.map numbers = Rfc7919.groups.map numbers' := by decide +kernel

theorem named (c : Codepoint) : (named c).map numbers = (Rfc7919.named c.toNat).map numbers' := by
  have := congrArg (List.find? (·.1 = c.toNat)) groups
  rwa [List.find?_map, List.find?_map] at this

theorem isFFDHE (c : Codepoint) : isFFDHE c = Rfc7919.isFFDHE c.toNat := by
  rw [Bool.eq_iff_iff, isFFDHE_iff, Rfc7919.isFFDHE, decide_eq_true_eq]

theorem isPrivateUse (c : Codepoint) : isPrivateUse c = Rfc7919.isPrivateUse c.toNat := by
  simp [Rfc7919Second.isPrivateUse, Rfc7919.isPrivateUse, BitVec.le_def]

theorem inRange (p Y : ℕ) : InRange p Y ↔ Rfc7919.validate p Y := by simp [InRange, Rfc7919.validate]; omega

theorem traditional (p x : ℕ) : Traditional p x ↔ Rfc7919.traditional p x := by
  simp [Traditional, Rfc7919.traditional]; omega

/-- The range of the example has one number more than the integers of `m + 1` bits. -/
theorem short (G : Rfc7919.Group) (m x : ℕ) (h) : Short m x ↔ Rfc7919.short G (m + 1) x h ∨ x = 2 ^ (m + 1) := by
  simp [Short, Rfc7919.short, pow_succ]; omega

theorem sizes (p : ℕ) : (Shorter p 767 ↔ ¬Rfc7919.allowedSize p) ∧ (Shorter p 1023 ↔ ¬Rfc7919.advisedSize p) := by
  simp [Shorter, Rfc7919.allowedSize, Rfc7919.advisedSize]

def outcome : Option Ending → Rfc7919.Outcome
  | none => .continue
  | some .unnamed => .terminate
  | some .insufficient_security => .insufficient_security
  | some .handshake_failure => .handshake_failure

/-- Any test becomes a policy by refusing short groups first. -/
def policy (f : ℕ → ℕ → Bool) : Policy := ⟨fun p g => Rfc7919.allowedSize p && f p g, fun p _ h => by simp [(sizes p).1.1 h]⟩

theorem policy_accepts (P : Policy) : (policy P.accepts).accepts = P.accepts := by
  ext p g
  by_cases h : Shorter p 767 <;> simp_all [policy, P.must, (sizes p).1]

theorem client {o : List Group} {o' : List Rfc7919.Group} (h : o.map numbers = o'.map numbers') (f m) :
    outcome (client o (policy f) m) = Rfc7919.client o' (m.signature ≠ some false) f m.dh_p m.dh_g m.dh_Ys := by
  have : (o.any fun G => G.p = m.dh_p ∧ g = m.dh_g) = o'.any fun G => G.p.toNat = m.dh_p ∧ G.g = m.dh_g := by
    have := congrArg (List.any · fun r => r.2.2.1 = m.dh_p ∧ r.2.2.2.1 = m.dh_g) h
    rwa [List.any_map, List.any_map] at this
  unfold Rfc7919Second.client Rfc7919.client
  rw [this]
  simp only [inRange, policy, not_or, Bool.and_eq_true, decide_eq_true_eq, ne_eq, not_not]
  split_ifs <;> rfl

theorem server (p Y : ℕ) : outcome (server p Y) = Rfc7919.onClientKeyExchange p Y := by
  simp only [Rfc7919Second.server, Rfc7919.onClientKeyExchange, inRange, ite_not]
  split <;> rfl

/-- With cipher suites of both kinds on offer, the group is the first that the server supports. -/
theorem preferred {Suite : Type} (ffdhe : Suite → Bool) {suites} (both : ∀ b, ∃ s ∈ suites, ffdhe s = b) (f : ℕ → Bool)
    (l : List Codepoint) : (preferred (f ·.toNat) l).map (·.toNat) =
      (Rfc7919.preferred ffdhe suites (l.map (·.toNat)) f).map (·.2) := by
  unfold Rfc7919Second.preferred Rfc7919.preferred
  induction l with
  | nil => rfl
  | cons c l ih =>
    obtain ⟨s, e⟩ := Option.isSome_iff_exists.1 (List.find?_isSome (p := (ffdhe · = Rfc7919.isFFDHE c.toNat)).2
      (by simpa using both _))
    cases h : f c.toNat <;> simp_all

variable {Suite : Type} [DecidableEq Suite] (S : Server Suite) (h : ClientHello Suite) (s : Suite) (hs : S.ffdhe s)
include hs

def extension : List ℕ := h.groups.toList.flatten.map (·.toNat)

omit hs [DecidableEq Suite] in
theorem any_extension : (extension h).any Rfc7919.isFFDHE ↔ h.offered ≠ [] := by
  simp [extension, ClientHello.offered, ← isFFDHE, -List.filter_flatten, -List.map_flatten, -List.any_flatten]
  tauto

omit hs [DecidableEq Suite] in
theorem refuse (f : ℕ → Bool) (hf : ∀ c, S.group c = f c.toNat) (e) : S.May h (.refuse e) ↔
    Rfc7919.onClientHello (extension h) f (h.suites.any fun s => !S.ffdhe s && S.suite s) = .continue ∨
      e = .insufficient_security := by
  have : ((extension h).any fun c => Rfc7919.isFFDHE c ∧ f c) ↔ ∃ c ∈ h.offered, S.group c := by
    simp [extension, ClientHello.offered, ← isFFDHE, hf, and_assoc, -List.filter_flatten, -List.map_flatten, -List.any_flatten]
  simp only [Rfc7919.onClientHello, Server.May, any_extension, this]
  split_ifs <;> simp_all
  grind

theorem selectable_custom : Rfc7919.selectable (extension h) (s ∈ h.suites) none ↔ S.May h (.custom s) := by
  simp only [Rfc7919.selectable, Server.May, hs, any_extension, Option.any_none, decide_eq_true_eq]
  tauto

theorem selectable_named {G : Rfc7919.Group} {c : Codepoint} (e : G.value = c.toNat) (hc : Rfc7919Second.isFFDHE c ∧ S.group c) :
    Rfc7919.selectable (extension h) (s ∈ h.suites) (some G) ↔ S.May h (.named s c) ∨ S.May h (.custom s) := by
  have : G.value ∈ extension h ↔ c ∈ h.offered := by
    simp [extension, ClientHello.offered, e, hc, BitVec.toNat_inj, -List.filter_flatten, -List.map_flatten]
  simp only [Rfc7919.selectable, Server.May, hs, hc, any_extension, Option.any_some, decide_eq_true_eq, this]
  tauto

end Standards.Rfc7919Second.Agree
