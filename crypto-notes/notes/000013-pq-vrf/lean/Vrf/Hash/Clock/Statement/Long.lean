import Vrf.Hash.Clock.Statement.Many
import Vrf.Hash.Clock.Statement.Broken
/-! # Theorem 7 with 13 chains of 1,024 values

The theorems on clocked keys hold for each shape. These are their figures for the longer chains and a three-byte counter. -/
noncomputable section
namespace Vrf.Hash.Clock
open Classical Common Quantum
/-- Eight keys for each 1,024 of 2^20 slots, in trees of height g. -/
def longs (g : Fin 14) : Shape := ⟨.long, 1024, 3, g, 13, by decide, ⟨by decide, by decide⟩, by omega, by decide⟩
namespace Long

/-- One owner, with the root in its public key. The verifier makes 7,688 hashes. -/
def One : Prop := ∀ (X Msg Pk Aux : Type) [Finite Msg] [Finite Pk] (e : Point (longs 13) (Pk × Msg) ↪ X) (other : Calls X Aux) pk,
  Off e other → let S := clocked (oracle e) (.listed other pk)
  (∀ A (q : ℕ), (∀ i, Law.Calls Sum.isLeft (A i) q) → S.forges (rom X) A ≤ (3 * q + 7690) / 2 ^ 128 + 1 / 2 ^ 229) ∧
  ∀ (A : Attacker _ _ (Two _ S.Reply) _) (q d c : ℕ), A.Caps Sum.isLeft 1 q d c → d ≤ q →
    S.forges (rom X) A.shadow ≤ 20 * (q + c + 7688) ^ 2 / 2 ^ 128 + 1 / 2 ^ 229
/-- Up to 2^36 owners under distinct salts. -/
def Crowded : Prop := ∀ (n : ℕ) (X Msg Pk Aux : Type) [Finite Msg] [Finite Pk] (e : Fin n → Point (longs 13) (Pk × Msg) ↪ X)
  (other : Calls X Aux) pk, 0 < n → n ≤ 2 ^ 36 → Salted e → (∀ u, Off (e u) other) →
  let S u := clocked (oracle (e u)) (.listed other pk)
  (∀ A (q : ℕ), (∀ i, Law.Calls Sum.isLeft (A i) q) → Crowd.forges S (rom X) A ≤ 4 * (q + 7688) / 2 ^ 128) ∧
  ∀ (A : Attacker _ _ (Two _ (Crowd.Reply S)) _) (q d c : ℕ), A.Caps Sum.isLeft 1 q d c → d ≤ q →
    Crowd.forges S (rom X) A.shadow ≤ 24 * (q + c + 7688) ^ 2 / 2 ^ 128
/-- The keys under a VRF's tree, at any height g of their own trees. -/
def Under : Prop := ∀ (g : Fin 14) (X Msg Pk Aux : Type) [Finite Msg] [Finite Pk] (e : Point (longs g) (Pk × Msg) ↪ X) (t : Top ↪ X)
  other pk, Disjoint (Set.range e) (Set.range t) → Off e other → Off t other →
  let S := clocked (oracle e) (.hung (Aux := Aux) t other pk)
  (∀ A (q : ℕ), (∀ i, Law.Calls Sum.isLeft (A i) q) → S.forges (rom X) A ≤ 4 * (q + 7688) / 2 ^ 128) ∧
  ∀ (A : Attacker _ _ (Two _ S.Reply) _) (q d c : ℕ), A.Caps Sum.isLeft 1 q d c → d ≤ q →
    S.forges (rom X) A.shadow ≤ 24 * (q + c + 7688) ^ 2 / 2 ^ 128

def Numbers : Prop := Chains.long.L = 1024 ∧ Chains.long.top = 1023 ∧ Chains.long.sum = 6649 ∧
  ∀ g, (longs g).N = 2 ^ 20 ∧ (longs g).m = 8 ∧ (longs g).tries = 2 ^ 21 ∧ (longs g).checks = 7675 + g ∧ (longs g).clash < 1 / 2 ^ 229
/-- 227 B for a signature, 435 B with its path and 467 B with a ticket. It saves 47 B under each tree. -/
def Sizes : Prop := (∀ σ : Sig (longs 13), σ.path.length = 13 → σ.bytes.length = 435) ∧ Chains.long.size = 227 ∧
  (longs 13).hungSize 32 = 467 ∧ ∀ g b, (longs g).hungSize b + 47 = (eights g).hungSize b
/-- Of the 2^130 digit strings, about one in 2,703 fits. -/
def Count : Prop := Nat.card Chains.long.Digits = 2 ^ 130 ∧
  Nat.card {d // Chains.long.Fits d} = 503570339519811284696439807844220928
/-- One counter fits with chance near 1/2,703. None of the 2^21 fits with chance below 2^-1100, while the 2^13 counters of two
bytes would all fail with chance above 2^-4.4. -/
def Fails : Prop := ∀ (s : Shape) (X Msg : Type) (e : Point s Msg ↪ X) k r t m, s.c.v = 13 → s.c.β = 10 →
  let p := (rom X).Pr ((· = none) <$> least (oracle e) k r t m)
  (s.tries = 1 → 1 - 1 / 2702 < p ∧ p < 1 - 1 / 2703) ∧ (s.tries = 2 ^ 21 → p < 2 ^ (-1100 : ℝ)) ∧ (s.tries = 2 ^ 13 → 2 ^ (-4.4 : ℝ) < p)

/-! ## Pins and controls -/
/-- The digits of a uniform digest are uniform, for all chains. With 8 bits they are its first 16 bytes. With 10 bits, the
digest whose byte j is 7j + 3 has the digits of ref.py. -/
def Reads : Prop := (∀ c : Chains, (unif Node).map c.read = unif c.Digits) ∧
  (∀ x, Chains.bytes.read x = cut 16 x) ∧ Chains.bytes.L = 256 ∧ Chains.bytes.top = 255 ∧ Chains.bytes.sum = 2040 ∧
  (List.ofFn fun i => (Chains.long.read (fun j => .ofNat _ (7 * j + 3)) i : ℕ)) =
    [12, 161, 70, 31, 152, 723, 270, 834, 293, 261, 471, 613, 433]
/-- Digits fit if they add up to 2,040, or to 6,649. -/
def Sums : Prop := (∀ d, Chains.bytes.Fits d ↔ ∑ i, (d i : ℕ) = 2040) ∧ ∀ d, Chains.long.Fits d ↔ ∑ i, (d i : ℕ) = 6649
/-- Each case of `Fails` has a shape. -/
def Cases : Prop := ∀ n ∈ [1, 2 ^ 13, 2 ^ 21], ∃ s : Shape, s.c.v = 13 ∧ s.c.β = 10 ∧ s.tries = n
/-- Some classical thief with q queries forges almost always. -/
def Loses {X Msg : Type} (q : ℕ) (S : Evolving X (fun _ => Node) Msg) : Prop :=
  ∃ A : S.Thief, (∀ i, Law.Calls Sum.isLeft (A i) q) ∧ 1 - 2 ^ (-1099 : ℝ) ≤ S.forges (rom X) A
/-- Owners that release before the tick, roll back or share a clock lose to 2^22 queries, and the scheme itself to 2^150. -/
def Broken : Prop := ∀ (X : Type) (e : Point (longs 13) (Unit × Bool) ↪ X),
  let T : Mount _ X Bool _ := .listed (pure ()) fun _ => ()
  Loses (2 ^ 22) (late (oracle e) T) ∧ Loses (2 ^ 22) (rolled (oracle e) T) ∧ Loses (2 ^ 22) (shared (oracle e) T) ∧
    Loses (2 ^ 150) (clocked (oracle e) T)
end Long
end Vrf.Hash.Clock
