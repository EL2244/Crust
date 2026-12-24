import Vrf.Symmetric.Statement.AsconBridge
import Vrf.Symmetric.ManyIdeal.Statement
/-! # Keyed permutations against classical queries (designs/d-symmetric/proofs.md, section 4)

A forward call of P tests the keys that would make its input that of a keyed call, and an inverse call those that would make
its output one. So a classical call costs one load ε, where the bounds of Ideal/Statement.lean charge 2ε. -/
noncomputable section
namespace Vrf.Symmetric
open Classical Common Vrf.Core Fintype
namespace Ideal
variable {Z G K : Type} {V : Z → Type} {RG : G → Type} {M : Mode V RG K}
/-- At most h calls of P and tests, u counted hashes and requests, and n requests. -/
structure Mode.Spends {S : System M.Call M.Ans} {α : Type} (B : S.Player α) (h u n : ℕ) : Prop where
  (perm : ∀ pk, Law.Calls Mode.onP (B pk) h) (hash : ∀ pk, Law.Calls Mode.onH (B pk) u) (ask : ∀ pk, Law.Calls Mode.requests (B pk) n)
/-- A new answer of P, or a new value, meets an earlier entry or a hashed point. -/
def Mode.meets (M : Mode V RG K) (h u n : ℕ) : ℝ := (h + n + 1) * (2 * (h + n) + u + 2) / card M.X
/-- **Listing,** with g early guesses at values and g' listed offsets. -/
def SharpListing : Prop := Each fun M ν E μ m ε η => ∀ (B : M.keyed.values.guessing.Player (List _)) (h u n g g' : ℕ),
  Mode.Spends B h u n → (∀ pk, Law.Calls Mode.guesses (B pk) g) → (∀ pk, Leaves (·.length ≤ g') (B pk)) →
  M.keyed.listing (M.world ν E) B ≤ h * ε + M.meets h u n + M.rare μ n (u + 2) + M.fat ν E m + g / card M.X + g' * η
/-- **Telling,** where a test costs η. -/
def SharpTelling : Prop := Each fun M ν E μ m ε η => ∀ (B : M.keyed.tested.Player Prop) (h u n : ℕ), Mode.Spends B h u n →
  M.keyed.telling (M.world ν E) (unif _) (unif _) B ≤ h * max ε η + M.meets h u n + M.rare μ n (u + 2) + M.fat ν E m
/-- Calls of two owners may meet, and a new answer of P may meet a hashed point off the key. Each costs a load. -/
def Mode.loaded (M : Mode V RG K) (h u n m : ℕ) : ℝ := n + m + (u + m + 1) * (h + n + 1) * card M.Key / card M.X
/-- **Listing for m owners.** -/
def SharpListingAny : Prop := EachAny fun M E m ε η bad => ∀ (B : (M.keyed.crowd m).values.guessing.Player (List _)) (h u n g g' : ℕ),
  Mode.Spends B h u n → (∀ pk, Law.Calls Mode.guesses (B pk) g) → (∀ pk, Leaves (·.length ≤ g') (B pk)) →
  M.keyed.listingAny m E B ≤ (h + M.loaded h u n m) * ε + M.meets h 0 (n + m) + bad n (u + m + 1) + g / card M.X + g' * η
/-- **Telling for m owners.** -/
def SharpTellingAny : Prop := EachAny fun M E m ε η bad => ∀ (B : (M.keyed.testedAny m).Player Prop) (h u n : ℕ), Mode.Spends B h u n →
  M.keyed.tellingAny m E (unif _) (unif _) B ≤ h * max ε η + M.loaded h u n m * ε + M.meets h 0 (n + m) + bad n (u + m + 1)
end Ideal
namespace AsconVrf
/-- **The 136-bit key.** The count Q covers the attacker's calls and guesses and the values, and bounds the hashes. -/
def SharpListing : Prop := EachWorld fun X In e E => ∀ (B : (keyedOn X In e).values.guessing.Player (List _)) (h u n g g' Q : ℕ),
  (∀ pk, Law.Calls onP (B pk) h ∧ Law.Calls onH (B pk) u ∧ Law.Calls requests (B pk) n ∧ Law.Calls guesses (B pk) g ∧
    Leaves (·.length ≤ g') (B pk)) → fat X In e E ≤ 1 / 2 ^ 234 → let p := (keyedOn X In e).listing (idealWorld X In E) B
  p ≤ idealErr h (u + 2) n g g' ∧ (n ≤ 2 ^ 64 → h + n + g + g' + 1 ≤ Q → u + 2 ≤ Q → Q ≤ 2 ^ 128 → p ≤ 1.01 * Q / 2 ^ 128)
def SharpTelling : Prop := EachWorld fun X In e E => ∀ (B : (keyedOn X In e).tested.Player Prop) (h u n Q : ℕ),
  (∀ pk, Law.Calls onP (B pk) h ∧ Law.Calls onH (B pk) u ∧ Law.Calls requests (B pk) n) → fat X In e E ≤ 1 / 2 ^ 234 →
  let p := (keyedOn X In e).telling (idealWorld X In E) (unif _) (unif _) B
  p ≤ idealErr h (u + 2) n 0 0 ∧ (n ≤ 2 ^ 64 → h + n + 1 ≤ Q → u + 2 ≤ Q → Q ≤ 2 ^ 128 → p ≤ 1.01 * Q / 2 ^ 128)
/-- Telling for m owners. Listing is ListingAny128. -/
def SharpTellingAny : Prop := EachWorld fun X In e E => ∀ m (B : ((keyedOn X In e).testedAny m).Player Prop) (h u n Q : ℕ),
  (∀ pk, Law.Calls onP (B pk) h ∧ Law.Calls onH (B pk) u ∧ Law.Calls requests (B pk) n) → fat X In e E ≤ 1 / 2 ^ 234 →
  let p := (keyedOn X In e).tellingAny m (idealWorld X In E) (unif _) (unif _) B
  p ≤ idealErrAny h (u + m + 1) n m 0 0 ∧ (n + m ≤ 2 ^ 64 → h + 2 * (n + m) + 1 ≤ Q → u + m + 1 ≤ Q → Q ≤ 2 ^ 128 → p ≤ 1.03 * Q / 2 ^ 128)
/-- **The 128-bit form.** A call of P tests two keys, unless three hashed points agree on their 192 unkeyed bits. -/
def SharpShort : Prop := ∀ (In Z : Type) (V : Z → Type) (E : Env Z V), Whole E → let M := short In V
  ∀ (B : M.keyed.values.guessing.Player (List _)) (h u n g g' Q : ℕ), Ideal.Mode.Spends B h u n →
    (∀ pk, Law.Calls Ideal.Mode.guesses (B pk) g) → (∀ pk, Leaves (·.length ≤ g') (B pk)) → n ≤ 2 ^ 64 → h + n + g + g' + 1 ≤ Q →
    u + 2 ≤ Q → Q ≤ 2 ^ 128 → M.keyed.listing (M.world (fun _ => unif Block) E) B ≤ 2.01 * Q / 2 ^ 128 + Q ^ 3 / 2 ^ 384
end AsconVrf
end Vrf.Symmetric
