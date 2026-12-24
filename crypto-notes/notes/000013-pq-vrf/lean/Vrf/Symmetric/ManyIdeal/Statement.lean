import Vrf.Symmetric.Many.Statement.Keys
import Vrf.Symmetric.Statement.AsconIdeal
import Vrf.Qrom.Statement.Played
/-! # Many owners on an ideal permutation (designs/d-symmetric/proofs.md, section 4)

The games of Many/Statement/Keys.lean for the modes of Ideal/Statement.lean. Each key counts as one more keyed call, and no leading term
multiplies the attacker's queries by the number m of owners. -/
noncomputable section
namespace Vrf.Symmetric
open Classical Common Vrf.Core Qrom Fintype Function
namespace Ideal
variable {Z G K : Type} {V : Z → Type} {RG : G → Type}
namespace Mode
variable (M : Mode V RG K)
/-- The points of different seeds, and of different public keys and inputs, differ. -/
structure Apart : Prop where
  (seeds : Injective M.seedAt) (inputs : Injective fun y : (M.S × M.R) × M.In => M.inputAt y.1 y.2)
  kinds : ∀ pk x s, M.inputAt pk x ≠ M.seedAt s
/-- At most μ points meet off the range of inn, r owners share a seed, t public keys reach one output, and f keys share a target. -/
def LoadAny (μ r t f : ℕ) (ε : ℝ) : Prop :=
  1 ≤ μ ∧ (r * μ : ℝ) / card M.Key ≤ ε ∧ (Nat.card M.out.ker + t * f : ℝ) / card M.Key ≤ ε
/-- More than r owners share a seed, or more than t public keys reach one output. -/
def piles (m r t : ℕ) : ℝ := m.choose (r + 1) / card M.S ^ r + m.choose (t + 1) * card M.Key * (card M.Key / card M.X) ^ t
variable {M} in
/-- As Budget, where one attacker meets the counts on P and tests at all public keys. -/
structure BudgetAny {S : System M.Call M.Ans} {α : Type} (B : S.Player α) (q d h q' d' u n : ℕ) : Prop where
  (perm : Played S.mark onP 1 q d h B) (hash : ∀ pk, Counted S.mark onH 1 q' d' u (B pk)) (ask : ∀ pk, Law.Calls requests (B pk) n)
end Mode
/-- The cost of n + m keyed calls in n + 1 batches. Calls of two owners meet with chance (n + m) ε. -/
def splitAny (q d h n m : ℕ) (ε η : ℝ) : ℝ :=
  2 * √(max (2 * ε) η * q * d) + √(8 * ε * q * (n + 1)) + max (2 * ε) η * h + 3 * (n + m) * ε
def roundsAny (q d h n m : ℕ) (ε η : ℝ) : ℝ := let W := work q (max d (n + 1)) h
  √(8 * W * ε) + √(W * (η - 2 * ε)) + 3 * (n + m) * ε
/-- A claim on each mode and each number of owners, where bad W n bounds the chance of a load above ε. -/
def EachAny (C : ∀ {Z G K : Type} {V : Z → Type} {RG : G → Type} (M : Mode V RG K), Env M.Call M.Ans →
    (m : ℕ) → (ε η : ℝ) → (bad : ℕ → ℝ → ℝ) → Prop) : Prop :=
  ∀ (Z G K : Type) (V : Z → Type) (RG : G → Type) [∀ z, Fintype (V z)] (M : Mode V RG K) ν (E : Env G RG) m μ r t f ε η,
    M.Ok ν → M.Apart → Whole E → M.LoadAny μ r t f ε → M.Guess η →
    C M (M.world ν E) m ε η fun n W => M.rare μ n W + M.piles m r t + m * M.fat ν E f
/-- **Listing,** with g early guesses at values and g' listed offsets, for all owners together. -/
def ListingAny : Prop := EachAny fun M E m ε η bad => ∀ (B : (M.keyed.crowd m).values.guessing.Player (List _)) q d h q' d' u n (g g' : ℕ),
  Mode.BudgetAny B q d h q' d' u n → (∀ pk, Law.Calls Mode.guesses (B pk) g) → (∀ pk, Leaves (·.length ≤ g') (B pk)) →
  M.keyed.listingAny m E B ≤ splitAny q d h n m ε 0 + bad n (work q' d' (u + m + 1 : ℕ)) + g / card M.X + g' * η
/-- **Telling,** from uniform public keys with uniform values. -/
def TellingAny : Prop := EachAny fun M E m ε η bad => ∀ (B : (M.keyed.testedAny m).Player Prop) q d h q' d' u n,
  Mode.BudgetAny B q d h q' d' u n → M.keyed.tellingAny m E (unif _) (unif _) B ≤
    min (splitAny q d h n m ε η) (roundsAny q d h n m ε η) + bad n (work q' d' (u + m + 1 : ℕ))
end Ideal

namespace AsconVrf
open Vrf.Ascon
/-- At Ascon's permutation the two games are those of the frame. -/
def AtAsconAny : Prop := ∀ (Z Z' : Type) (V : Z → Type) (V' : Z' → Type) (X : Keys.Expand T V') (In : Type)
  (e : (z : Z') → Prog Z V (V' z)) he h₁ h₂ (E : Env _ (Two (Ans X In) V)) m,
  let C := (frame X In e he h₁ h₂).keyed; let E' := beside E (.fixed (both Ascon.P))
  (∀ B, (keyedOn X In e).listingAny m E' B = C.listingAny m E fun pk => computed X In (B pk)) ∧
  ∀ ν η B, (keyedOn X In e).tellingAny m E' ν η B = C.tellingAny m E ν η fun pk => computed X In (B pk)
/-- As Budget, where one attacker meets the counts on P and tests at all public keys. -/
structure BudgetAny {Z Z' In α : Type} {V : Z → Type} {V' : Z' → Type} {X : Keys.Expand T V'} {S : System _ (OnP (V := V) X In)}
    (B : S.Player α) (q d h q' d' u n : ℕ) : Prop where
  (perm : Played S.mark onP 1 q d h B) (hash : ∀ pk, Counted S.mark onH 1 q' d' u (B pk)) (ask : ∀ pk, Law.Calls requests (B pk) n)
/-- The load of a block: 256 keys for a value, and two for each of three public keys. -/
def loadAny : ℝ := 262 / 2 ^ 136
/-- The rare events for one owner, three equal seeds, or four public keys on one output. -/
def rareAny (n m : ℕ) (W : ℝ) : ℝ := rare n W + m.choose 3 / 2 ^ 256 + m.choose 4 / 2 ^ 416
/-- **Listing,** with free counts. -/
def ListingAny : Prop := EachWorld fun X In e E => ∀ m (B : ((keyedOn X In e).crowd m).values.guessing.Player (List _))
  q d h q' d' u n (g g' : ℕ), BudgetAny B q d h q' d' u n → (∀ pk, Law.Calls guesses (B pk) g) → (∀ pk, Leaves (·.length ≤ g') (B pk)) →
  (keyedOn X In e).listingAny m (idealWorld X In E) B ≤ Ideal.splitAny q d h n m loadAny 0 + rareAny n m (work q' d' (u + m + 1 : ℕ)) +
    m * fat X In e E + g / 2 ^ 320 + g' / 2 ^ 128
/-- **Telling,** with free counts. -/
def TellingAny : Prop := EachWorld fun X In e E => ∀ m (B : ((keyedOn X In e).testedAny m).Player Prop) q d h q' d' u n,
  BudgetAny B q d h q' d' u n → (keyedOn X In e).tellingAny m (idealWorld X In E) (unif _) (unif _) B ≤
    min (Ideal.splitAny q d h n m loadAny 0) (Ideal.roundsAny q d h n m loadAny 0) + rareAny n m (work q' d' (u + m + 1 : ℕ)) + m * fat X In e E
/-- h calls of P, u hashes to points and requests, n requests, g early guesses and g' listed offsets. -/
def Classic {Z Z' In L : Type} {V : Z → Type} {V' : Z' → Type} {X : Keys.Expand T V'} {S : System _ (OnP (V := V) X In)}
    (B : S.Player (List L)) (h u n g g' : ℕ) : Prop := ∀ pk, Law.Calls onP (B pk) h ∧ Law.Calls onH (B pk) u ∧
  Law.Calls requests (B pk) n ∧ Law.Calls guesses (B pk) g ∧ Leaves (·.length ≤ g') (B pk)
/-- The bound of Sharp/Statement.lean for classical calls, where v counts the hashes with one for each key and one more. -/
def idealErrAny (h v n m g g' : ℕ) : ℝ :=
  (1.024 * (h + n + m) + g') / 2 ^ 128 + (g + (h + n + m + 1) * (2 * (h + n + m + 1) + 262 * v)) / 2 ^ 320 + rareAny n m v + m / 2 ^ 234
/-- **The classical figure.** The count Q covers the attacker's calls and guesses, and a hash and a call of P for each value and key. -/
def ListingAny128 : Prop := EachWorld fun X In e E => ∀ m (B : ((keyedOn X In e).crowd m).values.guessing.Player (List _)) h u n g g',
  Classic B h u n g g' → fat X In e E ≤ 1 / 2 ^ 234 → let p := (keyedOn X In e).listingAny m (idealWorld X In E) B
  p ≤ idealErrAny h (u + m + 1) n m g g' ∧
    ∀ Q : ℕ, n + m ≤ 2 ^ 64 → h + 2 * (n + m) + g + g' + 1 ≤ Q → u + m + 1 ≤ Q → Q ≤ 2 ^ 128 → p ≤ 1.03 * Q / 2 ^ 128
/-- **The quantum figure,** where W bounds the work on P and tests, and that on hashes. Each request ends a layer. -/
def TellingAny128 : Prop := EachWorld fun X In e E => ∀ m (B : ((keyedOn X In e).testedAny m).Player Prop) q d h q' d' u n (W : ℝ),
  BudgetAny B q d h q' d' u n → n + m ≤ 2 ^ 64 → work q (max d (n + 1)) h ≤ W → work q' d' (u + m + 1 : ℕ) ≤ W → W ≤ 2 ^ 128 →
  fat X In e E ≤ 1 / 2 ^ 234 → (keyedOn X In e).tellingAny m (idealWorld X In E) (unif _) (unif _) B ≤
    √(8.19 * W / 2 ^ 128) + (W / 2 ^ 138) ^ 4 + 1 / 2 ^ 61
/-- The 128-bit form meets the further premises with a load of 4/2^128. -/
def ShortAny : Prop := ∀ (In Z : Type) (V : Z → Type) (m : ℕ), let M := short In V
  M.Apart ∧ M.LoadAny 2 2 2 1 (4 / 2 ^ 128) ∧ M.piles m 2 2 = 2 * m.choose 3 / 2 ^ 256

/-! ## Bad or equal keys, at Ascon's permutation -/
/-- A public key has two openings, or two owners drew the same seed and key. -/
def twinErr (m : ℕ) : ℝ := m / 2 ^ 131 + m.choose 2 / 2 ^ 264
/-- **Public keys differ,** for the crate and with hashed trees, where a zero offset also counts. -/
def Flawed : Prop := ∀ (In : Type) (m : ℕ),
  (∀ u : Setting, (aesFrame In (params In u)).keyed.flawed m (fun _ => True) (aesWorld In u) ≤ twinErr m) ∧
  ∀ (Z : Type) (V : Z → Type) (ν : (z : Z) → PMF (V z)),
    (hashFrame In V).keyed.flawed m (offset · ≠ 0) (Nizk.rom (.random (law direct In)) ν) ≤ m / 2 ^ 128 + twinErr m
end AsconVrf
end Vrf.Symmetric
