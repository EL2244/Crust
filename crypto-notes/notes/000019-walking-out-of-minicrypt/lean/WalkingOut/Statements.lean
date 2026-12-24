import WalkingOut.Definitions.Secrets
import WalkingOut.Definitions.Pairs
import WalkingOut.Definitions.Oracle

/-!
# Walking Out of Minicrypt: the statements

`WalkingOut.Main` proves every statement in this file.

Throughout, `F` is a finite field with `q = card F` elements. They may be written as bits in any way (`Bits F`), as long
as distinct elements are distinct strings (`Faithful F`). The length of these strings is `len F`. The paper's `λ` is
`lam`, and the hypothesis `k < n` is written `[Fact (k < n)]`.
-/

noncomputable section
namespace WalkingOut.Statements
open Complexity Cryptography Filter
open Fintype (card)
open SearchToDecision (SearchIsHard Solvable)
open scoped RightActions

/-! ## The main theorem -/

/-- **Theorem 1.1 (key agreement from code equivalence).** Fix a field with at least five elements. Suppose that no
circuit of polynomial size finds, with probability 0.99, an equivalence between a random code of rate 1/2 and a random
equivalent code. Then two polynomial-time Turing machines, tossing fair coins, agree on a bit in at most `n + 3`
messages. The error is `2 · 2⁻ⁿ`, and the bit looks uniform to every eavesdropper of polynomial size.
`KeyAgreementByTheWalk` adds that the protocol runs on codes of length `n`. -/
def KeyAgreementFromCodeEquivalence : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [Bits F] [Faithful F], 5 ≤ card F → SearchIsHard F (1 / 2) (99 / 100) →
    ∃ (b a m : ℕ → ℕ) (P : ∀ n, Protocol (Str (b n)) (Str (a n)) (Str (m n)) F2),
      Protocol.IsEfficient P ∧ (∀ n, (P n).messages ≤ n + 3) ∧ (∀ᶠ n in atTop, (P n).error ≤ 2 / 2 ^ n) ∧
      Polynomially fun n S ε => (P n).Secure S ε

/-- **So key agreement exists,** as the library defines it for all papers. -/
def OutOfMinicrypt : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [Bits F] [Faithful F], 5 ≤ card F → SearchIsHard F (1 / 2) (99 / 100) →
    KeyAgreementIn (fun n => n + 3) Polynomially

/-! ## The walk on codes (Sections 5, 7 and 8) -/

/-- **Theorem 1.1, with its protocol.** The two machines carry out the walk on codes of length `n`, with `k = ⌊n/2⌋` and
`λ = n`. This ties the number of messages to the length of the codes. -/
def KeyAgreementByTheWalk : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [Bits F] [Faithful F], 5 ≤ card F → SearchIsHard F (1 / 2) (99 / 100) →
    ∃ (b a m : ℕ → ℕ) (P : ∀ n, Protocol (Str (b n)) (Str (a n)) (Str (m n)) F2),
      (∀ n, Implements (execution (P n)) (walk F n (n / 2) n) (1 / 2 ^ n)) ∧
      Protocol.IsEfficient P ∧ (∀ n, (P n).messages ≤ n + 3) ∧ (∀ᶠ n in atTop, (P n).error ≤ 2 / 2 ^ n) ∧
      Polynomially fun n S ε => (P n).Secure S ε

/-- **The walk is correct, and secure under the same assumption,** with exactly uniform draws. -/
def SecurityUnderSearch : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [Bits F] [Faithful F], 5 ≤ card F → SearchIsHard F (1 / 2) (99 / 100) →
    (∀ᶠ n in atTop, error (walk F n (n / 2) n) ≤ 1 / 2 ^ n) ∧ Polynomially fun n S ε => Secure (walk F n (n / 2) n) S ε

/-- **The walk runs in polynomial time.** Two machines carry out the walk with `k = ⌊n/2⌋` and `λ = n`. Their fair coins
give uniform draws only up to an exponentially small error. -/
def WalkRunsInPolynomialTime : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [Bits F] [Faithful F],
    ∃ (b a m : ℕ → ℕ) (P : ∀ n, Protocol (Str (b n)) (Str (a n)) (Str (m n)) F2), Protocol.IsEfficient P ∧
      ∀ n, (P n).messages = 2 * (n / 2) + 3 ∧ Implements (execution (P n)) (walk F n (n / 2) n) (1 / 2 ^ n)

/-- **The walk has `2L + 3` messages** and polynomial size, for all parameters. -/
def WalkIsEfficient : Prop :=
  ∃ c : ℕ, ∀ (F : Type) [Field F] [Fintype F] [Bits F] [Faithful F] (n k lam : ℕ) [Fact (k < n)], 1 ≤ k →
    (onCodes F n k).RunsAsProtocol (numRuns k lam) (2 * k + 3) ((n + card F + len F + lam) ^ c)

/-- The bound `N (δ + 4 |U| ε)` on Eve's advantage. -/
def advantageBound (F : Type) [Field F] [Fintype F] (n k lam : ℕ) [Fact (k ≤ n)] (ε : ℝ) : ℝ :=
  numRuns k lam * (zeroColumnChance F n k + 4 * numMoves F n * ε)

/-- **Theorem 8.1 (security under the decision assumption).** -/
def SecurityUnderDecision : Prop :=
  ∃ c : ℕ, ∀ (F : Type) [Field F] [Fintype F] [Bits F] [Faithful F] (n k lam : ℕ) [Fact (k < n)], 5 ≤ card F → 1 ≤ k →
    zeroColumnChance F n k ≤ (n - k) / (card F : ℝ) ^ k ∧
    -- (i)
    (zeroColumnChance F n k ≤ 1 / (16 * (k + 1)) → error (walk F n k lam) ≤ Real.exp (-lam)) ∧
    -- (ii)
    ∀ S ε, DCE F n k (S + (n + card F + len F) ^ c) ε → Secure (walk F n k lam) S (advantageBound F n k lam ε)

/-- **Theorem 8.5 (search to decision),** a case of the theorem of the companion note 000046. -/
def DecisionFromSearch : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [Bits F] [Faithful F], 5 ≤ card F →
    ∃ c y : ℕ, ∀ᶠ n : ℕ in atTop, ∀ (S : ℕ) (ε : ℝ), 0 < ε →
      ¬DCE F n (n / 2) S ε → Solvable F (n + 2 * y) ((n + 2 * y) / 2) ((S + n) * (n / ε) ^ c) (99 / 100)

/-- **Theorem 8.6 (revealing the masks).** The bound on Eve's advantage still holds if she is given the level and the
effective masks of every run, and Alice's bit and masks in every run of level at least 1. -/
def RevealingTheMasks : Prop :=
  ∃ c : ℕ, ∀ (F : Type) [Field F] [Fintype F] [Bits F] [Faithful F] (n k lam : ℕ) [Fact (k < n)], 5 ≤ card F → 1 ≤ k →
    ∀ S ε, DCE F n k (S + (n + card F + len F) ^ c) ε →
      Secure (majorityVote (revealingRun F n k) (numRuns k lam)) S (advantageBound F n k lam ε)

/-- **Proposition 8.7 (small memory).** Efficient parties who keep only `O(log (q n λ))` bits between their turns can
carry out the walk in `O(λ n³)` messages, with the same error and the same security. In each turn a party is given a
uniform draw of a key bit and the coins of a run. -/
def SmallMemory : Prop :=
  ∃ c : ℕ, ∀ (F : Type) [Field F] [Fintype F] [Bits F] [Faithful F] (n k lam : ℕ) [Fact (k < n)], 1 ≤ k → 1 ≤ lam →
    ∃ (m w : ℕ) (P : Forgetful m (Bool × (Bool × AliceMasks F n k) × BobCoins F n k) (Str w)),
      m ≤ c * Nat.log 2 (card F * n * lam) ∧ P.messages ≤ c * lam * n ^ 3 ∧ P.Sized ((n + card F + len F + lam) ^ c) ∧
      Implements P.run (walk F n k lam) 0 ∧
      error P.run = error (walk F n k lam) ∧ ∀ S ε, Secure (walk F n k lam) S ε → Secure P.run S ε

/-- **The walk is no stronger than one mask (Section 5).** A circuit that decides, for every pair of codes, whether they
are equivalent gives an eavesdropper who finds the key almost as often as Alice does. -/
def NoStrongerThanOneMask : Prop :=
  ∃ c : ℕ, ∀ (F : Type) [Field F] [Fintype F] [Bits F] (n k lam T : ℕ) [Fact (k < n)]
    (test : Code F n k × Code F n k → Bool), HasCirc test T → (∀ x y, test (x, y) ↔ ∃ g : Mask F n, x <• g = y) →
    let N := numRuns k lam
    ∃ E, HasCirc E (N * numMoves F n * T + (N + numMoves F n + 2) ^ c) ∧
      1 - error (walk F n k lam) - N * zeroColumnChance F n k ≤ (walk F n k lam).pr fun o => E o.view = o.bob

/-! ## Walks on other staircases (Sections 4 and 9) -/

/-- **A walk of `r` rounds is a protocol with `2r + 1` messages.** Its size is polynomial in the number of runs and the
size of one. -/
def WalksAreProtocols : Prop :=
  ∃ c : ℕ, ∀ (r N T : ℕ) (A B I Q R : Type) [Finite A] [Nonempty A] [Finite B] [Nonempty B] [Bits A] [Bits B] [Bits I]
    [Bits Q] [Bits R] (C : Conversation r A B I Q R),
    1 ≤ r → C.Sized T → C.RunsAsProtocol N (2 * r + 1) ((r + N + T + 1) ^ c)

/-- **Lemma 9.2 (signed cancellation).** Eve may have the full size `S`, because the other runs are wired into the
distinguisher as constants. -/
def SignedCancellation : Prop :=
  ∀ (V : Type) [Bits V] (B : Behavior V) (L lam S : ℕ) (δ ε₀ ε₁ : ℝ), 1 ≤ L →
    -- Read sends the requests of `Stop_(L-1)`.
    (∀ a, (B.read a).map Prod.fst = B.stop (L - 1) a) →
    -- (i)
    (B.read true).pr (·.2 = false) = 0 → (B.read false).pr (·.2 = true) ≤ δ → δ ≤ 1 / 2 →
    -- (ii)
    (∀ j, 1 ≤ j → j < L → B.relay j true = B.stop j true) →
    -- (iii)
    (∀ j, 1 ≤ j → j < L → B.relay j false ≈[S, ε₁] B.stop (j - 1) false) →
    -- (iv)
    B.stop 0 true ≈[S, ε₀] B.stop 0 false →
    let P := majorityVote (B.run L) (stairRuns L lam)
    error P ≤ Real.exp (-lam) ∧ Secure P S (4 * lam * totalWeight L * (ε₀ + 2 * (L - 1) * ε₁ + δ))

/-- **Theorem 9.3 (staircase).** The walk has `L` rounds, which are `2L + 1` messages by `WalksAreProtocols`. It sends
`N L (D + 1)` points and `N` bits. Suppose that acting by any fixed group element has a circuit of size `action`, and
the test has one of size `test`. In place of the paper's `T`, the reduction then costs `D + 1` actions, two tests and
one gate. -/
def StaircaseTheorem : Prop :=
  ∀ (G X : Type) [Group G] [Finite G] [MulAction Gᵐᵒᵖ X] [Bits X] (D L lam : ℕ) (W : Staircase G X D L),
    1 ≤ L → W.Valid →
    bitsSent (W.walk lam) = stairRuns L lam * (L * (D + 1) * len X + 1) ∧
    error (W.walk lam) ≤ Real.exp (-lam) ∧
    ∀ (S action test : ℕ) (ε : ℝ), (∀ g : G, HasCirc (fun y : X => y <• g) action) → HasCirc W.Z test →
      W.Hiding (S + ((D + 1) * action + 2 * test + 1)) ε →
      Secure (W.walk lam) S (4 * lam * totalWeight L * ((L * D + 2 * L - 2) * ε + W.δ)) ∧
      -- If masks preserve the test:
      ((∀ g, ∀ h ∈ W.H, W.Z (W.x <• (g * h)) = W.Z (W.x <• g)) →
        Secure (W.walk lam) S (16 * lam * L ^ 2 * (D + 2) * ε))

/-- The conclusion of Theorem 9.4 for one group. One descent with `D` moves serves for every action and every point `x`
that is not fixed. The walk on pairs is correct, and it is secure under decisional Diffie–Hellman at `x`. It has
`2L + 1` messages, and it is efficient if the action is, given uniform group elements. -/
def WalksOnPairs (c : ℕ) (G : Type) [Group G] [Finite G] [Bits G] (D L : ℕ) : Prop :=
  ∃ R : Descent G D, ∀ (X : Type) [DecidableEq X] [MulAction Gᵐᵒᵖ X] [Bits X] [Faithful X] (x : X) (lam : ℕ),
    (∃ g : G, x <• g ≠ x) →
    let W := R.onPairs L x
    error (W.walk lam) ≤ Real.exp (-lam) ∧
    (∀ (S action : ℕ) (ε : ℝ), (∀ g : G, HasCirc (fun y : X => y <• g) action) →
      DDH G x (S + ((2 * D + 3) * action + 4 * len X + 1)) ε →
      Secure (W.walk lam) S (16 * lam * L ^ 2 * (D + 2) * ε)) ∧
    ∀ C, EfficientAction G X C → W.conversation.RunsAsProtocol (stairRuns L lam) (2 * L + 1) ((D + L + C + lam) ^ c)

/-- **Theorem 9.4 (non-commutative Diffie–Hellman),** for the four rows of the paper's table: abelian groups, nilpotent
groups of class at most `L`, symmetric groups and alternating groups. A permutation is written as its table of
values. -/
def NonCommutativeDiffieHellman : Prop :=
  ∃ c : ℕ,
    (∀ (G : Type) [CommGroup G] [Finite G] [Bits G], WalksOnPairs c G 1 1) ∧
    (∀ (G : Type) [Group G] [Group.IsNilpotent G] [Finite G] [Bits G], ∀ L ≥ 1,
      Group.nilpotencyClass G ≤ L → WalksOnPairs c G 1 L) ∧
    (∀ n ≥ 2, WalksOnPairs c (Equiv.Perm (Fin n)) (1 + n.choose 2) (n - 1)) ∧
    (∀ n ≥ 3, WalksOnPairs c (alternatingGroup (Fin n)) (1 + 2 * n.choose 3) (n - 2))

/-- **Diffie–Hellman is the one-step case (Section 4).** One run of one step, in which Bob corrects by the offset, is
ElGamal encryption of Alice's bit. If the group is abelian, that bit can itself be the key. -/
def OneStepIsElGamal : Prop :=
  ∀ (G X : Type) [Group G] [Finite G] [DecidableEq X] [MulAction Gᵐᵒᵖ X] [Bits X] (x : X),
    let R : Descent G 1 := { move := fun _ => 1, index := fun _ => 0, correction := id }
    let orbit : ℝ := Nat.card (MulAction.orbit Gᵐᵒᵖ x)
    ((R.onPairs 1 x).conversation.run.map fun o =>
      let (request, answers) := o.view.2 0
      Outcome.mk (request, answers 0) o.alice o.bob) = elGamal G x ∧
    (IsMulCommutative G → error (elGamal G x) ≤ 1 / orbit ∧
      ∀ (S action : ℕ) (ε : ℝ), (∀ g : G, HasCirc (fun y : X => y <• g) action) → DDH G x (S + action) ε →
        Secure (elGamal G x) S (ε + 1 / orbit))

/-- **Codes form a staircase (Section 9.1),** so Theorem 9.3 covers them. The condition `2n ≤ q^k` gives `δ ≤ 1/2`. -/
def CodesFormAStaircase : Prop :=
  ∃ c : ℕ, ∀ (F : Type) [Field F] [Fintype F] [Bits F] [Faithful F] (n k : ℕ), 1 ≤ k → k < n → 2 * n ≤ card F ^ k →
    let T := (n + card F + len F) ^ c
    ∃ W : Staircase (GL (Fin n) F) (Code F n k) (numMoves F n) k,
      -- The masks, the moves and the test are those of Section 7, and there are no corrections.
      ((W.H : Set (GL (Fin n) F)) = Set.range Mask.toGL ∧ (∃ e : _ ≃ MoveIndex F n, W.move = move ∘ e) ∧
        W.Z = hasZeroColumn ∧ ∀ g masks, W.correction g masks = 1) ∧
      -- It is a staircase, masks preserve the test, and hiding is decisional code equivalence.
      (W.Valid ∧ (∀ x, ∀ h ∈ W.H, W.Z (x <• h) = W.Z x) ∧ ∀ S ε, W.Hiding S ε ↔ DCE F n k S ε) ∧
      -- The action and the test are efficient, and so are both parties, given uniform invertible matrices and masks.
      (∀ g : GL (Fin n) F, HasCirc (fun x : Code F n k => x <• g) T) ∧ HasCirc W.Z T ∧ W.conversation.Sized T

/-! ## An oracle against a constant number of messages (Section 10) -/

/-- **Proposition 10.2.** Relative to every oracle, and indeed with any extra gates, a computational walk of `R` steps
gives key agreement in `2R + 1` messages. This number is never constant (`Sanity.walks_are_long`). -/
def ComputationalWalksGiveAgreement : Prop :=
  ∀ (O : GateSet) (R P a s c : ℕ → ℕ) (W : ∀ ℓ, WalkMaps (a ℓ) (s ℓ) (c ℓ)),
    IsComputationalWalk O R P W → AgreementIn O fun ℓ => 2 * R ℓ + 1

/-- **Theorem 10.3 (no constant number of messages).** -/
def NoConstantNumber : Prop :=
  ∀ R α κ : ℕ → ℕ, (∀ ℓ, 0 < R ℓ ∧ 0 < α ℓ ∧ 0 < κ ℓ) → PolyBounded R → PolyBounded κ → PolyBounded (fun ℓ => 2 ^ α ℓ) →
    SuperLog κ → SuperLog (fun ℓ => α ℓ * (R ℓ - 1)) → ∃ (O : Oracle) (c : ℕ),
    -- (a) There is a walk with `p = 2^(-α)`. Its advantages are below `1/S` at all sizes `S ≤ min(2^κ, p^(1-R))^(1/8)`.
    (∃ (a s r : ℕ → ℕ) (W : ∀ ℓ, WalkMaps (a ℓ) (s ℓ) (r ℓ)), IsComputationalWalk O.gates R (fun ℓ => 2 ^ α ℓ) W ∧
      ∀ᶠ ℓ in atTop, ∀ S : ℕ, 1 ≤ S → S ^ 8 ≤ min (2 ^ κ ℓ) (2 ^ (α ℓ * (R ℓ - 1))) →
        ∃ ε < 1 / (S : ℝ), (W ℓ).Hides O.gates (R ℓ) (R ℓ * ℓ) S ε) ∧
    -- (b) Against a protocol of size `n` with `k` messages, a circuit of size `n^(c k²)` finds either party's key
    -- almost as often as the other party does.
    ∀ᶠ n : ℕ in atTop, ∀ P : BitProtocol n, HasSize O.gates P n → ∀ key ∈ [Outcome.alice, Outcome.bob],
      ∃ E, HasCircWith O.gates E (n ^ (c * P.messages ^ 2)) ∧
        1 - P.error - 1 / n ≤ (execution P).pr fun o => E o.view = key o

/-- **Many messages suffice, and no constant number does.** Let `R` tend to infinity, no matter how slowly. Relative to
some oracle a computational walk exists, and key agreement is possible in `2R + 1` messages but not in a constant
number. -/
def OracleSeparation : Prop :=
  ∀ R : ℕ → ℕ, (∀ ℓ, 0 < R ℓ) → PolyBounded R → Tendsto R atTop atTop → ∃ O : Oracle,
    (∃ (P a s c : ℕ → ℕ) (W : ∀ ℓ, WalkMaps (a ℓ) (s ℓ) (c ℓ)), IsComputationalWalk O.gates R P W) ∧
    AgreementIn O.gates (fun ℓ => 2 * R ℓ + 1) ∧ ∀ k, ¬AgreementIn O.gates fun _ => k

end WalkingOut.Statements
