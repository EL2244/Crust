import Mathlib
import Shared.Probability.Definitions

/-!
# Definitions

Everything that the statements need. There are three kinds of distribution. A `Law`, from the shared library, has finite
support (`unif` is the uniform one). From Mathlib, a `PMF` has countable support and a `Measure` is arbitrary.
-/

noncomputable section

namespace CoinFlipping

open MeasureTheory

/-! ## One round

Each player `i` sends a message `x i : X i`, and the result is `f x`. A coalition `Q` speaks last. -/

section OneRound

variable {ι : Type} {X : ι → Type} {V : Type}

/-- The `Q`-fiber of `x`: the points that agree with `x` outside `Q`. -/
def fiber (Q : Finset ι) (x : ∀ i, X i) : Set (∀ i, X i) := {y | ∀ i ∉ Q, y i = x i}

/-- `Q` can force `f` to take the value `b` at `x`. -/
def CanForce (Q : Finset ι) (f : (∀ i, X i) → V) (b : V) (x : ∀ i, X i) : Prop := ∃ y ∈ fiber Q x, f y = b

/-- `x` lies in `A`, and `Q` can leave `A` from there. This is the paper's event `A ∖ A_Q`. -/
def CanLeave (Q : Finset ι) (A : Set (∀ i, X i)) (x : ∀ i, X i) : Prop := x ∈ A ∧ ∃ y ∈ fiber Q x, y ∉ A

/-- The influence `I_Q(f)`: the probability that `Q` can change the value of `f`. -/
def influence (μ : Law (∀ i, X i)) (f : (∀ i, X i) → V) (Q : Finset ι) : ℝ :=
  μ.pr fun x => ∃ y ∈ fiber Q x, f y ≠ f x

/-- The total influence `I(f)`: the expected number of pivotal players. -/
def totalInfluence [Fintype ι] (μ : Law (∀ i, X i)) (f : (∀ i, X i) → V) : ℝ := ∑ i, influence μ f {i}

/-- The probability that `Q` can force `b`, on a product of arbitrary probability spaces. Should the event not be
measurable, this is its inner measure, which is the cautious choice for a lower bound. -/
def forceProb [Fintype ι] [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) (Q : Finset ι)
    (f : (∀ i, X i) → V) (b : V) : ℝ :=
  1 - (Measure.pi μ).real {x | ¬CanForce Q f b x}

end OneRound

/-- The possible edges of a graph on `v` vertices. A graph is a point of `Edge v → Bool`. -/
abbrev Edge (v : ℕ) := {e : Finset (Fin v) // e.card = 2}

/-- The image of an edge under a permutation of the vertices. -/
def Edge.map {v : ℕ} (ρ : Equiv.Perm (Fin v)) (e : Edge v) : Edge v := ⟨e.1.map ρ.toEmbedding, by simp [e.2]⟩

/-! ## Countable distributions -/

/-- The probability of an event. -/
def prob {α : Type} (μ : PMF α) (E : α → Prop) : ℝ := (μ.toOuterMeasure {a | E a}).toReal

/-- A finite product of series can be multiplied out. -/
theorem tsum_pi_prod {ι : Type} [Fintype ι] {α : ι → Type} (f : ∀ i, α i → ENNReal) :
    ∑' x : ∀ i, α i, ∏ i, f i (x i) = ∏ i, ∑' a, f i a := by
  revert α
  refine Fintype.induction_empty_option (fun κ ι _ e ih α f => ?_) (by simp) (fun κ _ ih α f => ?_) ι
    (P := fun ι _ => ∀ {α : ι → Type} (f : ∀ i, α i → ENNReal), ∑' x : ∀ i, α i, ∏ i, f i (x i) = ∏ i, ∑' a, f i a)
  · let := Fintype.ofEquiv ι e.symm
    simp [← (e.piCongrLeft α).tsum_eq, ← e.prod_comp, ← ih]
  · rw [← Equiv.piOptionEquivProd.symm.tsum_eq, ENNReal.tsum_prod']
    simp [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, ← ih]

/-- Independent samples, one from each `μ i`. -/
def independent {ι : Type} [Fintype ι] {α : ι → Type} (μ : ∀ i, PMF (α i)) : PMF (∀ i, α i) :=
  ⟨fun x => ∏ i, μ i (x i), ENNReal.summable.hasSum_iff.2 (by simp [tsum_pi_prod fun i a => μ i a])⟩

/-! ## Many rounds, in the full-information model -/

variable {n r : ℕ} {Msg Out : Type} {Q : Finset (Fin n)}

/-- The messages of the rounds so far, earliest first. -/
abbrev Transcript (n : ℕ) (Msg : Type) := List (Fin n → Msg)

/-- A strategy for the coalition `Q`. It sees the earlier rounds and the honest messages of the present one, and then
chooses its own. Randomized strategies do no better (`RandomizedStrategy.prob_le`). -/
def Strategy (Q : Finset (Fin n)) (Msg : Type) := Transcript n Msg → ({i // i ∉ Q} → Msg) → ({i // i ∈ Q} → Msg)

/-- The messages of the round after `t`, if the honest ones are those in `x`. The rest of `x` is discarded. -/
def Strategy.round (σ : Strategy Q Msg) (t : Transcript n Msg) (x : Fin n → Msg) : Fin n → Msg :=
  fun i => if h : i ∈ Q then σ t (fun j => x j) ⟨i, h⟩ else x i

/-- The transcript of a given number of rounds. After the transcript `t`, the honest players `i` draw their messages
independently from `honest t i`, and the coalition follows `σ`. -/
def run (honest : Transcript n Msg → Fin n → PMF Msg) (σ : Strategy Q Msg) : ℕ → PMF (Transcript n Msg)
  | 0 => PMF.pure []
  | r + 1 => (run honest σ r).bind fun t => (independent (honest t)).map fun x => t ++ [σ.round t x]

/-- A protocol in which `n` players broadcast for `r` rounds; `outcome` stops it there. The type `Msg` of messages is
arbitrary. Players who keep private coins from round to round fit this model too (`PrivateCoins.broadcast`). -/
structure Protocol (n r : ℕ) (Msg Out : Type) where
  /-- The distribution of a player's next message, given the transcript. -/
  message : Transcript n Msg → Fin n → PMF Msg
  /-- The output, given the whole transcript. -/
  output : Transcript n Msg → Out

/-- The distribution of the output when the coalition follows `σ`. -/
def Protocol.outcome (P : Protocol n r Msg Out) (σ : Strategy Q Msg) : PMF Out := (run P.message σ r).map P.output

/-- `Q` can force the output to satisfy `E` with probability at least `p`, sending only messages to which the protocol
gives positive probability. -/
def Protocol.CanForce (P : Protocol n r Msg Out) (Q : Finset (Fin n)) (E : Out → Prop) (p : ℝ) : Prop :=
  ∃ σ : Strategy Q Msg, (∀ t x i, σ t x i ∈ (P.message t i.1).support) ∧ p ≤ prob (P.outcome σ) E

/-! ## Byzantine agreement

There is no broadcast here. What a player sends in a round is a vector `Fin n → Msg`, with one message for each
recipient. The coalition sees all of these, and an honest player sees only its own history. -/

/-- What a player knows: its input and, round by round, the messages that it has sent and received. -/
structure History (n : ℕ) (Msg : Type) where
  input : Bool
  sent : List (Fin n → Msg)
  received : List (Fin n → Msg)

/-- The history of player `i`. In each round `m` of the transcript, `m i j` is the message from `i` to `j`. -/
def history (input : Fin n → Bool) (t : Transcript n (Fin n → Msg)) (i : Fin n) : History n Msg where
  input := input i
  sent := t.map fun m j => m i j
  received := t.map fun m j => m j i

/-- A randomized protocol over point-to-point channels, without a trusted setup. Again, players who keep private coins
fit the model (`PrivateCoins.agreement`). -/
structure AgreementProtocol (n : ℕ) (Msg : Type) where
  /-- The joint distribution of a player's next messages, given its history. -/
  send : Fin n → History n Msg → PMF (Fin n → Msg)
  /-- The distribution of a player's output, which is `none` if it has not yet decided. -/
  decide : Fin n → History n Msg → PMF (Option Bool)

/-- The players' outputs at the end of round `r`. -/
def AgreementProtocol.outputs (P : AgreementProtocol n Msg) (input : Fin n → Bool) (σ : Strategy Q (Fin n → Msg))
    (r : ℕ) : PMF (Fin n → Option Bool) :=
  (run (fun t i => P.send i (history input t i)) σ r).bind fun t =>
    independent fun i => P.decide i (history input t i)

/-- The players outside `Q` have reached Byzantine agreement. -/
structure Agreed (Q : Finset (Fin n)) (input : Fin n → Bool) (output : Fin n → Option Bool) : Prop where
  termination : ∀ i ∉ Q, output i ≠ none
  agreement : ∀ i ∉ Q, ∀ j ∉ Q, output i = output j
  validity : ∀ b, (∀ i ∉ Q, input i = b) → ∀ i ∉ Q, output i = some b

/-! ## Iterated logarithms -/

/-- `log⁽ʳ⁾ x` for `x ≥ 0`, the logarithm to base 2 taken `r` times. A value that would be negative or undefined is 0. -/
def iterLog (r : ℕ) : ℝ → ℝ := (fun x => max 0 (Real.logb 2 x))^[r]

/-- `log* n`, the number of logarithms that bring `n` down to 1. -/
def logStar (n : ℕ) : ℕ := sInf {r | iterLog r n ≤ 1}

end CoinFlipping
