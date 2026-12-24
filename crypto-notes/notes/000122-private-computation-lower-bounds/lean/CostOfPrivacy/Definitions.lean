import Shared.Probability.Entropy.Definitions

/-!
# Functions, protocols and privacy

Everything that the statements mention, apart from Mathlib and finite probability. A `Law α` is a distribution on `α`
with finite support; `μ.pr`, `μ.ex`, `μ.mass` and `μ.map` are probability, expectation, the probability of one outcome
and the distribution of a random variable. Entropy is in bits.

Parties are numbered from 0, so Alice, Bob and Carol are 0, 1 and 2. They are computationally unbounded: their
instructions are arbitrary functions.
-/

noncomputable section

namespace CostOfPrivacy

open Filter Topology
open Real (logb)

variable {k n : ℕ} {R M : Type}

/-! ## Almost all functions (Section 5) -/

/-- Bits. Addition is XOR and multiplication is AND. -/
abbrev Bit := ZMod 2

/-- Strings of `n` bits. -/
abbrev Str (n : ℕ) := Fin n → Bit

/-- An input of `n` bits for each of `k` parties. -/
abbrev Inputs (k n : ℕ) := Fin k → Str n

/-- The Boolean functions of `k` inputs of `n` bits. -/
abbrev Fn (k n : ℕ) := Inputs k n → Bit

/-- The fraction of all functions that have the property `P`. -/
def fraction (P : Fn k n → Prop) : ℝ := (unif (Fn k n)).pr P

/-- The fraction of two-party functions for which `P` fails tends to 0 as `n` grows. -/
def AlmostAll₂ (P : ∀ n, Fn 2 n → Prop) : Prop :=
  Tendsto (fun n => fraction (¬P n ·)) atTop (𝓝 0)

/-- The fraction of functions for which `P` fails tends to 0 as the total input length `k n` grows, however it is
split between `k` and `n`. -/
def AlmostAll (P : ∀ k n, Fn k n → Prop) : Prop :=
  Tendsto (fun ((k, n) : ℕ × ℕ) => fraction (¬P k n ·)) (comap (fun (k, n) => k * n) atTop) (𝓝 0)

/-! ## Correlated randomness (Section 6.2) -/

/-- A dealer draws `r` from a correlation, and hands `r j` to party `j`. -/
abbrev Correlation (k : ℕ) (R : Type) := Law (Fin k → R)

/-- The max-information of a correlation (Definition 6.6). -/
def maxInfo (D : Correlation k R) : ℝ :=
  have possible : D.support.Nonempty := Finset.nonempty_of_sum_ne_zero (D.sum_support_mass.trans_ne one_ne_zero)
  D.support.sup' possible fun r => logb 2 (D.mass r / ∏ j, D.pr (· j = r j))

/-- `m` independent samples of a correlation. Each party gets its part of every sample. -/
def copies (m : ℕ) (D : Correlation k R) : Correlation k (Fin m → R) :=
  (D.iid (Fin m)).map fun sample j i => sample i j

/-- A random oblivious transfer: `(a, c)` for Alice and `(b, d)` for Bob, uniform subject to `c + d = a b`. -/
def randomOT : Correlation 2 (Bit × Bit) :=
  (unif (Fin 2 → Bit × Bit)).cond fun r => (r 0).2 + (r 1).2 = (r 0).1 * (r 1).1

/-- A multiplication triple: `(aⱼ, bⱼ, cⱼ)` for party `j`, uniform subject to `∑ cⱼ = (∑ aⱼ) (∑ bⱼ)`. -/
def triple (k : ℕ) : Correlation k (Bit × Bit × Bit) :=
  (unif (Fin k → Bit × Bit × Bit)).cond fun r => ∑ j, (r j).2.2 = (∑ j, (r j).1) * ∑ j, (r j).2.1

/-! ## Interactive protocols (Section 6.1) -/

/-- What a party has at the start: its input, its string from the dealer and its private randomness. -/
@[ext] structure Start (n : ℕ) (R Coins : Type) where
  input : Str n
  dealt : R
  coins : Coins

/-- The view of a party: what it started with and, for each round so far (latest first), the message that it
received from each party. The messages that it sent are functions of these. -/
@[ext] structure View (k n : ℕ) (R Coins M : Type) where
  start : Start n R Coins
  received : List (Fin k → M)

/-- A synchronous protocol over private channels, for `k` parties with inputs of `n` bits, strings from the dealer
in `R`, and messages in `M`. (A party also sends a message to itself, which tells it nothing and is never counted.) -/
structure Protocol (k n : ℕ) (R M : Type) where
  Coins : Type
  /-- The distribution of each party's private randomness. -/
  coins : Fin k → Law Coins
  rounds : ℕ
  /-- The next message from `i` to `j`, as a function of the view of `i`. -/
  send : (i j : Fin k) → View k n R Coins M → M
  /-- The output of each party, as a function of its final view. -/
  output : Fin k → View k n R Coins M → Bit

namespace Protocol

section
variable (π : Protocol k n R M)

/-- An execution is determined by what the parties start with. -/
abbrev Execution := Fin k → Start n R π.Coins

/-- What a party receives in the first `t` rounds. -/
def received (e : π.Execution) : ℕ → Fin k → List (Fin k → M)
  | 0, _ => []
  | t + 1, j => (fun i => π.send i j ⟨e i, received e t i⟩) :: received e t j

/-- The message from `i` to `j` in round `t`. -/
def message (e : π.Execution) (t : ℕ) (i j : Fin k) : M := π.send i j ⟨e i, π.received e t i⟩

/-- The first `t` rounds on the channel between `i` and `j`, in both directions. -/
def traffic (e : π.Execution) (t : ℕ) (i j : Fin k) : List (M × M) :=
  (List.range t).map fun s => (π.message e s i j, π.message e s j i)

/-- The transcript of the channel between `i` and `j`. -/
def channel (e : π.Execution) (i j : Fin k) : List (M × M) := π.traffic e π.rounds i j

/-- The final view of party `j`. -/
def view (e : π.Execution) (j : Fin k) : View k n R π.Coins M := ⟨e j, π.received e π.rounds j⟩

/-- The bit that party `j` outputs. -/
def result (e : π.Execution) (j : Fin k) : Bit := π.output j (π.view e j)

/-- A random execution with the correlation `D` on the inputs `x`. -/
def run (D : Correlation k R) (x : Inputs k n) : Law π.Execution := do
  let r ← D
  let c ← Law.pi π.coins
  return fun j => ⟨x j, r j, c j⟩

/-- The distribution of the joint view of the parties in `S`. -/
def viewOf (D : Correlation k R) (S : Finset (Fin k)) (x : Inputs k n) : Law (S → View k n R π.Coins M) :=
  (π.run D x).map fun e j => π.view e j

/-- The distribution of the view of `S` depends only on the inputs of `S`. -/
def LearnsNothing (D : Correlation k R) (S : Finset (Fin k)) : Prop := DependsOn (π.viewOf D S) S

/-- The distribution of the view of `S` depends only on the inputs of `S` and the value of `f`. -/
def LearnsOnly (D : Correlation k R) (S : Finset (Fin k)) (f : Fn k n) : Prop :=
  ∀ x x', (∀ j ∈ S, x j = x' j) → f x = f x' → π.viewOf D S x = π.viewOf D S x'

/-- The outputs are XOR shares of `f x`, and any `k - 1` parties together learn nothing (Definition 6.2). -/
structure ComputesShares (D : Correlation k R) (f : Fn k n) : Prop where
  correct : ∀ x, (π.run D x).pr (fun e => ∑ j, π.result e j = f x) = 1
  privacy : ∀ S : Finset (Fin k), S.card < k → π.LearnsNothing D S

end

/-- Both parties output `f x`, and neither learns more (Definition 6.1). -/
structure ComputesPrivately (π : Protocol 2 n R M) (D : Correlation 2 R) (f : Fn 2 n) : Prop where
  correct : ∀ x j, (π.run D x).pr (fun e => π.result e j = f x) = 1
  privacy : ∀ j, π.LearnsOnly D {j} f

/-- Party `j` outputs `f x` and learns no more, and the other party learns nothing (Remark 6.3). -/
structure ComputesFor (π : Protocol 2 n R M) (j : Fin 2) (D : Correlation 2 R) (f : Fn 2 n) : Prop where
  correct : ∀ x, (π.run D x).pr (fun e => π.result e j = f x) = 1
  privacy : π.LearnsOnly D {j} f
  privacy_other : ∀ i ≠ j, π.LearnsNothing D {i}

end Protocol

/-- Two parties can compute `f` with perfect security from the correlation `D`, in at least one of the three forms:
both learn the output, one of them does, or they get shares of it. -/
def TwoPartyComputable (D : Correlation 2 R) (f : Fn 2 n) : Prop :=
  ∃ (M : Type) (π : Protocol 2 n R M),
    π.ComputesPrivately D f ∨ (∃ j, π.ComputesFor j D f) ∨ π.ComputesShares D f

/-- Some protocol privately computes shares of `f` from the correlation `D`. -/
def SharesComputable (D : Correlation k R) (f : Fn k n) : Prop :=
  ∃ (M : Type) (π : Protocol k n R M), π.ComputesShares D f

/-- `g` is an XOR of some of the first `t` gates and of one bit from each party, which may be any
function of its input. -/
def IsXorOf {m : ℕ} (gate : Fin m → Fn k n) (t : ℕ) (g : Fn k n) : Prop :=
  ∃ (own : Fin k → Str n → Bit) (uses : Finset (Fin m)), (∀ s ∈ uses, s < t) ∧
    ∀ x, g x = ∑ j, own j (x j) + ∑ s ∈ uses, gate s x

/-! ## Two parties who call an ideal OT

The paper counts random OTs that are dealt in advance. This is the other usual model, the OT-hybrid model. -/

/-- A party's input and randomness, both parties' messages in each round so far, and the bits that the party has
received from OTs (latest first). -/
@[ext] structure HybridView (n : ℕ) (Coins M : Type) where
  input : Str n
  coins : Coins
  messages : List (Fin 2 → M)
  transferred : List Bit

/-- In each round the two parties exchange messages, and may also call one 1-out-of-2 OT of bits. -/
structure HybridProtocol (n : ℕ) (M : Type) where
  Coins : Type
  coins : Fin 2 → Law Coins
  rounds : ℕ
  send : Fin 2 → HybridView n Coins M → M
  /-- The earlier messages decide whether the round has an OT, and who is its sender. This loses nothing: both
  parties know of a call, so they can announce it first. -/
  sender : List (Fin 2 → M) → Option (Fin 2)
  /-- The two bits that a party offers when it is the sender. -/
  offer : Fin 2 → HybridView n Coins M → Bit → Bit
  /-- Which of them a party asks for when it is the receiver. -/
  choice : Fin 2 → HybridView n Coins M → Bit
  output : Fin 2 → HybridView n Coins M → Bit

namespace HybridProtocol

variable (π : HybridProtocol n M)

/-- The view of party `j` after `t` rounds. The other party is `j + 1`. -/
def view (x : Inputs 2 n) (c : Fin 2 → π.Coins) : ℕ → Fin 2 → HybridView n π.Coins M
  | 0, j => ⟨x j, c j, [], []⟩
  | t + 1, j =>
    let v := view x c t
    let got := if π.sender (v j).messages = some (j + 1) then [π.offer (j + 1) (v (j + 1)) (π.choice j (v j))] else []
    ⟨x j, c j, (fun i => π.send i (v i)) :: (v j).messages, got ++ (v j).transferred⟩

/-- The distribution of the two final views. -/
def views (x : Inputs 2 n) : Law (Fin 2 → HybridView n π.Coins M) := (Law.pi π.coins).map fun c => π.view x c π.rounds

/-- Both parties output `f x`, neither learns more, and no execution makes more than `m` calls. -/
structure ComputesPrivately (m : ℕ) (f : Fn 2 n) : Prop where
  correct : ∀ x j, (π.views x).pr (fun v => π.output j (v j) = f x) = 1
  privacy : ∀ j x x', x j = x' j → f x = f x' → (π.views x).map (· j) = (π.views x').map (· j)
  calls : ∀ x, ∀ v ∈ (π.views x).support, (v 0).transferred.length + (v 1).transferred.length ≤ m

/-- Party `j` outputs `f x` and learns no more, and the other party learns nothing. -/
structure ComputesFor (m : ℕ) (j : Fin 2) (f : Fn 2 n) : Prop where
  correct : ∀ x, (π.views x).pr (fun v => π.output j (v j) = f x) = 1
  privacy : ∀ x x', x j = x' j → f x = f x' → (π.views x).map (· j) = (π.views x').map (· j)
  privacy_other : ∀ i ≠ j, ∀ x x', x i = x' i → (π.views x).map (· i) = (π.views x').map (· i)
  calls : ∀ x, ∀ v ∈ (π.views x).support, (v 0).transferred.length + (v 1).transferred.length ≤ m

/-- The outputs are XOR shares of `f x`, and neither party learns anything. -/
structure ComputesShares (m : ℕ) (f : Fn 2 n) : Prop where
  correct : ∀ x, (π.views x).pr (fun v => ∑ j, π.output j (v j) = f x) = 1
  privacy : ∀ j x x', x j = x' j → (π.views x).map (· j) = (π.views x').map (· j)
  calls : ∀ x, ∀ v ∈ (π.views x).support, (v 0).transferred.length + (v 1).transferred.length ≤ m

end HybridProtocol

/-- Some protocol computes `f` privately with at most `m` calls to an ideal OT, and both parties learn the output. -/
def ComputableWithOTCalls (m : ℕ) (f : Fn 2 n) : Prop := ∃ (M : Type) (π : HybridProtocol n M), π.ComputesPrivately m f

/-- The same in at least one of the three forms: both learn the output, one of them does, or they get shares of it. -/
def HybridComputable (m : ℕ) (f : Fn 2 n) : Prop :=
  ∃ (M : Type) (π : HybridProtocol n M), π.ComputesPrivately m f ∨ (∃ j, π.ComputesFor m j f) ∨ π.ComputesShares m f

/-! ## Three parties with no setup (Section 9) -/

namespace Protocol

/-- A random execution in which Alice has `x 0` and Bob has `x 1`. The dealer hands out nothing, and Carol, who has
no input, always starts with the zero string. -/
def plainRun (π : Protocol 3 n Unit M) (x : Inputs 2 n) : Law π.Execution :=
  π.run (Law.pure fun _ => ()) ![x 0, x 1, 0]

/-- Carol outputs `f x` and learns no more, and Alice and Bob learn nothing (Definition 9.1). -/
structure ComputesForCarol (π : Protocol 3 n Unit M) (f : Fn 2 n) : Prop where
  correct : ∀ x, (π.plainRun x).pr (fun e => π.result e 2 = f x) = 1
  alice : ∀ x x', x 0 = x' 0 → (π.plainRun x).map (π.view · 0) = (π.plainRun x').map (π.view · 0)
  bob : ∀ x x', x 1 = x' 1 → (π.plainRun x).map (π.view · 1) = (π.plainRun x').map (π.view · 1)
  carol : ∀ x x', f x = f x' → (π.plainRun x).map (π.view · 2) = (π.plainRun x').map (π.view · 2)

/-- The entropy of a function of the execution, when the inputs are uniform. -/
def H {α : Type} (π : Protocol 3 n Unit M) (W : π.Execution → α) : ℝ :=
  (((unif (Inputs 2 n)).bind π.plainRun).map W).entropy

/-- Each message is a word of a prefix-free code that is determined by the sender, the receiver and the earlier
rounds on their channel. So silence cannot be used as a signal. -/
def HasPrefixFreeMessages (π : Protocol 3 n Unit (List Bit)) : Prop :=
  ∀ i j, i ≠ j → ∃ code : List (List Bit × List Bit) → Set (List Bit),
    (∀ earlier, IsAntichain List.IsPrefix (code earlier)) ∧
    ∀ x, ∀ e ∈ (π.plainRun x).support, ∀ t < π.rounds, π.message e t i j ∈ code (π.traffic e t i j)

/-- The number of bits sent on all channels together. -/
def bitsSent (π : Protocol k n R (List Bit)) (e : π.Execution) : ℕ :=
  ∑ i, ∑ j with j ≠ i, ∑ t ∈ Finset.range π.rounds, (π.message e t i j).length

end Protocol

/-! ## Private simultaneous messages (Definitions 10.1 and 11.1) -/

/-- The parties share randomness, and each sends one message to a referee, who decodes the output. -/
structure PSM (k n : ℕ) where
  /-- The finite set of messages of each party. -/
  Msg : Fin k → Type
  [finite : ∀ i, Finite (Msg i)]
  Rand : Type
  /-- The distribution of the common randomness. -/
  rand : Law Rand
  enc : ∀ i, Str n → Rand → Msg i
  dec : (∀ i, Msg i) → Bit

namespace PSM

attribute [instance] finite

variable (π : PSM k n)

/-- The distribution of what the referee sees. -/
def messages (x : Inputs k n) : Law (∀ i, π.Msg i) := π.rand.map fun r i => π.enc i (x i) r

/-- The length in bits of the message of party `i`. -/
def length (i : Fin k) : ℝ := logb 2 (Nat.card (π.Msg i))

/-- The communication complexity. -/
def communication : ℝ := ∑ i, π.length i

/-- The protocol has correctness error `δ`. -/
def Correct (f : Fn k n) (δ : ℝ) : Prop := ∀ x, (π.messages x).pr (π.dec · ≠ f x) ≤ δ

/-- The protocol has privacy error `ε`. -/
def Private (f : Fn k n) (ε : ℝ) : Prop :=
  ∃ simulated : Bit → Law (∀ i, π.Msg i), ∀ x, statDist (π.messages x) (simulated (f x)) ≤ ε

/-- The protocol is always right, and which messages are *possible* depends only on the output. -/
def WeaklyPrivate (f : Fn k n) : Prop :=
  π.Correct f 0 ∧ ∀ x x', f x = f x' → (π.messages x).support = (π.messages x').support

end PSM

end CostOfPrivacy
