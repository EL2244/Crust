import LogDepthKeys.Basic
import LogDepthKeys.Protocol.AffineIn
import LogDepthKeys.Circuits.Conversation
import LogDepthKeys.Circuits.Computes
import LogDepthKeys.Chain.Links

/-!
# The position between two stages (Section 3.3)

Between two stages one party knows a string, the secret, and the other has a formula for it that it has no time to
evaluate. The protocol is built by four operations on such positions: start, apply a decoder, transfer, and encode the
messages. This file has the first two, and the three properties that all four preserve. In the end these become the
three parts of Theorem 6.1.

* (a) Every message is an affine function of the earlier ones.
* (b) The execution can be sampled backwards from labels, so that it disguises the input `z`.
* (c) An eavesdropper who does all the work that the parties put off finds the secret.

The paper proves these for the whole protocol at once. Here they are carried along from one stage to the next.
-/

noncomputable section

namespace LogDepthKeys

open Complexity Matrix

variable {Z J J' : Type} [Fintype Z] [Fintype J] [Fintype J'] {D D' m m' n k e : ℕ} {ε ε' : ℝ}

namespace Conversation

variable (C : Conversation)

def size : ℕ := Fintype.card C.Coin + Fintype.card C.Bit

/-- Each bit is an affine function of the earlier messages, with coefficients of depth `D` in the sender's coins. In the
first `encoded` messages it has a single term. In the others it may have `2 ^ D`. -/
def IsAffine (D encoded : ℕ) : Prop :=
  ∀ i, AffineIn (C.coinsOf (C.sender (C.turn i))) D (C.heard (C.turn i)) (if C.turn i < encoded then 0 else D)
    (C.transcript · i)

variable {C} in
theorem IsAffine.mono (h : C.IsAffine D m) (hD : D ≤ D') : C.IsAffine D' m :=
  fun i => (h i).mono hD (by split_ifs <;> omega)

/-! ## Transcripts that the reduction can make -/

/-- A transcript that is an affine function of `z`. Only the messages `0, …, last` depend on `z`. -/
structure Template (Z : Type) (last : ℕ) where
  row : C.Bit → Z → F2
  constant : C.Bit → F2
  row_eq_zero : ∀ i, last < C.turn i → row i = 0

variable {C} in
def Template.fill (T : C.Template Z m) (z : Z → F2) : C.Bit → F2 := fun i => T.row i ⬝ᵥ z + T.constant i

/-- With no knowledge of `z`, one can draw a template that gives a sample from `μ z` when `z` is filled in. -/
def RandomAffine (last : ℕ) (μ : (Z → F2) → Law (C.Bit → F2)) : Prop :=
  ∃ ν : Law (C.Template Z last), ∀ z, ν.map (·.fill z) = μ z

namespace RandomAffine

variable {C} {C' : Conversation}

theorem of_template {t : (Z → F2) → C.Bit → F2} (T : C.Template Z m) (h : ∀ z, T.fill z = t z) :
    C.RandomAffine m fun z => .pure (t z) :=
  ⟨.pure T, fun z => congrArg Law.pure (h z)⟩

/-- The reduction may first draw anything that does not depend on `z`. -/
theorem mixture {σ : Type} (ρ : Law σ) {μ : σ → (Z → F2) → Law (C.Bit → F2)} (h : ∀ s, C.RandomAffine m (μ s)) :
    C.RandomAffine m fun z => ρ.bind fun s => μ s z := by
  choose ν hν using h
  exact ⟨ρ.bind ν, fun z => by simp only [Law.bind_map, hν]⟩

/-- It may go on from the template that it has drawn. -/
theorem bind {μ : (Z → F2) → Law (C.Bit → F2)} (h : C.RandomAffine m μ) (next : (C.Bit → F2) → Law (C'.Bit → F2))
    (h' : ∀ T : C.Template Z m, C'.RandomAffine m' fun z => next (T.fill z)) :
    C'.RandomAffine m' fun z => (μ z).bind next := by
  obtain ⟨ν, hν⟩ := h
  simpa only [← hν, Law.map_bind] using mixture ν h'

end RandomAffine

end Conversation

/-! ## Positions -/

/-- A conversation, after which the party `knower` knows a secret string. The other party could compute `copy`, which is
almost always the same string. -/
structure Position (J : Type) extends Conversation where
  knower : Party
  secret : (Coin → F2) → J → F2
  copy : (Coin → F2) → J → F2

namespace Position

section
variable (P : Position J)

/-- What the formulas of the other party may read: the transcript, and values of depth `k` in its own coins. -/
def available (k : ℕ) : Set ((P.Coin → F2) → F2) := P.prepared P.knower.other k ∪ P.heard P.messages

/-- The joint distribution of the transcript, the secret and the copy. -/
def outcome : Law ((P.Bit → F2) × (J → F2) × (J → F2)) := law fun r => (P.transcript r, P.secret r, P.copy r)

/-- An outcome in reverse order: the secret is uniform, the copy is right, and the transcript is drawn afterwards. -/
def ideal {T : Type} (history : (J → F2) → Law T) : Law (T × (J → F2) × (J → F2)) :=
  (unif (J → F2)).bind fun a => (history a).map (·, a, a)

/-- Up to the distance `ε`, the outcome can be sampled in reverse order. If the secret is described as labels of the
`ψ j` at the input `z`, then the transcript is a random affine function of `z`. -/
def SamplesBackwards (ψ : J → (Z → F2) → F2) (last : ℕ) (ε : ℝ) : Prop :=
  ∃ history, Close ε P.outcome (ideal history) ∧ ∀ pairs, P.RandomAffine last fun z => history (labels ψ pairs z)

/-- A circuit of the given size and depth computes the secret from the transcript, except with probability `ε`. -/
def Breakable (size depth : ℕ) (ε : ℝ) : Prop :=
  ∃ guess, Circ (bitsOf P.transcript) size depth (bitsOf guess) ∧
    ((unif (P.Coin → F2)).pr fun r => guess r ≠ P.secret r) ≤ ε

/-- What holds after every stage, once the first `encoded` messages have been encoded. Each message adds `2 ^ D` to the
sizes, and `D` to the depth of the attack. The depth of the parties' preparations does not grow. -/
structure Invariant (ψ : J → (Z → F2) → F2) (D encoded : ℕ) (ε : ℝ) : Prop where
  /-- The secret consists of coins of the knower, who has therefore had it from the start. -/
  known : ∀ j, (P.secret · j) ∈ P.coinsOf P.knower
  small : P.size ≤ P.messages * 2 ^ D
  affine : P.IsAffine D encoded
  /-- As long as nothing is encoded, only the very first message depends on `z`. -/
  backwards : P.SamplesBackwards ψ encoded ε
  attack : P.Breakable (P.messages * 2 ^ D) (P.messages * D) ε

end

variable {P : Position J} {ψ : J → (Z → F2) → F2}

section
omit [Fintype J]

theorem available_mono (h : k ≤ e) : P.available k ⊆ P.available e :=
  Set.union_subset_union_left _ fun _ hf => HasDepth.mono hf h

theorem mem_available {f : (P.Coin → F2) → F2} (h : HasDepth (P.available k) 0 f) : f ∈ P.available k := by
  cases h with
  | input h => exact h
  | const c => exact .inl (.const c)

theorem Breakable.mono {n' k' : ℕ} (h : P.Breakable n k ε) (hn : n ≤ n') (hk : k ≤ k') (hε : ε ≤ ε') :
    P.Breakable n' k' ε' :=
  h.imp fun _ h => ⟨h.1.mono hn hk, h.2.trans hε⟩

end

theorem Invariant.mono (h : P.Invariant ψ D m ε) (hD : D ≤ D') (hε : ε ≤ ε') : P.Invariant ψ D' m ε' :=
  have more := Nat.mul_le_mul_left P.messages (Nat.pow_le_pow_right two_pos hD)
  { known := h.known
    small := h.small.trans more
    affine := h.affine.mono hD
    backwards := h.backwards.imp fun _ h => ⟨h.1.mono hε, h.2⟩
    attack := h.attack.mono more (Nat.mul_le_mul_left _ hD) hε }

/-! ## The first message -/

variable (J) in
/-- The party `p` publishes its first string as it is. -/
abbrev start (p : Party) : Position J where
  Coin := J
  Bit := J
  owner _ := p
  messages := 1
  sender _ := p
  turn _ := 0
  turn_lt _ := Nat.one_pos
  transcript r := r
  knower := p
  secret r := r
  copy r := r

/-- The reduction can publish labels of linear forms, since they are affine in `z`. -/
theorem invariant_start (p : Party) (linear : ∀ j, ∃ c : Z → F2, ∀ z, ψ j z = c ⬝ᵥ z)
    (few : Fintype.card J ≤ 2 ^ k) : (start J p).Invariant ψ (k + 1) 0 0 where
  known j := ⟨j, rfl, rfl⟩
  small := (Size.add few few (by omega)).trans (Nat.one_mul _).ge
  affine i := .of_hasDepth (.input ⟨i, rfl, rfl⟩)
  backwards := by
    choose c hc using linear
    refine ⟨Law.pure, .refl _, fun pairs => ?_⟩
    exact .of_template ⟨fun j => (pairs j).1 • c j, fun j => (pairs j).2, nofun⟩ fun z =>
      funext fun j => by simp [Conversation.Template.fill, labels, hc]
  attack := ⟨fun r => r, .of_subset subset_rfl, by simp⟩

/-! ## Applying a decoder -/

/-- The knower applies the decoder `d` to its string, and the other party adds `d` to its formula. Nothing is sent. -/
abbrev decode (P : Position J) (d : (J → F2) → J' → F2) : Position J' where
  toConversation := P.toConversation
  knower := P.knower
  secret r := d (P.secret r)
  copy r := d (P.copy r)

variable {d : (J → F2) → J' → F2}

/-- Going backwards, one step of garbling describes a uniform preimage under `d`. -/
theorem SamplesBackwards.decode {ψ' : J' → (Z → F2) → F2} (h : P.SamplesBackwards ψ m ε) (link : IsLink ψ' ψ d) :
    (P.decode d).SamplesBackwards ψ' m ε := by
  obtain ⟨history, close, affine⟩ := h
  obtain ⟨preimage, uniform, garble⟩ := link
  refine ⟨fun a => (preimage a).bind history, ?_, fun pairs => ?_⟩
  · have reorder : ideal (fun a => (preimage a).bind history) = (ideal history).map fun (t, x, x') => (t, d x, d x') :=
      congrArg (Law.bind · fun s : _ × _ => (history s.2).map (·, s.1, s.1)) uniform.symm
    rw [reorder]
    exact close.map fun (t, x, x') => (t, d x, d x')
  · obtain ⟨newPairs, describe⟩ := garble pairs
    simpa only [← describe, Law.map_bind] using Conversation.RandomAffine.mixture newPairs affine

omit [Fintype J] in
/-- Eve applies the decoder too, but she has to wait for its input. -/
theorem Breakable.decode (h : P.Breakable n k ε) (shallow : ∀ j, HasDepth (coords J) e (d · j)) :
    (P.decode d).Breakable (n + Fintype.card J' * 2 ^ e) (k + e) ε := by
  obtain ⟨guess, circuit, right⟩ := h
  refine ⟨fun r => d (guess r), .comp (.range fun j => ?_) circuit,
    le_trans (Law.pr_mono _ fun r => mt (congrArg d)) right⟩
  exact ((shallow j).comap guess (Set.forall_mem_range.2 (mem_bitsOf guess))).circ

end Position

end LogDepthKeys
