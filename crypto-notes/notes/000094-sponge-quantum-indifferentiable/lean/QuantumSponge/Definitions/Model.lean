import Shared.Quantum.Definitions.Queries
import Shared.Probability.Definitions

/-! # Quantum indifferentiability from a random oracle

A distinguisher has two interfaces. It *calls* a party, which is the primitive in the real world and the simulator in the
ideal world. It also makes *hash queries*, to the construction in the real world and to a random oracle in the ideal world. -/

noncomputable section
namespace QuantumSponge
open Matrix Shared.Quantum
open scoped Kronecker

/-- A bit. Addition is XOR. -/
abbrev Bit : Type := ZMod 2

/-- A string of `n` bits. -/
abbrev Word (n : ℕ) : Type := Fin n → Bit

/-! ## Parties and distinguishers -/

/-- Something that answers calls on the register `Q` and keeps a private quantum memory, which may grow from call to call.
Its behavior depends on an oracle `k : K`. -/
structure Party (K Q : Type) : Type 1 where
  /-- The memory after `t` calls. -/
  Memory : ℕ → Type
  [fintype : ∀ t, Fintype (Memory t)]
  [decidableEq : ∀ t, DecidableEq (Memory t)]
  start : Memory 0
  call : K → ∀ t, Matrix (Q × Memory (t + 1)) (Q × Memory t) ℂ

attribute [instance] Party.fintype Party.decidableEq

/-- A party whose memory does not grow. -/
@[reducible] def Party.fixed {K Q M : Type} [Fintype M] [DecidableEq M] (start : M) (call : K → ℕ → Op (Q × M)) : Party K Q :=
  { Memory := fun _ => M, start, call }

/-- A party without a memory, which applies |z, a⟩ ↦ |z, a + answer φ z⟩. -/
@[reducible] def Party.oracle {Φ Z A : Type} [DecidableEq Z] [DecidableEq A] [AddCommGroup A] (answer : Φ → Z → A) :
    Party Φ (Z × A) :=
  .fixed () fun φ _ => standardOracle (answer φ) ⊗ₖ 1

/-- What remains to be done by a distinguisher that holds the register `W` (Definition 7.2). It calls a party on a register
`Q`, and makes hash queries of the kinds `κ : Kind` on registers `R κ`. A whole distinguisher starts with `W = Unit`. -/
inductive Distinguisher (Q : Type) [Fintype Q] {Kind : Type} (R : Kind → Type) [∀ κ, Fintype (R κ)] :
    (W : Type) → [Fintype W] → Type 1
  | output {W : Type} [Fintype W] (b : Bool) : Distinguisher Q R W
  /-- A general measurement, whose outcome `i` decides how to go on. With a single outcome it is a unitary, or an isometry that
  adds ancillas. -/
  | measure {W W' ι : Type} [Fintype W] [Fintype W'] [Fintype ι] (M : ι → Matrix W' W ℂ)
      (complete : ∀ ψ, ∑ i, normSq (M i *ᵥ ψ) = normSq ψ) (next : ι → Distinguisher Q R W') : Distinguisher Q R W
  | call {W : Type} [Fintype W] (next : Distinguisher Q R (Q × W)) : Distinguisher Q R (Q × W)
  | hash {W : Type} [Fintype W] (κ : Kind) (next : Distinguisher Q R (R κ × W)) : Distinguisher Q R (R κ × W)

/-- Applies `V` to the first and the last of three registers. -/
def applyOuter {Q W M M' : Type} [Fintype Q] [Fintype M] (V : Matrix (Q × M') (Q × M) ℂ) (ψ : Ket ((Q × W) × M)) :
    Ket ((Q × W) × M') :=
  fun x => (V *ᵥ fun y => ψ ((y.1, x.1.2), y.2)) (x.1.1, x.2)

namespace Distinguisher
variable {K Q Kind : Type} [Fintype Q] {R : Kind → Type} [∀ κ, Fintype (R κ)]

/-- The largest total cost over all sequences of outcomes, given the cost of a call and of each kind of hash query. -/
def cost (perCall : ℕ) (perHash : Kind → ℕ) : {W : Type} → [Fintype W] → Distinguisher Q R W → ℕ
  | _, _, output _ => 0
  | _, _, measure _ _ next => Finset.univ.sup fun i => (next i).cost perCall perHash
  | _, _, call next => perCall + next.cost perCall perHash
  | _, _, hash κ next => perHash κ + next.cost perCall perHash

/-- The probability of the output `b`, when `S` with the oracle `k` answers the calls and `O κ` answers the hash queries, if after
`t` calls the distinguisher and `S` are in the joint state `ψ`. States are not renormalized after a measurement. -/
def probFrom (S : Party K Q) (k : K) (O : ∀ κ, Op (R κ)) (b : Bool) :
    {W : Type} → [Fintype W] → Distinguisher Q R W → ∀ t, Ket (W × S.Memory t) → ℝ
  | _, _, output b', _, ψ => if b' = b then normSq ψ else 0
  | _, _, measure M _ next, t, ψ => ∑ i, (next i).probFrom S k O b t (M i ⊗ₖ 1 *ᵥ ψ)
  | _, _, call next, t, ψ => next.probFrom S k O b (t + 1) (applyOuter (S.call k t) ψ)
  | _, _, hash κ next, t, ψ => next.probFrom S k O b t (applyOuter (O κ ⊗ₖ 1) ψ)

/-- The probability of the output 1. -/
def acceptance (D : Distinguisher Q R Unit) (S : Party K Q) (k : K) (O : ∀ κ, Op (R κ)) : ℝ :=
  D.probFrom S k O true 0 (ket ((), S.start))

end Distinguisher

/-! ## Hash functions and random oracles -/

/-- A hash function: `H (M, i)` is bit `i` of the hash of `M`, counting from 0. -/
abbrev Hash (Msg : Type) : Type := Msg × ℕ → Bit

/-- The distribution of a random oracle: all its bits are uniform and independent. -/
abbrev randomOracle (Msg : Type) : MeasureTheory.Measure (Hash Msg) := .infinitePi fun _ => ProbabilityTheory.uniformOn .univ

variable {Φ Q Msg : Type} [Fintype Q] [DecidableEq Q] [DecidableEq Msg]

/-- A kind of hash query is a finite set `T` of requests `(M, n)`, each for the first `n` bits of a hash. The query acts on a
superposition of these requests and on a response register (Definition 10.3). -/
abbrev HashRegister (T : Finset (Msg × ℕ)) : Type := T × Word (T.sup Prod.snd)

/-- The hash query adds the requested bits to the response. The hash of `M` has only `length M` bits. -/
def hashQuery (length : Msg → ℕ∞) (H : Hash Msg) (T : Finset (Msg × ℕ)) : Op (HashRegister T) :=
  standardOracle fun u i => if i.val < u.val.2 ∧ i.val < length u.val.1 then H (u.val.1, i) else 0

/-! ## Simulators -/

/-- One algorithm applies `V k` by means of `n` queries to `O k`, whatever `k` is. The input and the output lie in its
workspace in two fixed ways, `enter` and `leave`. -/
def UsesQueries {K F In Out : Type} [Fintype F] [DecidableEq F] [DecidableEq In] [Fintype Out] [DecidableEq Out]
    (O : K → Op F) (V : K → Matrix Out In ℂ) (n : ℕ) : Prop :=
  ∃ (w : ℕ) (enter : Matrix (F × Fin w) In ℂ) (leave : Matrix (F × Fin w) Out ℂ) (U : ℕ → Op (F × Fin w)),
    IsIsometry enter ∧ IsIsometry leave ∧ (∀ s, IsUnitary (U s)) ∧
    ∀ k, evolve (fun s => U s * O k ⊗ₖ 1) n * enter = leave * V k

/-- A party that learns about the hash function only by hash queries, each of which it may leave unused. It does not see those
of the distinguisher. (A `Shared.Quantum.Simulator` has registers of a fixed size, so a single one cannot serve every cost.) -/
structure Simulator (Q : Type) [Fintype Q] [DecidableEq Q] (length : Msg → ℕ∞) : Type 1 extends Party (Hash Msg) Q where
  /-- The number of hash queries in call `t`, counting from 0. -/
  queries : ℕ → ℕ
  /-- Their kind. -/
  requests : ℕ → Finset (Msg × ℕ)
  usesQueries : ∀ t, UsesQueries (fun H => either (1 : Op Unit) (hashQuery length H (requests t))) (fun H => call H t) (queries t)

/-! ## The two worlds -/

/-- A way to build a hash function from a primitive `φ : Φ`. -/
structure Mode (Φ Msg : Type) : Type where
  hash : Φ → Hash Msg
  /-- The number of output bits, which may be infinite. -/
  length : Msg → ℕ∞
  /-- The number of evaluations of the primitive that give the first `n` bits of the hash of `M`. -/
  evaluations : Msg × ℕ → ℕ

/-- A hash query costs as much as the most expensive request that it admits. -/
def Mode.cost (C : Mode Φ Msg) (T : Finset (Msg × ℕ)) : ℕ := T.sup C.evaluations

/-- A whole distinguisher, with hash queries for messages in `Msg`. -/
abbrev HashDistinguisher (Q Msg : Type) [Fintype Q] : Type 1 := Distinguisher Q (HashRegister (Msg := Msg)) Unit

/-- The real world: `φ` is uniform, the hash function is built from it, and `P` has access to it. -/
def pReal [Finite Φ] [Nonempty Φ] (C : Mode Φ Msg) (P : Party Φ Q) (D : HashDistinguisher Q Msg) : ℝ :=
  (unif Φ).ex fun φ => D.acceptance P φ (hashQuery C.length (C.hash φ))

/-- The ideal world: the hash function is a random oracle, and `S` has access to it. A run reads finitely many of its bits, so the
integral exists (`pIdeal_eq_mean` in Sanity.lean). -/
def pIdeal {length : Msg → ℕ∞} (S : Simulator Q length) (D : HashDistinguisher Q Msg) : ℝ :=
  ∫ H, D.acceptance S.toParty H (hashQuery length H) ∂randomOracle Msg

/-- θ = q √((q + 4) / 2^c). -/
def theta (c q : ℕ) : ℝ := q * √((q + 4) / 2 ^ c)

/-- The two bounds of the paper, for the probabilities `p` and `p'`, the capacity `c` and the cost `q`. -/
def WithinBounds (c q : ℕ) (p p' : ℝ) : Prop := |√p - √p'| ≤ 12 * theta c q ∧ |p - p'| ≤ 15 * theta c q

variable {Z : Type} {b : ℕ} [Finite Φ] [Nonempty Φ] [Fintype Z] [DecidableEq Z]

/-- `S` stands in for the primitive that has the given answers, and keeps all distinguishers, of every cost, within the bounds.
Each of its calls makes at most `queries` hash queries, none of which costs more than the number of calls so far. -/
def Simulates (answer : Φ → Z → Word b) (C : Mode Φ Msg) (S : Simulator (Z × Word b) C.length) (capacity queries : ℕ) : Prop :=
  (∀ t, S.queries t ≤ queries ∧ C.cost (S.requests t) ≤ t + 1) ∧
    ∀ (q : ℕ) (D : HashDistinguisher (Z × Word b) Msg), D.cost 1 C.cost ≤ q →
      WithinBounds capacity q (pReal C (.oracle answer) D) (pIdeal S D)

/-- `C` is indifferentiable from a random oracle, with the bounds for the given capacity. -/
def Indifferentiable (answer : Φ → Z → Word b) (C : Mode Φ Msg) (capacity queries : ℕ) : Prop :=
  ∃ S, Simulates answer C S capacity queries

end QuantumSponge
