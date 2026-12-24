import ConcreteGap.Extraction.Defs

/-!
# Chains of seeds

Once the messages are fixed, the key is the last of a chain of seeds. Each seed names a sample of the public string,
and the sample is hashed to the next seed. This file says what the proof of security needs to know about such a chain.
Stages are numbered from 0, and stage `j` turns seed `j` into seed `j + 1`.
-/

noncomputable section
namespace ConcreteGap
open Complexity Finset

/-- The seed of stage `j` consists of a sampler seed of `a j` bits, a hash seed of `b j` bits, and an offset that is added
to the next sampler seed. -/
abbrev Seed (a b : ℕ → ℕ) (j : ℕ) : Type := (Fin (a j) → F2) × (Fin (b j) → F2) × (Fin (a (j + 1)) → F2)

/-- A chain of look-ups in a public string whose bits are indexed by `T`. -/
structure SeedChain (T : Type) (a b : ℕ → ℕ) : Type 1 where
  /-- What a stage has to know about the earlier ones. -/
  State : Type
  start : State
  advance : ∀ j, State → (Fin (a j) → F2) → State
  /-- The bits that a sampler seed names. -/
  sampled : ∀ j, (Fin (a j) → F2) → Finset T
  /-- The bits that earlier stages have spoiled for this one. -/
  excluded : ℕ → State → Finset T
  /-- The next seed, before the offset is added. -/
  digest : ∀ j, State → (Fin (a j) → F2) → (Fin (b j) → F2) → (T → F2) → Seed a b (j + 1)

namespace SeedChain
variable {T : Type} {a b : ℕ → ℕ} (c : SeedChain T a b)

/-- The seed that stage `j` would compute from the seed `u`. -/
def next (j : ℕ) (s : c.State) (u : Seed a b j) (t : T → F2) : Seed a b (j + 1) :=
  ((c.digest j s u.1 u.2.1 t).1 + u.2.2, (c.digest j s u.1 u.2.1 t).2)

/-- The state and the seed at the start of each stage. -/
def run (σ : Seed a b 0) (t : T → F2) : ∀ j, c.State × Seed a b j
  | 0 => (c.start, σ)
  | j + 1 => (c.advance j (run σ t j).1 (run σ t j).2.1, c.next j (run σ t j).1 (run σ t j).2 t)

/-- The state at the start of stage `j`. -/
abbrev state (j : ℕ) (σ : Seed a b 0) (t : T → F2) : c.State := (c.run σ t j).1

/-- The seed of stage `j`. -/
abbrev seed (j : ℕ) (σ : Seed a b 0) (t : T → F2) : Seed a b j := (c.run σ t j).2

/-- The chain has `K` stages, which read only what they say. -/
structure HasStages (K : ℕ) : Prop where
  /-- A stage reads only the sampled bits. -/
  reads_sampled : ∀ j < K, ∀ s π h t t', (∀ i ∈ c.sampled j π, t' i = t i) → c.digest j s π h t' = c.digest j s π h t
  /-- The excluded bits contain all that the earlier stages have read. -/
  excluded_settle : ∀ j < K, ∀ σ t t', (∀ i ∈ c.excluded j (c.state j σ t), t' i = t i) → c.run σ t' j = c.run σ t j
  /-- The last sampler seed is the key, and samples nothing. -/
  sampled_last : ∀ π, c.sampled K π = ∅
  /-- The last seed has no other parts. -/
  seed_last : b K = 0 ∧ a (K + 1) = 0

/-- Stage `j` is an extractor. Suppose that the public string is uniform on a set of at least `2 ^ H` strings that agree on
the excluded bits. Then, on average over an independent seed, no digest is more than `1 + ι` times as likely as it should
be, up to an error. The error may be large on a few exceptional strings, and its mean over all strings is at most `ε`. -/
def Extracts [Finite T] (j : ℕ) (ι H ε : ℝ) : Prop :=
  ∃ error : (T → F2) → ℝ, (∀ t, 0 ≤ error t) ∧ (unif _).ex error ≤ ε ∧
    ∀ σ t (A : Finset (T → F2)) (hA : A.Nonempty), (2 : ℝ) ^ H ≤ #A →
      (∀ t' ∈ A, ∀ i ∈ c.excluded j (c.state j σ t), t' i = t i) →
      ((unif _).ex fun π => (unif _).ex fun h =>
        excess ((unifOn A hA).map (c.digest j (c.state j σ t) π h)) ((1 + ι) / Fintype.card (Seed a b (j + 1)))) ≤
        (unifOn A hA).ex error

end SeedChain
end ConcreteGap
