import ShannonKEM.Quantum.Simulation.FrozenRuns
import ShannonKEM.Quantum.Simulation.Runs
import ShannonKEM.Quantum.Simulation.Staging
/-!
# The cost of running the attacker

The runs of the key steps and the slot steps play a whole game with the attacker. This file shows that a
quantum program can do so, and counts its cost. The difficulty is that she may ask for the rows of the
matrix in superposition, and these hold the solver's instance. The details are in the folder `Simulation`:

* `Tags`: the solver hides each message in its tag, so that it can decapsulate.
* `Freezing`: all runs agree on the few hash values from which the table is made. On average a run still
  performs the test (`FrozenRuns`).
* `HashQuery`: a query is answered from one entry of the table, with three queries to the solver's own
  random function.
* `LookUp`: a run that is alone has the whole table wired into a circuit, which takes thousands of times
  the gates of a hash query.
* `SharedLookUp`: millions of runs in lock step can sort their queries together with the table, at a few
  times the gates of a hash query for each. Their tables differ only by terms of low rank (`RunTerms`),
  which cost little in a slot step, and as much as 360 hash queries in a key step.
* `Staging` and `Runs`: each run prepares its game and runs the attacker. The runs of a batch are one
  program (`LockStep`), and the batches follow one another, each with the depth of one run (`SolverProgram`).
-/
noncomputable section
namespace ShannonKEM.KEM
open Classical Sum Function Params Simulation
set_option exponentiation.threshold 600
variable {B Block : Type} {L : QuantumLevel} {S u width w ν ω μ chunks share : ℕ} {r : Resources}
  {f : L.Observer S}

/-- In batches of `ν`, a run of the test costs no more than an observer with the resources `r`, if each query
in superposition counts as `A` gates in `Lq` layers. So as many runs as the assumption allows for do not
help to decode. Classically, a run pays 600 times the price of each query, 2^15 steps to issue a gate, and
3 · 2^67 steps for preparation. Its label has 396 bits. -/
def Affordable (r : Resources) (ν : ℕ) (A Lq : ℕ) (test : Bits B → ℝ) : Prop :=
  let gates := r.plainGates + A * r.queries
  let steps := r.steps + 600 * r.asked + 2 ^ 15 * A * r.queries + 3 * 2 ^ 67
  ∀ (p : SD) (Ξ W maxDepth N depth : ℝ), p.IsQuantumHard Ξ W maxDepth → N ≤ 2 ^ 396 →
    min (r.depth * Lq / 194) (r.plainGates + Lq * r.queries) ≤ depth → depth ≤ maxDepth →
    N * gates * max depth (2 ^ 40) ≤ Ξ → N * steps ≤ W → p.IsHardInBatches test ν N

namespace QuantumLevel
variable (L)

/-- The rows fill this many times 128 groups of 128 blocks. -/
def workers : ℕ :=
  ((L.params.k + L.params.slots + 127) / 128 * ((L.params.k + L.params.ℓA + 1087) / 1088) + 127) / 128

/-- The gates with which a run that is alone answers one query in superposition: the look-up of a block,
that of `S` challenges, and three queries to its own random function with some small circuits. -/
def queryGates (S : ℕ) : ℕ := 1231400 * (L.workers + 8) + 2130 * S + 605000

/-- The table for `S` challenges fits into the chunks of a network for `2^ω` runs. If an entry has `y` bits,
each run pays at most `share` of its gates. -/
abbrev Shares (S y ω μ chunks share : ℕ) : Prop :=
  (0 < ω ∧ ω ≤ 27 ∧ μ ≤ 30 ∧ chunks ≤ 2 ^ 30 ∧ y ≤ 1500) ∧
    (L.workers + 8) * 16384 + 2 * S < chunks * (2 ^ μ - 2 ^ ω) ∧ sharedGates 43 y ω μ chunks ≤ 2 ^ ω * share

end QuantumLevel

theorem workers_eq : quantumLevel1.workers = 302 ∧ quantumLevel3.workers = 821 ∧
    quantumLevel5.workers = 2184 := by decide +kernel

namespace Simulation

theorem fits (hL : L.IsSpecified) : Fits L L.workers := by
  rcases hL with rfl | rfl | rfl <;> constructor <;> decide +kernel

private theorem sizes (hL : L.IsSpecified) :
    HashQuery.Sizes L.params ∧ 144 ≤ L.params.m ∧ L.params.k % 1088 + L.params.ℓA ≤ 1088 := by
  unfold HashQuery.Sizes
  rcases hL with rfl | rfl | rfl <;> decide +kernel

/-- The runs of a test can be made one at a time, and in batches. In a batch the term of a run takes `y`
further bits of an entry, and `g` gates in `d` layers. The rest of a query takes 543000 gates besides the
network, and 11400 layers with it. -/
structure CanRun (L : QuantumLevel) (S : ℕ) (r : Resources) (y g d : ℕ) (test : Bits B → ℝ) : Prop where
  alone {A : ℕ} : L.queryGates S ≤ A → Affordable r 1 A 25500 test
  together {ω μ chunks share A : ℕ} : L.Shares S (1092 + y) ω μ chunks share → share + g + 543000 ≤ A →
    Affordable r (2 ^ ω) A (d + 11400) test

variable (hL : L.IsSpecified) (facts : L.Facts) (X : L.params.Implementation) (few : S ≤ 2 ^ 20)
  (hf : IsProgramWithin r f) (split : Fin u ⊕ Fin L.params.m ≃ Fin 1088) (focus : Focus S) (real : Bool)
  (seed ζ : Seed) (xs : Fin S → L.params.Point) (H₀ : L.params.Hash)
include hL facts few hf

/-- A test can be run if its changes to the rows are easy to compute and have a small term. -/
theorem RunTerm.canRun [Fintype B] [Fintype Block] {changes : Bits B → Changes L.params}
    {cell : B → Block × Fin width} {y g d : ℕ} (term : RunTerm changes cell w y g d)
    (small : Fintype.card B ≤ 2 ^ 40 ∧ width ≤ 2 ^ 20 ∧ w ≤ 1088) (blocks : Fintype.card Block ≤ 2 ^ 40)
    (confined : ∀ data, Confined (changes data))
    (known : ∀ {Ω : Type} {R : Ω → RandomFunction} {K} {data : Ω → Bits B},
      Known R K 0 data → ∀ i r, KnownBit R K (2 ^ 20) fun ω => changes (data ω) i r) (vectors x₀) :
    CanRun L S r y g d (mixed cell w fun data =>
      frozenRun split (play X f focus real) seed (data ∘ vectors) ζ xs x₀ H₀ (changes data)) := by
  obtain ⟨E, within, same⟩ := hf
  obtain ⟨sizes, message, -⟩ := sizes hL
  obtain ⟨n, workers, fits⟩ : ∃ n, L.workers = n ∧ Fits L n := ⟨_, rfl, fits hL⟩
  obtain ⟨address, table, isTable⟩ := HashQuery.exists_table sizes few seed xs x₀ H₀ focus
  obtain ⟨draws, rfl⟩ := Sources.exists (width := width) (w := w) sizes message
    ⟨few, by have := fits.sizes; omega⟩ split
  let T : Staging L S u width w B Block := ⟨⟨seed, ζ, xs, x₀, H₀, focus, address, table, isTable,
    by have := sizes.2.2.1; omega⟩, draws, cell, vectors, changes, confined, known⟩
  -- On average over its random function, a run performs the test.
  have performs : (mixed cell w fun data =>
      frozenRun draws.split (play X f focus real) seed (data ∘ vectors) ζ xs x₀ H₀ (changes data)) =
      fun x => (unif RunFunction).ex fun F => E.accepts (T.oracles X F x) (T.input X real F x) := by
    funext x
    simp only [mixed, frozenRun, play, same]
    rw [← draws.independent]
    rfl
  rw [performs]
  have affordable {ν A Lq : ℕ} (positive : 0 < ν) (slower : 194 ≤ Lq)
      (supply : CanSupplyBatch ν (T.oracles X) (T.input X real) (2 ^ 65) 600 A Lq) :
      Affordable r ν A Lq fun x => (unif _).ex fun F => E.accepts (T.oracles X F x) (T.input X real F x) :=
    fun _ _ _ _ _ _ hard labelled deep shallow product work => supply.isHardInBatches positive
      ⟨by have := Nat.mul_le_mul blocks small.2.2; rw [Fintype.card_sum, Fintype.card_prod]; count_positions,
        (fits.challenge few).trans (by omega)⟩ ⟨rfl, slower⟩ within hard labelled deep shallow product
      (by push_cast; linarith)
  obtain ⟨K, prepare, ready⟩ := T.prepare X real small fits facts few
  refine ⟨fun {A} enough => affordable Nat.one_pos (by omega) ?_,
    fun {ω μ chunks share A} shares enough => affordable (Nat.two_pow_pos ω) (by omega) ?_⟩
  · obtain ⟨K', sub, prepare, gadget⟩ := T.advice.answers_alone fits few (by count_positions) prepare
      ready.stores.constants ready.memory ready.replies
    rw [QuantumLevel.queryGates, workers] at enough
    rw [show A = A - 2182 + 2182 by omega]
    exact ready.canSupply (d := 25498) fits facts sub (prepare.le (by omega))
      (gadget.congr (by omega) (by omega) fun _ _ => rfl).together
  · obtain ⟨K', sub, prepare, gadget⟩ := T.advice.answers_together term fits few shares.1
      (workers ▸ shares.2.1) shares.2.2 prepare ready.stores.constants ready.given confined
      (known ((Known.given ready.given).comp inl)) ready.Θ ready.replies
    rw [show A = A - 2182 + 2182 by omega]
    exact ready.canSupply (d := d + 11398) fits facts sub (prepare.le (by omega))
      (gadget.congr (by omega) (by omega) fun _ _ => rfl)

omit facts few hf in
private theorem small_inputs :
    Fintype.card L.params.KeyData ≤ 2 ^ 40 ∧ Fintype.card L.params.SlotData ≤ 2 ^ 40 := by
  obtain ⟨-, k, ℓA, -, slots, -⟩ := (fits hL).sizes
  have product {a b : ℕ} (ha : a ≤ 2 ^ 19) (hb : b ≤ 2 ^ 19) : a * b ≤ 2 ^ 39 :=
    (Nat.mul_le_mul ha hb).trans (by omega)
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  constructor <;> exact (Nat.add_le_add (product (by omega) (by omega))
    (product (by omega) (by omega))).trans (by omega)

/-- **The cost of the runs for a key step.** -/
theorem canRun_key (short : w ≤ 512) : CanRun L S r 26 (19000000 + 289000 * w) 9600
    (mixed L.params.keyCell w (keyRun split (play X f focus real) seed ζ xs H₀)) := by
  obtain ⟨-, k, ℓA, -⟩ := (fits hL).sizes
  obtain ⟨term⟩ := exists_keyTerm ⟨k, ℓA⟩ short H₀ seed
  exact term.canRun hL facts X few hf split focus real seed ζ xs H₀ ⟨(small_inputs hL).1, by omega⟩
    (by rw [Fintype.card_prod]; count_positions) (fun _ => confined_matrixChanges _ _ _)
    (known_keyStepChanges H₀ seed) inr 0

/-- **The cost of the runs for a slot step.** -/
theorem canRun_slot (n : Fin S) (short : w ≤ 1088) : CanRun L S r (w + 3) (117 * w + 10200) 1400
    (mixed L.params.slotCell w (slotRun split (play X f focus real) n seed ζ xs H₀)) := by
  obtain ⟨-, k, ℓA, -, slots, -⟩ := (fits hL).sizes
  obtain ⟨term⟩ := exists_slotTerm ⟨k, slots, (sizes hL).2.2⟩ short H₀ seed (xs n)
  exact term.canRun hL facts X few hf split focus real seed ζ xs H₀ ⟨(small_inputs hL).2, by omega⟩
    (by rw [Fintype.card_prod]; count_positions) (fun _ => confined_plantChanges _ _ _ _ _ _)
    (known_slotStepChanges ⟨k, slots, ℓA⟩ H₀ seed (xs n)) (fun p => inl (inr p.1, p.2)) (xs n)

end Simulation
end ShannonKEM.KEM
