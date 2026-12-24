import Shared.Probability.Basic
import ShannonKEM.Quantum.Simulation.Run
/-!
# Labels, and what a batch needs

Each run has a label, and uses only the part of the random function whose inputs begin with that label.
This makes the runs independent. `CanSupplyBatch` lists what the solver must provide for a batch of runs.
-/
noncomputable section
namespace ShannonKEM.KEM.Simulation
open Classical Sum Function

abbrev Label : Type := Bits (Fin 396)

/-- The random function of one run. -/
abbrev RunFunction : Type := Bits (Fin 1204) → Bits (Fin 1088)

/-- The values of a function at the inputs that begin with `z`. -/
def part {a b : ℕ} {Y : Type} (R : Bits (Fin (a + b)) → Y) (z : Bits (Fin a)) (u : Bits (Fin b)) : Y :=
  R fun i => (z ⧺ u) (finSumFinEquiv.symm i)

/-- The parts of a random function are independent random functions. -/
theorem ex_part {a b : ℕ} {Y : Type} [Finite Y] [Nonempty Y]
    (φ : (Bits (Fin a) → Bits (Fin b) → Y) → ℝ) :
    (unif (Bits (Fin (a + b)) → Y)).ex (fun R => φ (part R)) = (unif _).ex φ :=
  ex_unif_equiv ⟨part,
    fun ρ x => ρ (fun i => x (finSumFinEquiv (inl i))) fun i => x (finSumFinEquiv (inr i)),
    fun R => funext fun x => congrArg R (funext fun i => by
      obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective i
      rw [Equiv.symm_apply_apply]
      cases j <;> rfl),
    fun ρ => funext fun z => funext fun u => by
      simp only [part, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]⟩ φ

/-- The part of the solver's random function that belongs to one run. -/
def runFunction (R : RandomFunction) (z : Label) : RunFunction := part (a := 396) (b := 1204) R z

/-- A batch is given a label for each of its `ν` runs, and one input for them all. -/
abbrev Batch (ν : ℕ) (B : Type) : Type := Situation (Fin ν × Fin 396 ⊕ B)

/-- The random function of run `i` of a batch. -/
abbrev ownFunction {ν : ℕ} {B : Type} (i : Fin ν) (ω : Batch ν B) : RunFunction :=
  runFunction ω.1 fun p => ω.2 (inl (i, p))

/-- The input of a batch. -/
abbrev commonInput {ν : ℕ} {B : Type} (ω : Batch ν B) : Bits B := fun b => ω.2 (inr b)

variable {I : QuantumInterface} {B In : Type} [∀ k, Fintype (I.Query k)] [∀ k, Fintype (I.Answer k)]

/-- The solver can supply `ν` runs at once with the oracles `O` and the input `x`, which depend on the run's
own random function and on the common input. The costs are those of `CanSupply`, for each run. But a single
gadget answers one query in superposition from every run. -/
def CanSupplyBatch (ν : ℕ) (O : RunFunction → Bits B → I.Oracles) (x : RunFunction → Bits B → Bits In)
    (setup a A Lq : ℕ) : Prop :=
  ∃ K : Set (Item (Batch ν B)), Prepares Prod.fst (bitsOf Prod.snd) (ν * setup) K ∧
    (∀ i, bitsOf (fun ω => x (ownFunction i ω) (commonInput ω)) ⊆ K) ∧
    (∀ i k, ∃ n, Fintype.card (I.Query k) + n + Fintype.card (I.Answer k) ≤ a * I.cost k ∧
      ∀ (Ω : Type) (π : Ω → Batch ν B) (K' : Set (Item Ω)), (∀ j ∈ K, j.pull π ∈ K') →
        Evaluates (fun ω => (π ω).1) K' n fun ω => O (ownFunction i (π ω)) (commonInput (π ω)) k) ∧
    ∃ φ, Signs (W := BitsIn K) (ν * (A - 2 * Fintype.card (I.Answer I.hash))) (Lq - 2) φ ∧
      ∀ ω (z : Bits (Fin ν × (I.Query I.hash ⊕ I.Answer I.hash))), φ ω.1 (fun g => g.1 ω) z =
        ∑ i, ∑ o, z (i, inr o) * O (ownFunction i ω) (commonInput ω) I.hash (fun p => z (i, inl p)) o

end ShannonKEM.KEM.Simulation
