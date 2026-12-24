import QuantumMerkle.Definitions.Programs
import Shared.Complexity.WordRAM.Basic
import Shared.Cryptography.Ideal.Simulation
import Shared.Probability.Basic

/-! # Programs are ordinary query algorithms

Forget the running time, and a program with `q` queries is a decision tree of depth `q`. One tree serves every oracle, because
each batch of queries is determined by the answers before it. -/

namespace QuantumMerkle
open Cryptography Complexity.WordRAM
variable {a b c r q t : ℕ} {stages : List Machine} {x : List ℕ}

/-! ## Strings can be read back from the output of a machine -/

theorem bits_injective : (bits (a := a)).Injective := fun _ _ eq =>
  funext fun i => ZMod.val_injective 2 (congrFun (List.ofFn_injective eq) i)

theorem bits_append_bits_injective : Function.Injective fun s : Str a × Str c => bits s.1 ++ bits s.2 := fun _ _ eq =>
  have ⟨first, second⟩ := List.append_inj eq (by simp [bits])
  Prod.ext (bits_injective first) (bits_injective second)

theorem flatMap_bits_injective (pos : 0 < a) : Function.Injective fun l : List (Str a) => l.flatMap bits := by
  intro l l' eq
  have nonempty (s : Str a) : bits s ≠ [] := by simpa [bits] using pos.ne'
  induction l generalizing l' with
  | nil => cases l' <;> simp_all
  | cons s l ih =>
    cases l' with
    | nil => simp_all
    | cons s' l' =>
      obtain ⟨head, tail⟩ := List.append_inj eq (by simp [bits])
      rw [ih tail, bits_injective head]

/-! ## The trees -/

/-- One function of the oracle, which takes `q` queries, gives the output of every run with at most `q` queries. -/
theorem exists_hasQueries (pos : 0 < a) (stages : List Machine) (x : List ℕ) (q : ℕ) :
    ∃ f : (Str a → Str b) → List ℕ, HasQueries f q ∧ ∀ H y q' t, Computes H stages x y q' t → q' ≤ q → f H = y := by
  induction stages generalizing x q with
  | nil => exact ⟨_, .const [], nofun⟩
  | cons M rest ih =>
    by_cases runs : ∃ (H : Str a → Str b) (y : List ℕ) (q' t : ℕ), Computes H (M :: rest) x y q' t ∧ q' ≤ q
    swap
    · exact ⟨_, .const [], fun H y q' t run le => (runs ⟨H, y, q', t, run, le⟩).elim⟩
    obtain ⟨_, y, q', t, run, le⟩ := runs
    cases run with
    | last outputs =>
      refine ⟨_, .const y, fun H y' _ _ run' _ => ?_⟩
      cases run' with
      | last outputs' => exact outputs.unique outputs'
      | batch _ _ later => cases later
    | batch queries outputs later count =>
      choose next few computes using fun answers : List (Str b) => ih (x ++ answers.flatMap bits) (q - queries.length)
      refine ⟨_, ((HasQueries.listMap queries fun p _ => .query p).bind few).mono (by omega), fun H y' _ _ run' le' => ?_⟩
      cases run' with
      | last => cases later
      | batch queries' outputs' later' count' =>
        obtain rfl := flatMap_bits_injective pos (outputs.unique outputs')
        exact computes _ H _ _ _ later' (by omega)

/-- What a program computes with `q` queries, a decision tree of depth `q` computes. -/
theorem hasQueries_of_computes (pos : 0 < a) {y : (Str a → Str b) → List ℕ} (run : ∀ H, Computes H stages x (y H) q t) :
    HasQueries y q :=
  have ⟨_, few, computes⟩ := exists_hasQueries (b := b) pos stages x q
  few.congr fun H => computes H _ _ _ (run H) le_rfl

/-- The same with coins, for a program that writes its output in the form `write`. -/
theorem exists_trees_of_draws {α : Type} [Nonempty α] (pos : 0 < a) {write : α → List ℕ} (injective : write.Injective)
    {μ : (Str a → Str b) → Law α} (draws : ∀ H, Draws H stages r x ((μ H).map write) q t) :
    ∃ A : Str r → QueryAlg (Str a) (Str b) α, (∀ coins, (A coins).AtMost q) ∧ ∀ H, μ H = law fun coins => (A coins).run H := by
  choose y same run using draws
  choose A few outputs using fun coins => (hasQueries_of_computes pos (run · coins)).map (Function.invFun write)
  refine ⟨A, few, fun H => Law.ext' fun φ => ?_⟩
  simpa only [outputs, Law.ex_map, ex_law, Function.leftInverse_invFun injective _] using
    congrArg (Law.ex · fun y => φ (Function.invFun write y)) (same H).symm

end QuantumMerkle
