import PolyMultipliers.ProtocolDefinitions
/-!
# Definitions for two variants through the compiler: candidate columns, and several provers that share coins

Only definitions.
-/
open Polynomial Finset
open scoped Classical NNReal
namespace PolyMultLevels

/-- The same protocol with every error multiplied by `c`. -/
def Proto.scale {Out : Type} (c : ℝ≥0) : Proto Out → Proto Out
  | done o => done o
  | send Msg next => send Msg fun m => (next m).scale c
  | @coin _ ε Ch _ next => coin (c * ε) Ch fun a => (next a).scale c

variable {B K L W M Ch Q St Wit Col O : Type} [Field B] [Field K] [Field L] [Algebra B K] [Algebra B L]
  [Fintype W] [Fintype M] [Fintype Ch] [Fintype Q] {Dom : Finset B} {s : ℕ}

/-- The candidate columns at `x` that pass the test of `g`; a column holds offsets and rows. -/
noncomputable def fitting (off : Col → Fin s → M → K) (row : Col → W → M → B) (cand : Dom → Finset Col)
    (z : Fin s → W → K[X]) (g : Fin s → M → K[X]) (x : Dom) : Finset Col :=
  {v ∈ cand x | ∀ a c, ev (g a c) x = off v a c + ∑ i, ev (z a i) x * algebraMap B K (row v i c)}

/-- The compiled proof with candidate columns, at most `n'` in all, fixed before `z`. The prover names
a candidate `τ x` AFTER the points. The extractor takes any fitting candidate, by the rule `pick`. -/
noncomputable def compileCand (off : Col → Fin s → M → K) (row : Col → W → M → B) (n' : ℕ) (ε₁ : ℝ≥0)
    (z : Ch → Fin s → W → K[X]) (N : ℕ) (π : Ch → St → Proto (Final (W × M) L)) (εq : ℝ≥0)
    (pts : Q → Set Dom) (pick : Finset Col → Col)
    (ext : (W → M → Dom → B) → Finset Dom → Option Wit) : Proto (Outcome St Wit) :=
  .send {cand : Dom → Finset Col // ∑ x, #(cand x) ≤ n'} fun cand =>
  .coin ε₁ Ch fun χ =>
  .send (Fin s → M → degreeLT K N) fun g =>
  .send St fun st =>
  (π χ st).bind fun o =>
  .coin εq Q fun q =>
  .send (Dom → Col) fun τ =>
  let fit := fitting off row cand.1 (z χ) fun a c => g a c
  .done ⟨st, o.ok ∧ ∀ x ∈ pts q, τ x ∈ fit x ∧
      ∀ E ∈ o.eqs, atPoint E x (fun i => row (τ x) i.1 i.2) = 0,
    ext (fun i c x => row (pick (fit x)) i c) {x | (fit x).Nonempty}⟩

/-- Provers `j : M` share all coins. Each has its own response, checks and equations `fin j`, and its
own verdict and extractor; so any of them may drop out at any time. -/
noncomputable def compileEach (ε₁ : ℝ≥0) (z : Ch → Fin s → W → K[X]) (N : ℕ) (π : Ch → St → Proto O)
    (fin : M → O → Final (W × Unit) L) (εq : ℝ≥0) (pts : Q → Set Dom)
    (ext : M → (W → Unit → Dom → B) → Finset Dom → Option Wit) : Proto (M → Outcome St Wit) :=
  .send ((Fin s → M → Dom → K) × (W → M → Dom → B)) fun U =>
  .coin ε₁ Ch fun χ =>
  .send (Fin s → M → degreeLT K N) fun g =>
  .send St fun st =>
  (π χ st).bind fun o =>
  .coin εq Q fun q => .done fun j =>
    let p : State St W Unit L Dom := ⟨st, fun i _ => U.2 i j, agree (fun a (_ : Unit) => U.1 a j)
      (fun i _ => U.2 i j) (z χ) fun a _ => g a j, fin j o⟩
    ⟨st, p.accepts (pts q), ext j p.U p.S⟩
end PolyMultLevels
