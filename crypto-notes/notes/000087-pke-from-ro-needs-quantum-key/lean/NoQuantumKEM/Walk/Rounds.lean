import NoQuantumKEM.Walk.Metropolis
import Shared.LinearAlgebra.Projections

/-!
# The walk as an algorithm

Eve draws a uniform working pair: an invented oracle, and a key that works for it. Her position is the set `I` of the
blocks that are still invented. In round `j` she proposes to replace block `j` by the real values, and attempts to move
her key to the new oracle. If the move is rejected, the block stays invented.

Throughout, `P G` is the projection on the keys that work for the oracle `G`.
-/

noncomputable section
namespace NoQuantumKEM
open Matrix Finset Shared.Quantum
open scoped ComplexOrder

variable {X Y W : Register} {J : ℕ}

/-- Two oracles. At the start they are the invented one and the real one. -/
abbrev OraclePair (X Y : Register) : Type := (X → Y) × (X → Y)

/-- Eve's oracle has the invented values on the blocks in `I`, and the real values elsewhere. -/
def eveOracle (block : X → Fin J) (I : Finset (Fin J)) (p : OraclePair X Y) : X → Y :=
  fun x => if block x ∈ I then p.1 x else p.2 x

/-- Replace block `j`, or undo its replacement. -/
def toggle (j : Fin J) (I : Finset (Fin J)) : Finset (Fin J) := symmDiff I {j}

theorem mem_toggle {i j : Fin J} {I : Finset (Fin J)} : i ∈ toggle j I ↔ (i ∈ I ↔ i ≠ j) := by
  by_cases e : i = j <;> simp [toggle, mem_symmDiff, e]

theorem involutive_toggle (j : Fin J) : (toggle j).Involutive := symmDiff_left_involutive _

variable [AddCommGroup Y]

/-- A way to attempt moves between oracles, with `q` queries each and a mean error of at most `η`. -/
structure Moves (P : (X → Y) → Op W) (q : ℕ) (η : ℝ) where
  attempt : (X → Y) → (X → Y) → YesNo W
  isInstrument : ∀ G G', IsInstrument (attempt G G')
  /-- Eve can attempt a move between two oracles that are partly invented and partly real. -/
  costs : ∀ (invented : X → Y) (B B' : X → Prop) [DecidablePred B] [DecidablePred B'], InstrumentCosts
    (fun U => attempt (fun x => if B x then invented x else U x) fun x => if B' x then invented x else U x) q
  /-- The error is averaged over two oracles, each of which is uniform. -/
  error_le : ∀ μ : Law (OraclePair X Y), μ.IsCoupling (unif _) (unif _) →
    μ.ex (fun G => moveError (attempt G.1 G.2) (P G.1) (P G.2)) ≤ η

namespace Moves
variable {P : (X → Y) → Op W} {q : ℕ} {η : ℝ} (moves : Moves P q η) (block : X → Fin J)

/-- **The walk**, from the key `ρ`, through a list of blocks with the latest first. The result is Eve's key at each
position `I`, multiplied by the probability of `I`. -/
def rounds (p : OraclePair X Y) (ρ : Op W) : List (Fin J) → Finset (Fin J) → Op W
  | [] => fun I => if I = univ then ρ else 0
  | j :: earlier =>
    metropolis (fun I I' => moves.attempt (eveOracle block I p) (eveOracle block I' p)) (toggle j) (rounds p ρ earlier)

theorem costs_rounds (invented : X → Y) (js : List (Fin J)) :
    InstrumentCosts (fun U I ρ => moves.rounds block (invented, U) ρ js I) (js.length * q) := by
  induction js with
  | nil => exact (InstrumentCosts.of_channel (Costs.const isChannel_id) univ).mono (Nat.zero_le _)
  | cons j earlier ih =>
    exact (costs_metropolis ih (fun I I' => moves.costs invented (block · ∈ I) (block · ∈ I'))
      (involutive_toggle j)).mono (Nat.succ_mul _ _).ge

/-- A block is invented until its round comes. -/
theorem rounds_eq_zero (p : OraclePair X Y) (ρ : Op W) {j : Fin J} {js : List (Fin J)} (later : j ∉ js)
    {I : Finset (Fin J)} (real : j ∉ I) : moves.rounds block p ρ js I = 0 := by
  induction js generalizing I with
  | nil => exact ite_eq_right fun all : I = univ => real (all ▸ mem_univ j)
  | cons i earlier ih =>
    obtain ⟨ne, later⟩ := not_or.1 (mt List.mem_cons.2 later)
    rw [rounds, metropolis, ih later real, ih later (by simp [mem_toggle, real, ne]),
      ((moves.isInstrument _ _).hasKraus _).map_zero, ((moves.isInstrument _ _).hasKraus _).map_zero, add_zero]

/-- A round lowers the number of invented blocks by one, unless its move is rejected. -/
theorem sum_trace_rounds_mul_card (p : OraclePair X Y) (ρ : Op W) {j : Fin J} {js : List (Fin J)} (later : j ∉ js) :
    ∑ I, (moves.rounds block p ρ (j :: js) I).trace.re * I.card =
      ∑ I, (moves.rounds block p ρ js I).trace.re * I.card - ρ.trace.re +
        ∑ I, (moves.attempt (eveOracle block I p) (eveOracle block (toggle j I) p) false
          (moves.rounds block p ρ js I)).trace.re := by
  have total : ∑ I, (moves.rounds block p ρ js I).trace = ρ.trace :=
    ((moves.costs_rounds block p.1 js).isInstrument p.2).sum_trace ρ
  rw [rounds, sum_trace_metropolis_mul (fun _ _ => moves.isInstrument _ _) (involutive_toggle j), ← total,
    Complex.re_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun I _ => ?_
  by_cases invented : j ∈ I
  · rw [toggle, symmDiff_of_ge (singleton_subset_iff.2 invented), ← erase_eq, cast_card_erase_of_mem invented]
    ring
  · simp [moves.rounds_eq_zero block p ρ later invented, ((moves.isInstrument _ _).hasKraus _).map_zero]

/-- Start from the unnormalized state `P`, with a uniform real oracle. This is the mean of an observable `N` of the
final key, which may depend on the set of invented blocks and on Eve's final oracle. -/
def mean (js : List (Fin J)) (N : Finset (Fin J) → (X → Y) → Op W) : ℝ :=
  (unif (OraclePair X Y)).ex fun p => ∑ I, expectation (N I (eveOracle block I p)) (moves.rounds block p (P p.1) js I)

/-- Drawing the first working pair takes no queries, and each round takes `q`. -/
theorem exists_algorithm (hP : ∀ G, IsStarProjection (P G)) {Z : ℝ}
    (hZ : (unif (X → Y)).ex (fun G => (P G).trace.re) = Z) (pos : 0 < Z) (js : List (Fin J)) :
    ∃ A : QueryChannel (X × Y) Unit ((Finset (Fin J) × (X → Y)) × W), A.queries ≤ js.length * q ∧ ∀ N,
      moves.mean block js N / Z = (unif (X → Y)).ex fun U => ∑ I, ∑ invented,
        expectation (N I (eveOracle block I (invented, U))) (stateWith A (standardOracle U) (I, invented)) := by
  obtain ⟨size, size_pos, hsize⟩ : ∃ size : ℝ, 0 < size ∧ Fintype.card (X → Y) = size :=
    ⟨_, Nat.cast_pos.2 Fintype.card_pos, rfl⟩
  have first_pair : IsDensity (controlled fun G => (size * Z)⁻¹ • P G) := by
    refine isDensity_controlled (fun G => (hP G).posSemidef.smul (by positivity)) ?_
    have real (G : X → Y) : ((size * Z)⁻¹ • P G).trace = ((size * Z)⁻¹ * (P G).trace.re : ℝ) := by
      rw [trace_smul, Complex.ofReal_mul, ofReal_re_trace (hP G).posSemidef, Complex.real_smul]
    rw [sum_congr rfl fun G _ => real G, ← Complex.ofReal_sum, ← mul_sum, sum_eq_card_mul_ex_unif, hZ, hsize,
      inv_mul_cancel₀ (by positivity), Complex.ofReal_one]
  have look : InstrumentCosts (fun (_ : X → Y) invented (ρ : Op ((X → Y) × W)) => branch ρ invented) 0 :=
    ⟨_, Costs.const isChannel_id, fun _ _ _ => rfl⟩
  obtain ⟨Φ, costs, output⟩ := look.bind fun invented => (moves.costs_rounds block invented js).map (·, invented)
  obtain ⟨Ψ, ⟨A, queries, run⟩, prepared⟩ := (StateCosts.const first_pair).andThen costs
  have state (U I invented) : stateWith A (standardOracle U) (I, invented) =
      (size * Z)⁻¹ • moves.rounds block (invented, U) (P invented) js I := by
    rw [stateWith, run, prepared, output,
      ← (((moves.costs_rounds block invented js).isInstrument U).hasKraus I).map_real_smul]
    simp [ite_and]
  refine ⟨A, by omega, fun N => ?_⟩
  rw [mean, ex_unif_pair, Law.ex_comm, ← Law.ex_div_const]
  refine Law.ex_congr _ fun U => ?_
  rw [Law.ex_sum, sum_div]
  refine sum_congr rfl fun I _ => ?_
  simp only [state, expectation_smul_right]
  rw [← mul_sum, sum_eq_card_mul_ex_unif, hsize]
  field_simp

end Moves

end NoQuantumKEM
