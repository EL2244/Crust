import ShannonKEM.Quantum.Games.ChainWork
import ShannonKEM.Quantum.Programs.Embedding
import ShannonKEM.Quantum.Watching.Echo
/-!
# Measuring resources by key search

Every term of the bound turns out to be proportional to the probability γ that key search succeeds with
the attacker's resources. This file bounds her queries by multiples of γ, and the resources of her
forward-backward run. There are two cases, as in the paper. For a *shallow* attacker γ bounds her gates
times her depth, and for a *deep* one the square of her gates.
-/
noncomputable section
namespace ShannonKEM.KEM
open Watching Instruction
set_option exponentiation.threshold 600
variable {L : QuantumLevel} {r : Resources} {deep : Bool} {S : ℕ}

/-- All gates, with the queries. -/
def Resources.gates (r : Resources) : ℝ := r.plainGates + 150562 * r.queries

/-- Room for everything that the proof adds to a program. -/
def Resources.observed (r : Resources) : Resources := r.watched.halted.watched

/-- With the resources `r`, classical key search succeeds with probability at most `u`, and quantum
key search with probability at most `v`. -/
structure QuantumLevel.Spends (L : QuantumLevel) (deep : Bool) (r : Resources) (u v : ℝ) : Prop where
  nonneg : 0 ≤ r.plainGates ∧ 0 ≤ r.queries ∧ 0 ≤ r.asked ∧ 0 ≤ v
  steps : r.asked ≤ r.steps ∧ r.steps + 2 ^ 60 ≤ 2 ^ L.lam * u
  depth : 2 ^ 40 ≤ r.depth
  quantum : if deep then r.gates ^ 2 ≤ 2 ^ L.twoβ * v else r.gates * r.depth ≤ 2 ^ L.η * v

namespace QuantumLevel

/-- An attacker spends γ'. -/
theorem exists_spends (E : L.Attacker S) :
    ∃ deep r u v, E.Within r ∧ L.Spends deep r u v ∧ u + v = γ' E ∧ r.depth = D' E := by
  let r : Resources := ⟨E.classicalCost, E.classicalCost, ((E.instructions.map plainGates).sum : ℕ),
    ((E.instructions.map queryCount).sum : ℕ), D' E⟩
  have counts : (E.instructions.map askedCost).sum ≤ E.classicalCost ∧
      (E.instructions.map plainGates).sum + 150562 * (E.instructions.map queryCount).sum = E.gates := by
    unfold QuantumProgram.classicalCost QuantumProgram.gates
    induction E.instructions with
    | nil => simp
    | cons i l ih =>
      have : i.askedCost ≤ i.classicalCost ∧ i.plainGates + 150562 * i.queryCount = i.gateCount := by
        rcases i with (_ | _ | _ | _) | _ | _ | _ | _ | _ <;>
          simp [askedCost, classicalCost, plainGates, queryCount, gateCount, Step.cost, hashGates, mul_comm]
      simp only [List.map_cons, List.sum_cons]
      omega
  have gates : r.gates = E.gates := by unfold Resources.gates; dsimp only [r]; exact_mod_cast counts.2
  have cancel (x : ℝ) (n : ℕ) : 2 ^ n * (x / 2 ^ n) = x := by field_simp
  obtain ⟨deep, kind⟩ : ∃ deep : Bool, deep ↔ (E.gates ^ 2 / 2 ^ L.twoβ : ℝ) ≤ E.gates * D' E / 2 ^ L.η :=
    ⟨_, @decide_eq_true_iff _ (Classical.propDecidable _)⟩
  refine ⟨deep, r, T' E / 2 ^ L.lam, min (E.gates * D' E / 2 ^ L.η : ℝ) (E.gates ^ 2 / 2 ^ L.twoβ),
    ⟨le_rfl, Nat.cast_le.2 counts.1, le_rfl, le_rfl, Nat.cast_le.2 (le_max_left _ _)⟩,
    ⟨⟨Nat.cast_nonneg _, Nat.cast_nonneg _, Nat.cast_nonneg _, le_min (by positivity) (by positivity)⟩,
      ⟨le_rfl, ?_⟩, ?_, ?_⟩, rfl, rfl⟩
  · rw [cancel]; dsimp only [r]
    exact_mod_cast (by unfold T'; omega : E.classicalCost + 2 ^ 60 ≤ T' E)
  · dsimp only [r]; exact_mod_cast (le_max_right _ _ : 2 ^ 40 ≤ D' E)
  · split_ifs with h
    · rw [min_eq_right (kind.1 h), cancel, gates]
    · rw [min_eq_left (not_le.1 (mt kind.2 h)).le, cancel, gates]

/-- The attacker makes at most `2 ^ queryBits * √γ` queries in superposition. -/
def queryBits (L : QuantumLevel) (deep : Bool) : ℕ := if deep then (L.twoβ + 1) / 2 - 17 else L.η - 57

namespace Spends
variable {u v : ℝ} (h : L.Spends deep r u v)
include h

theorem classical_pos : 0 < u := by
  have : 0 < 2 ^ L.lam * u := by linarith [h.steps.1, h.steps.2, h.nonneg.2.2.1]
  exact pos_of_mul_pos_right this (by positivity)

theorem pos : 0 < u + v := by linarith [h.classical_pos, h.nonneg.2.2.2]

theorem mul {c : ℝ} (hc : 1 ≤ c) : L.Spends deep r (c * u) (c * v) := by
  have more {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : 2 ^ n * x ≤ 2 ^ n * (c * x) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hx hc) (by positivity)
  have ⟨a, b, d, hv⟩ := h.nonneg
  refine ⟨⟨a, b, d, mul_nonneg (by linarith) hv⟩, ⟨h.steps.1, h.steps.2.trans (more h.classical_pos.le _)⟩,
    h.depth, ?_⟩
  have quantum := h.quantum
  split_ifs at quantum ⊢ <;> exact quantum.trans (more hv _)

/-- Running a circuit forwards and backwards costs a factor 4. -/
theorem doubled : L.Spends deep r.doubled (4 * u) (4 * v) := by
  obtain ⟨⟨_, _, _, _⟩, ⟨_, _⟩, _, quantum⟩ := h
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [Resources.doubled, Resources.gates] at * <;>
    split_ifs at quantum ⊢ <;> linarith

/-- The allowance for the work of the solver keeps γ away from 0. -/
theorem allowance : 2 ^ 60 ≤ 2 ^ L.lam * (u + v) := by
  obtain ⟨⟨_, _, _, hv⟩, ⟨_, _⟩, -⟩ := h
  linarith [show 0 ≤ 2 ^ L.lam * v by positivity]

variable (hL : L.IsSpecified)
include hL

theorem queries_le {t : ℝ} (total : u + v = t ^ 2) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    r.queries ≤ 2 ^ L.queryBits deep * t := by
  have hu := h.classical_pos
  obtain ⟨⟨plain, queries, -⟩, -, depth, quantum⟩ := h
  have gates : 2 ^ 17 * r.queries ≤ r.gates := by unfold Resources.gates; linarith
  have deeper := mul_le_mul_of_nonneg_left depth (show 0 ≤ r.gates by linarith)
  have smaller := mul_le_mul_of_nonneg_left t1 t0
  suffices r.gates ≤ 2 ^ 17 * (2 ^ L.queryBits deep * t) by linarith
  unfold queryBits
  split_ifs at quantum ⊢
  on_goal 1 => refine le_of_sq_le_sq ?_ (by positivity)
  all_goals rcases hL with rfl | rfl | rfl <;>
    simp only [quantumLevel1, quantumLevel3, quantumLevel5, Nat.reduceAdd, Nat.reduceSub,
      Nat.reduceDiv] at quantum ⊢ <;> linarith [sq_nonneg t]

/-- Thanks to the allowance, the number of queries is also proportional to γ. -/
theorem queries_le_mul : r.queries ≤ 2 ^ (L.twoβ - 58) * (u + v) := by
  have hu := h.classical_pos
  obtain ⟨⟨plain, queries, _, hv⟩, ⟨_, steps⟩, depth, quantum⟩ := h
  have gates : 2 ^ 17 * r.queries ≤ r.gates := by unfold Resources.gates; linarith
  have deeper := mul_le_mul_of_nonneg_left depth (show 0 ≤ r.gates by linarith)
  split_ifs at quantum <;> rcases hL with rfl | rfl | rfl <;>
    simp only [quantumLevel1, quantumLevel3, quantumLevel5, Nat.reduceSub] at steps quantum ⊢ <;>
    linarith [sq_nonneg (r.gates - 2 ^ 41)]

end Spends
end QuantumLevel

/-- The forward-backward run of a one-circuit attacker, and its resources. -/
theorem exists_echo {I : QuantumInterface} {In : Type} {E : QuantumProgram I In Unit}
    (one : E.IsOneCircuit) (hE : E.Within r) {y : ℕ} (few : r.queries ≤ 2 ^ y) :
    ∃ E', E'.Within r.doubled ∧ ∀ μ p, 0 ≤ p → RarelyCaught E μ p → RarelyCaught E' μ (4 * p) →
      μ.ex (Pair.advantage E) ≤ (1212 / 1000 * y + 77 / 10) * p := by
  obtain ⟨steps, circuit, answer, reversible, form⟩ := one
  let l := steps.map .classical ++ echo circuit answer
  have twice (w : Instruction I _ _ → ℕ) (same : ∀ i, w (inverse i) = w i)
      (flip : w (.gates [([], signGate answer)] (List.pairwise_singleton _ _)) ≤
        w (.measure 1 (fun _ => answer) fun _ => E.output ())) {b : ℝ}
      (bound : ((E.instructions.map w).sum : ℕ) ≤ b) : ((l.map w).sum : ℕ) ≤ 2 * b := by
    have : (l.map w).sum ≤ 2 * (E.instructions.map w).sum := by
      simp only [l, form, echo, backwards, List.map_append, List.sum_append, List.map_cons,
        List.sum_cons, List.map_reverse, List.sum_reverse, List.map_map, show w ∘ inverse = w from funext same]
      omega
    exact le_trans (by exact_mod_cast this) (mul_le_mul_of_nonneg_left bound zero_le_two)
  have queries := twice queryCount (fun i => by cases i <;> rfl) le_rfl hE.queries
  have unbroken : Instruction.restart ∉ E.instructions := by
    simpa [form] using show Instruction.restart ∉ circuit from reversible _
  have depth : E.depth = (E.instructions.map layers).sum := by
    simpa [longestPhase, QuantumProgram.depth] using longestPhase_append (w := layers) unbroken [] 0
  have asked : ((echo circuit answer).map askedCost).sum = 0 := List.sum_eq_zero fun n hn => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hn
    have := reversible_echo reversible answer i hi
    cases i <;> first | rfl | exact this.elim
  refine ⟨{ E with instructions := l }, ⟨
    twice classicalCost (fun i => by cases i <;> simp [inverse, classicalCost, Function.comp_def])
      le_rfl hE.steps,
    le_trans (Nat.cast_le.2 (by simp [l, form, asked])) hE.asked,
    twice plainGates (fun i => by cases i <;> simp [inverse, plainGates]) le_rfl hE.plainGates, queries,
    (Nat.cast_le.2 ((longestPhase_le_sum 0).trans (zero_add _).le)).trans
      (twice layers (fun i => by cases i <;> rfl) le_rfl (depth ▸ hE.depth))⟩,
    fun _ _ => one_way_to_hiding_echo E reversible form rfl hE few⟩

end ShannonKEM.KEM
