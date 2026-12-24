import ShannonKEM.Quantum.Reprogramming.QueryMass
/-!
# The query depth of a program, and the load of its queries
-/
noncomputable section
namespace ShannonKEM.KEM
open Classical Shared.Quantum
variable {I : QuantumInterface} {W Q In : Type}

namespace Reprogramming

/-- Counts the layers that contain a query in superposition. -/
def queryLayers (i : Instruction I W Q) : ℕ := min 1 i.queryCount

variable (l : List (Instruction I W Q)) (d : ℕ)

theorem le_queryLayers : d ≤ longestPhase queryLayers d l := by
  induction l generalizing d with
  | nil => exact le_rfl
  | cons i l ih =>
    cases i with
    | restart => exact le_max_left ..
    | _ => exact (Nat.le_add_right ..).trans (ih _)

theorem queryLayers_le_queries :
    min 1 (l.map Instruction.queryCount).sum ≤ longestPhase queryLayers d l ∧
      longestPhase queryLayers d l ≤ d + (l.map Instruction.queryCount).sum := by
  induction l generalizing d with
  | nil => simp [longestPhase]
  | cons i l ih =>
    have h0 := ih 0
    have h1 := ih (d + queryLayers i)
    have h2 := le_queryLayers l (d + queryLayers i)
    have h3 : queryLayers i = min 1 i.queryCount := rfl
    have h4 : (.restart : Instruction I W Q).queryCount = 0 := rfl
    cases i <;> simp only [longestPhase, List.map_cons, List.sum_cons] <;> omega

theorem queryLayers_le_layers (d' : ℕ) (h : I.hashLayers * d ≤ d') :
    I.hashLayers * longestPhase queryLayers d l ≤ longestPhase Instruction.layers d' l := by
  induction l generalizing d d' with
  | nil => exact h
  | cons i l ih =>
    have one : I.hashLayers * queryLayers i ≤ i.layers := by
      cases i with
      | queries => exact (Nat.mul_le_mul_left _ (min_le_left ..)).trans_eq (mul_one _)
      | _ => exact Nat.zero_le _
    have next := ih (d + queryLayers i) (d' + i.layers) (by rw [mul_add]; omega)
    cases i with
    | restart =>
      simp only [longestPhase]
      rw [← Nat.mul_max_mul_left]
      exact max_le_max h (ih 0 0 le_rfl)
    | _ => exact next

end Reprogramming

namespace QuantumProgram
open Reprogramming
variable (E : QuantumProgram I In Unit) (O : I.Oracles) {β : ℝ} {ω ω' : I.Weight} (x : Bits In)

/-- The paper's q: the greatest number of layers of queries in a coherent phase. -/
def queryDepth : ℕ := longestPhase queryLayers 0 E.instructions

variable {E} in
theorem Within.queryDepth_le {r : Resources} (h : E.Within r) (layers : I.hashLayers = 194) :
    (E.queryDepth : ℝ) ≤ min r.queries (r.depth / 194) := by
  have h1 := (queryLayers_le_queries E.instructions 0).2
  have h2 : 194 * E.queryDepth ≤ E.depth := layers ▸ queryLayers_le_layers E.instructions 0 0 le_rfl
  have h3 : 194 * (E.queryDepth : ℝ) ≤ E.depth := by exact_mod_cast h2
  rw [zero_add] at h1
  exact le_min ((Nat.cast_le.2 h1).trans h.queries) (by linarith [h.depth])

/-- The mass of a whole run, with the factor for classical queries that the proofs give. -/
def load (β : ℝ) (ω : I.Weight) (x : Bits In) : ℝ :=
  queryMass O (9 / 2) β ω E.instructions (.start x) zeroState

theorem load_add : E.load O β (fun k q => ω k q + ω' k q) x = E.load O β ω x + E.load O β ω' x :=
  queryMass_add ..

theorem load_const_mul (c : ℝ) : E.load O β (fun k q => c * ω k q) x = c * E.load O β ω x :=
  queryMass_const_mul ..

theorem load_mono (hβ : 0 ≤ β) (h : ∀ k q, ω k q ≤ ω' k q) : E.load O β ω x ≤ E.load O β ω' x :=
  queryMass_mono _ _ _ _ (by norm_num) hβ h

theorem load_nonneg (hβ : 0 ≤ β) (h : ∀ k q, 0 ≤ ω k q) : 0 ≤ E.load O β ω x :=
  queryMass_nonneg _ _ _ _ (by norm_num) hβ h

theorem sum_load {α : Type} (s : Finset α) (ω : α → I.Weight) :
    ∑ a ∈ s, E.load O β (ω a) x = E.load O β (fun k q => ∑ a ∈ s, ω a k q) x := by
  induction s using Finset.induction_on with
  | empty => simpa using (E.load_const_mul O (β := β) (ω := fun _ _ => 0) x 0).symm
  | insert a s ha ih => simp only [Finset.sum_insert ha, load_add, ih]

/-- Weights that are drawn independently of the run may be replaced by their means. -/
theorem ex_load {α : Type} (μ : Law α) (ω : α → I.Weight) :
    μ.ex (fun a => E.load O β (ω a) x) = E.load O β (fun k q => μ.ex fun a => ω a k q) x := by
  simp only [μ.ex_eq_sum_support, ← load_const_mul, sum_load]

theorem load_cost : E.load O β (fun k _ => I.cost k) x =
    9 / 2 * (E.instructions.map Instruction.askedCost).sum +
      β * I.cost I.hash * (E.instructions.map Instruction.queryCount).sum := by
  rw [load, queryMass_cost, normSq_zeroState, one_mul]

end QuantumProgram
end ShannonKEM.KEM
