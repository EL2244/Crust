import ShannonKEM.Quantum.Programs.Basic
import ShannonKEM.Quantum.Programs.Resources
import Shared.Probability.Basic
/-!
# Where a program's queries go

Give each possible query a weight. The *mass* of a run is the mean total weight of its queries, where
a query in superposition counts as if its input were measured. This is the query magnitude of Bennett,
Bernstein, Brassard and Vazirani.
-/
noncomputable section
namespace ShannonKEM.KEM
open Classical Shared.Quantum
variable {I : QuantumInterface} {W Q : Type} [Fintype Q] [DecidableEq Q]

/-- The mean of `K` after one instruction. -/
def stepMean (O : I.Oracles) (K : State W → Ket (Bits Q) → ℝ) (s : State W) (ψ : Ket (Bits Q)) :
    Instruction I W Q → ℝ
  | .classical step => K (step.run O s) ψ
  | .gates layer _ => K s (applyGates s.wires layer ψ)
  | .queries _ registers => K s (applyQueries (O I.hash) registers ψ)
  | .measure _ qubits outcomes => ∑ x, K (s.write outcomes x) (collapse qubits x ψ)
  | .rename w a b => K s (applyRename (s.wires w) a b ψ)
  | .restart => normSq ψ * K s zeroState

variable (O : I.Oracles) (i : Instruction I W Q) (l : List (Instruction I W Q)) (s : State W)
  (ψ : Ket (Bits Q)) {K K' : State W → Ket (Bits Q) → ℝ}

theorem mean_cons_eq_stepMean (f : State W → ℝ) :
    mean O f (i :: l) s ψ = stepMean O (mean O f l) s ψ i := by cases i <;> rfl

theorem stepMean_add : stepMean O (fun s ψ => K s ψ + K' s ψ) s ψ i =
    stepMean O K s ψ i + stepMean O K' s ψ i := by
  cases i <;> simp only [stepMean, mul_add, Finset.sum_add_distrib]

theorem stepMean_const_mul (c : ℝ) :
    stepMean O (fun s ψ => c * K s ψ) s ψ i = c * stepMean O K s ψ i := by
  cases i <;> simp only [stepMean, Finset.mul_sum, mul_left_comm]

theorem stepMean_mono (h : ∀ s ψ, K s ψ ≤ K' s ψ) : stepMean O K s ψ i ≤ stepMean O K' s ψ i := by
  cases i with
  | measure => exact Finset.sum_le_sum fun _ _ => h _ _
  | restart => exact mul_le_mul_of_nonneg_left (h _ _) (normSq_nonneg ψ)
  | _ => exact h _ _

theorem stepMean_congr (h : ∀ s ψ, K s ψ = K' s ψ) : stepMean O K s ψ i = stepMean O K' s ψ i := by
  rw [funext fun s => funext (h s)]

theorem stepMean_normSq (c : ℝ) : stepMean O (fun _ ψ => normSq ψ * c) s ψ i = normSq ψ * c :=
  (mean_cons_eq_stepMean O i [] s ψ fun _ => c).symm.trans (mean_const ..)

theorem stepMean_smul (c : ℂ) (h : ∀ s ψ, K s (c • ψ) = ‖c‖ ^ 2 * K s ψ) :
    stepMean O K s (c • ψ) i = ‖c‖ ^ 2 * stepMean O K s ψ i := by
  cases i with
  | classical => exact h _ _
  | gates => simp only [stepMean, (actsUnitarily_applyGates _ _).map_smul, h]
  | queries => simp only [stepMean, (actsUnitarily_applyQueries _ _).map_smul, h]
  | measure => simp only [stepMean, collapse_smul, h, Finset.mul_sum]
  | rename => simp only [stepMean, (actsUnitarily_applyRename _ _ _).map_smul, h]
  | restart => simp only [stepMean, normSq_smul, mul_assoc]

/-- A weight for each query. -/
abbrev Interface.Weight (I : Interface) : Type := ∀ k, Bits (I.Query k) → ℝ

/-- The mass of one instruction. A classical query counts `α` times, and one in superposition `β`
times. -/
def ownMass (α β : ℝ) (ω : I.Weight) (s : State W) (ψ : Ket (Bits Q)) : Instruction I W Q → ℝ
  | .classical (.ask k query _) => α * (ω k (s.wires ∘ query) * normSq ψ)
  | .queries _ registers => β * ∑ z, (∑ i, ω I.hash (queryInput registers z i)) * ‖ψ z‖ ^ 2
  | _ => 0

def queryMass (α β : ℝ) (ω : I.Weight) : List (Instruction I W Q) → State W → Ket (Bits Q) → ℝ
  | [] => fun _ _ => 0
  | i :: l => fun s ψ => ownMass α β ω s ψ i + stepMean O (queryMass α β ω l) s ψ i

variable {α β : ℝ} {ω ω' : I.Weight}

theorem queryMass_cons : queryMass O α β ω (i :: l) s ψ =
    ownMass α β ω s ψ i + stepMean O (queryMass O α β ω l) s ψ i := rfl

theorem queryMass_add : queryMass O α β (fun k x => ω k x + ω' k x) l s ψ =
    queryMass O α β ω l s ψ + queryMass O α β ω' l s ψ := by
  induction l generalizing s ψ with
  | nil => exact (add_zero _).symm
  | cons i l ih =>
    have : ownMass α β (fun k x => ω k x + ω' k x) s ψ i =
        ownMass α β ω s ψ i + ownMass α β ω' s ψ i := by
      rcases i with (_ | _ | _ | _) | _ | _ | _ | _ | _ <;>
        simp only [ownMass, add_zero, Finset.sum_add_distrib, add_mul, mul_add]
    rw [queryMass_cons, queryMass_cons, queryMass_cons, stepMean_congr O i s ψ ih, stepMean_add, this]
    ring

theorem queryMass_const_mul (c : ℝ) :
    queryMass O α β (fun k x => c * ω k x) l s ψ = c * queryMass O α β ω l s ψ := by
  induction l generalizing s ψ with
  | nil => exact (mul_zero _).symm
  | cons i l ih =>
    have : ownMass α β (fun k x => c * ω k x) s ψ i = c * ownMass α β ω s ψ i := by
      rcases i with (_ | _ | _ | _) | _ | _ | _ | _ | _ <;>
        simp only [ownMass, mul_zero, ← Finset.mul_sum, mul_assoc] <;> ring
    rw [queryMass_cons, queryMass_cons, stepMean_congr O i s ψ ih, stepMean_const_mul, this, mul_add]

theorem queryMass_mono (hα : 0 ≤ α) (hβ : 0 ≤ β) (h : ∀ k x, ω k x ≤ ω' k x) :
    queryMass O α β ω l s ψ ≤ queryMass O α β ω' l s ψ := by
  induction l generalizing s ψ with
  | nil => exact le_rfl
  | cons i l ih =>
    refine add_le_add ?_ (stepMean_mono O i s ψ ih)
    rcases i with (_ | _ | _ | _) | _ | _ | _ | _ | _
    case classical.ask =>
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h _ _) (normSq_nonneg ψ)) hα
    case queries =>
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ =>
        mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun _ _ => h _ _) (sq_nonneg _)) hβ
    all_goals exact le_rfl

theorem queryMass_nonneg (hα : 0 ≤ α) (hβ : 0 ≤ β) (h : ∀ k x, 0 ≤ ω k x) :
    0 ≤ queryMass O α β ω l s ψ := by
  have := queryMass_mono O l s ψ (ω := fun k x => 0 * ω k x) (ω' := ω) hα hβ fun k x =>
    (zero_mul _).trans_le (h k x)
  rwa [queryMass_const_mul, zero_mul] at this

theorem queryMass_smul (c : ℂ) :
    queryMass O α β ω l s (c • ψ) = ‖c‖ ^ 2 * queryMass O α β ω l s ψ := by
  induction l generalizing s ψ with
  | nil => exact (mul_zero _).symm
  | cons i l ih =>
    have : ownMass α β ω s (c • ψ) i = ‖c‖ ^ 2 * ownMass α β ω s ψ i := by
      rcases i with (_ | _ | _ | _) | _ | _ | _ | _ | _
      case classical.ask => simp only [ownMass, normSq_smul]; ring
      case queries =>
        simp only [ownMass, Pi.smul_apply, smul_eq_mul, norm_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun z _ => by ring
      all_goals exact (mul_zero _).symm
    rw [queryMass_cons, queryMass_cons, this, stepMean_smul O i s ψ c ih, mul_add]

/-- If a query weighs what it costs, the mass does not depend on the run. -/
theorem queryMass_cost : queryMass O α β (fun k _ => I.cost k) l s ψ = normSq ψ *
    (α * (l.map Instruction.askedCost).sum +
      β * I.cost I.hash * (l.map Instruction.queryCount).sum) := by
  induction l generalizing s ψ with
  | nil => simp [queryMass]
  | cons i l ih =>
    have : ownMass α β (fun k _ => I.cost k) s ψ i =
        normSq ψ * (α * i.askedCost + β * I.cost I.hash * i.queryCount) := by
      rcases i with (_ | _ | _ | _) | _ | _ | _ | _ | _ <;>
        simp only [ownMass, Instruction.askedCost, Instruction.queryCount, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, normSq,
          Nat.cast_zero] <;> ring
    rw [queryMass_cons, stepMean_congr O i s ψ ih, stepMean_normSq, this]
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    ring

end ShannonKEM.KEM
