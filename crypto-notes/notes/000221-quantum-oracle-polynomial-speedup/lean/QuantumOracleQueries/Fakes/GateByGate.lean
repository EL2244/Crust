import QuantumOracleQueries.Fakes.Attacks
import QuantumOracleQueries.Fakes.OneQuery
import Shared.Probability.Concentration.Jensen

/-!
# A circuit, gate by gate

Two standard facts about quantum queries: the hybrid argument, which makes a circuit an `Attack`, and Zhandry's theorem that
limited independence is as good as a random table.
-/

noncomputable section
namespace QuantumOracleQueries
open Matrix Finset Shared.Quantum

/-- A circuit on `q` qubits, with its input. Step `t` is either a query from `source t` to `target t`, or the unitary `gate t`. -/
structure Steps (q : ℕ) : Type where
  start : BitString q
  length : ℕ
  isQuery : ℕ → Bool
  (source target : ℕ → List ℕ)
  gate : ℕ → Op (BitString q)
  gate_isUnitary : ∀ t, IsUnitary (gate t)

namespace Steps
variable {n m q : ℕ} (C : Steps q) (H H' : Oracle n m)

/-- The operator of step `t`. -/
def step (t : ℕ) : Op (BitString q) := if C.isQuery t then basisMap (answer H (C.source t) (C.target t)) else C.gate t

theorem isUnitary_step (t : ℕ) : IsUnitary (C.step H t) := by
  unfold step; split_ifs; exacts [isIsometry_basisMap (answer_involutive _ _ _).injective, C.gate_isUnitary t]

/-- The state after `t` steps. -/
def state (t : ℕ) : Ket (BitString q) := evolve (C.step H) t *ᵥ ket C.start

theorem isState (t : ℕ) : IsState (C.state H t) := (isUnitary_evolve (C.isUnitary_step H) t).isState_mulVec (isState_ket _)

/-- The outcome of measuring all qubits after `t` steps. -/
def measure (t : ℕ) : Law (BitString q) := (C.isState H t).law

@[simp] theorem pr_measure (t : ℕ) (E : BitString q → Prop) : (C.measure H t).pr E = outcomeProb (C.state H t) E :=
  IsState.pr_law ..

/-- The steps that are queries. -/
def queryTimes : List ℕ := (List.range C.length).filter C.isQuery

/-- The number `T` of queries, counted as 1 if there is none. -/
def queries : ℕ := max 1 C.queryTimes.length

instance : NeZero C.queries := ⟨by unfold queries; omega⟩

/-- The position that is measured just before query number `j`. -/
def lookAt (j : ℕ) : Law (BitString n) :=
  (C.measure H (C.queryTimes.getD j 0)).map (position n (C.source (C.queryTimes.getD j 0)))

/-! ## The hybrid argument -/

/-- A sum over the steps that are queries, indexed by the number of the query. -/
theorem sum_queries_le {f : ℕ → ℝ} (nonneg : ∀ t, 0 ≤ f t) :
    (∑ t ∈ range C.length, if C.isQuery t then f t else 0) ≤ ∑ j ∈ range C.queries, f (C.queryTimes.getD j 0) := by
  have listed : (∑ t ∈ range C.length, if C.isQuery t then f t else 0) = (C.queryTimes.map f).sum := by
    rw [queryTimes, ← List.sum_toFinset _ (List.nodup_range.filter _), List.toFinset_filter, List.toFinset_range, sum_filter]
  have indexed (l : List ℕ) : (l.map f).sum = ∑ j ∈ range l.length, f (l.getD j 0) := by simp [sum_range]
  rw [listed, indexed]
  exact sum_le_sum_of_subset_of_nonneg (range_mono (le_max_right _ _)) fun _ _ _ => nonneg _

/-- **Inequality (5.1),** before the use of Cauchy–Schwarz. -/
theorem norm_state_sub_le : ‖C.state H C.length - C.state H' C.length‖₂ ≤
    ∑ j ∈ range C.queries, 2 * √((C.lookAt H j).pr fun i => H i ≠ H' i) := by
  refine (hybrid (C.step H) (C.isUnitary_step H') _ _).trans (le_trans (sum_le_sum fun t _ => ?_) (C.sum_queries_le
    (f := fun t => 2 * √(((C.measure H t).map (position n (C.source t))).pr fun i => H i ≠ H' i)) fun _ => by positivity))
  unfold step
  split_ifs
  · rw [Law.pr_map, pr_measure]
    exact norm_query_sub_le ..
  · simp

/-- The circuit as an attack, whose output is the final value of every qubit. -/
def attack (n m : ℕ) : Attack (BitString n) (BitString m) (List Bool) where
  queries := C.queries
  queries_pos := NeZero.pos _
  run H := (C.measure H C.length).map List.ofFn
  look H := (unif (Fin C.queries)).bind fun j => C.lookAt H j
  hybrid H H' := by
    refine Close.map (fun E => ?_) _
    have positive : (0 : ℝ) < C.queries := Nat.cast_pos.2 (NeZero.pos _)
    rw [pr_measure, pr_measure]
    calc _ ≤ ∑ j ∈ range C.queries, 2 * √((C.lookAt H j).pr fun i => H i ≠ H' i) :=
          (abs_outcomeProb_sub_le (C.isState H _) (C.isState H' _) E).trans (C.norm_state_sub_le H H')
      _ = 2 * C.queries * (unif (Fin C.queries)).ex fun j => √((C.lookAt H j).pr fun i => H i ≠ H' i) := by
          rw [ex_unif, Fintype.card_fin, ← mul_sum, ← Fin.sum_univ_eq_sum_range, mul_assoc, mul_div_cancel₀ _ positive.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (Law.jensen_sqrt _ fun _ _ => Law.pr_nonneg _ _) (by positivity)

/-! ## Limited independence -/

/-- **`t` steps cannot tell a reprogrammed `2 t`-wise independent function from a fake,** since the probability of any outcome
is a polynomial of degree `2 t` in the values of the function. -/
theorem bind_measure_of_kWiseUniform (ρ : List (BitString n × BitString m)) (t : ℕ) {μ : Law (Oracle n m)}
    (independent : μ.KWiseUniform (2 * t)) :
    (μ.bind fun G => C.measure (reprogram ρ G) t) = (fake ρ).bind fun H => C.measure H t := by
  have each (s : ℕ) : DegreeIn (fun G : Oracle n m => G) 1 fun G => C.step (reprogram ρ G) s := by
    unfold step; split_ifs; exacts [degreeIn_query _ _ ρ, .const _]
  refine Law.ext_pr fun z => ?_
  simp only [Law.pr_bind, pr_measure, ex_fake]
  refine (((DegreeIn.evolve each t).mulVec (.const (d := 0) (ket C.start))).outcomeProb (· = z)).ex_eq fun S few => ?_
  exact (independent S (by omega)).trans (Law.kWiseUniform_unif _ S few).symm

end Steps

/-! ## From a list of gates to steps -/

theorem isUnitary_gateAt {g : QGate} (h : IsUnitary g.matrix) (q : ℕ) (l : List ℕ) : IsUnitary (gateAt q g l) := by
  unfold gateAt; split_ifs; exacts [h.onWires _, isUnitary_one]

/-- If `F` multiplies the operators `f` of the gates in a list, then it applies them step by step. -/
theorem evolve_eq_of_getElem {ι β : Type} [Fintype ι] [DecidableEq ι] (F : List β → Op ι) (f : β → Op ι) (nil : F [] = 1)
    (cons : ∀ c l, F (c :: l) = F l * f c) (l : List β) (U : ℕ → Op ι) (h : ∀ t (ht : t < l.length), U t = f l[t]) :
    evolve U l.length = F l := by
  induction l generalizing U with
  | nil => exact nil.symm
  | cons c l ih =>
    rw [cons, List.length_cons, add_comm, evolve_add, ih _ fun t ht => add_comm t 1 ▸ h (t + 1) (Nat.succ_lt_succ ht),
      evolve_succ, evolve_zero, Matrix.mul_one, h 0 (by simp), List.getElem_cons_zero]

end QuantumOracleQueries
