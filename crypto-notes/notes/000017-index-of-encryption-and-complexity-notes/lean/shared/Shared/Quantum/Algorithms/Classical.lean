import Shared.Quantum.Algorithms.Examples
import Shared.Quantum.Algorithms.Oracles
import Shared.Quantum.Algorithms.Composition
import Shared.Cryptography.Definitions.Queries
import Shared.Complexity.Definitions.DecisionTree

/-! # Classical query algorithms inside quantum ones

A quantum algorithm can run a classical one with the same number of queries. To run it in superposition and erase its traces
takes twice as many. -/

noncomputable section
namespace Shared.Quantum
open Matrix Finset
open Cryptography (QueryAlg)
variable {K X X' Y Z ι κ α : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X'] [Fintype Y] [DecidableEq Y]
  [AddCommGroup Y] [Fintype Z] [DecidableEq Z] [AddCommGroup Z] [Fintype ι] [Fintype κ] {q c : ℕ}

/-! ## In superposition -/

/-- One query writes the value at `x` in a new register. -/
theorem Converts.read (H : K → X → Y) (x : X) (φ : K → Ket ι) :
    Converts (fun k => standardOracle (H k)) 1 φ fun k => tensor (ket (H k x)) (φ k) := by
  refine ((Converts.query (fun k => standardOracle (H k)) fun _ => ket (x, 0)).tensor_left φ).congr (fun k l => ?_) fun k l => ?_
  · rw [braket_tensor, (isState_ket _).braket_self, mul_one]
  · simp only [standardOracle, basisMap_mulVec_ket, zero_add]
    simp only [← tensor_ket, braket_tensor, (isState_ket x).braket_self]
    ring

/-- With a standard oracle, every computation can be undone. -/
theorem Converts.undo {H : K → X → Y} {φ : K → Ket ι} {ψ : K → Ket κ} (h : Converts (fun k => standardOracle (H k)) q φ ψ) :
    Converts (fun k => standardOracle (H k)) q ψ φ :=
  ((h.symm fun _ => isUnitary_standardOracle _).substitute (QueryImplements.standardOracle_inverse H).converts).cast (one_mul q)

namespace QueryImplements

/-- Read a value of the oracle, act on it, and erase it. -/
theorem on_value (H : K → X → Y) (x : X) {V : K → Y → Matrix κ ι ℂ}
    (h : ∀ y, QueryImplements (fun k => standardOracle (H k)) (fun k => V k y) q) :
    QueryImplements (fun k => standardOracle (H k)) (fun k => V k (H k x)) (q + 2) := fun J f φ => by
  have middle : Converts (fun j => standardOracle (H (f j))) q (fun j => tensor (ket (H (f j) x)) (φ j))
      fun j => tensor (ket (H (f j) x)) (V (f j) (H (f j) x) *ᵥ φ j) := by
    have part (j : J) (y : Y) : (fun i => tensor (ket (H (f j) x)) (V (f j) (H (f j) x) *ᵥ φ j) (y, i)) =
        ket (H (f j) x) y • V (f j) y *ᵥ φ j := by
      by_cases hy : y = H (f j) x
      · rw [hy]; rfl
      · ext; simp [ket_of_ne hy]
    exact .of_parts (fun y => (h y J f φ).smul fun j => ket (H (f j) x) y) (fun _ _ => braket_eq_sum_fst _ _)
      fun _ _ => (braket_eq_sum_fst _ _).trans (sum_congr rfl fun y _ => congrArg₂ braket (part _ y) (part _ y))
  exact (((Converts.read (fun j => H (f j)) x φ).trans middle).trans (Converts.read (fun j => H (f j)) x _).undo).cast (by omega)

/-- Run a classical algorithm, act on its output, and erase what it wrote. -/
theorem on_run [Nonempty X] (H : K → X → Y) {T : QueryAlg X Y α} (hT : T.AtMost c) {V : K → α → Matrix κ ι ℂ}
    (h : ∀ a, QueryImplements (fun k => standardOracle (H k)) (fun k => V k a) q) :
    QueryImplements (fun k => standardOracle (H k)) (fun k => V k (T.run (H k))) (q + 2 * c) := by
  induction T generalizing c with
  | ret a => exact (h a).mono (Nat.le_add_right _ _)
  | ask x next ih =>
    cases c with
    | zero => exact False.elim hT
    | succ c => exact on_value H x (V := fun k y => V k ((next y).run (H k))) fun y => ih y (hT y)

/-- If each value of a function is computed with `c` classical queries, then `2c` queries give an oracle for it. -/
theorem standardOracle_run [Nonempty X] (H : K → X → Y) {T : X' → QueryAlg X Y Z} (hT : ∀ x, (T x).AtMost c) :
    QueryImplements (fun k => standardOracle (H k)) (fun k => standardOracle fun x => (T x).run (H k)) (2 * c) :=
  ((controlled (V := fun k x => basisMap (· + (T x).run (H k))) fun x =>
    on_run H (hT x) (V := fun _ z => basisMap (· + z)) fun _ => const (isIsometry_basisMap (add_left_injective _))).congr
      fun _ => (standardOracle_eq_controlled_add _).symm).cast (zero_add _)

theorem phaseOracle_run [Nonempty X] (H : K → X → Y) {T : X' → QueryAlg X Y Bool} (hT : ∀ x, (T x).AtMost c) :
    QueryImplements (fun k => standardOracle (H k)) (fun k => phaseOracle fun x => (T x).run (H k)) (2 * c) :=
  ((controlled (V := fun k x => diagonal fun b : Bool => if b && (T x).run (H k) then (-1 : ℂ) else 1) fun x =>
    on_run H (hT x) (V := fun _ z => diagonal fun b : Bool => if b && z then (-1 : ℂ) else 1) fun _ =>
      const (isUnitary_diagonal fun _ => by split_ifs <;> simp)).congr
        fun _ => (phaseOracle_eq_controlled_sign _).symm).cast (zero_add _)

/-- Two queries give an oracle for any function of one value. -/
theorem standardOracle_of_value [Nonempty X] (H : K → X → Y) (a : X' → X) (g : X' → Y → Z) :
    QueryImplements (fun k => standardOracle (H k)) (fun k => standardOracle fun x => g x (H k (a x))) 2 :=
  standardOracle_run H (T := fun x => .ask (a x) fun y => .ret (g x y)) (c := 1) fun _ _ => trivial

theorem phaseOracle_of_value [Nonempty X] (H : K → X → Y) (a : X' → X) (g : X' → Y → Bool) :
    QueryImplements (fun k => standardOracle (H k)) (fun k => phaseOracle fun x => g x (H k (a x))) 2 :=
  phaseOracle_run H (T := fun x => .ask (a x) fun y => .ret (g x y)) (c := 1) fun _ _ => trivial

end QueryImplements

/-! ## With a classical output -/

namespace HasQueryAlgorithm

/-- A classical query. -/
theorem read (H : K → X → Y) (x : X) : HasQueryAlgorithm (fun k => standardOracle (H k)) (fun k => Law.pure (H k x)) 1 := by
  classical exact ⟨.read x, le_rfl, fun k E => (QueryAlgorithm.prob_read x (H k) E).trans (Law.pr_pure _ E).symm⟩

theorem of_queryAlg [Nonempty X] (H : K → X → Y) {T : QueryAlg X Y α} (hT : T.AtMost c) :
    HasQueryAlgorithm (fun k => standardOracle (H k)) (fun k => Law.pure (T.run (H k))) c := by
  induction T generalizing c with
  | ret a => exact const (Law.pure a)
  | ask x next ih =>
    cases c with
    | zero => exact False.elim hT
    | succ c =>
      exact ((read H x).bind (f := fun k y => Law.pure ((next y).run (H k))) (fun _ => isUnitary_standardOracle _)
        fun y => ih y (hT y)).mono (add_comm 1 c).le

/-- A randomized classical algorithm. -/
theorem of_randomized [Nonempty X] (H : K → X → Y) {μ : Law (QueryAlg X Y α)} (hμ : ∀ T ∈ μ.support, T.AtMost c) :
    HasQueryAlgorithm (fun k => standardOracle (H k)) (fun k => μ.map fun T => T.run (H k)) c :=
  mix (f := fun k (T : QueryAlg X Y α) => Law.pure (T.run (H k))) (fun _ => isUnitary_standardOracle _) μ
    fun T hT => of_queryAlg H (hμ T hT)

/-- One phase query reads one bit. -/
theorem read_bit (x : K → X → Bool) (i : X) : HasQueryAlgorithm (fun k => phaseOracle (x k)) (fun k => Law.pure (x k i)) 1 :=
  have : Nonempty X := ⟨i⟩
  (((read (fun k i => if x k i then (1 : ZMod 2) else 0) i).substitute (.standard_of_phase x)).map fun y => decide (y = 1)).congr
    fun k => by rw [Law.map_pure]; cases x k i <;> simp

theorem of_decisionTree [Nonempty X] (x : K → X → Bool) (T : Complexity.DecisionTree X α) :
    HasQueryAlgorithm (fun k => phaseOracle (x k)) (fun k => Law.pure (T.eval (x k))) T.depth := by
  induction T with
  | leaf a => exact const (Law.pure a)
  | query i next ih =>
    exact ((read_bit x i).bind (f := fun k b => Law.pure ((next b).eval (x k))) (r := max (next false).depth (next true).depth)
      (fun _ => isUnitary_phaseOracle _) fun b => (ih b).mono (by cases b <;> omega)).mono (add_comm 1 _).le

end HasQueryAlgorithm

end Shared.Quantum
