import QuantumIdealCipher.Definitions.Models
import QuantumIdealCipher.Composition.Experiments
import QuantumIdealCipher.Composition.Stacking

/-! # An indifferentiable construction preserves security against efficient attackers

The new attacker is the old one, with the circuits of the simulator in place of her queries. If she won less often, the
game and the old attacker together would tell the real world from the ideal one. -/

noncomputable section
namespace QuantumIdealCipher.IdealModel
open Shared Shared.Quantum Complexity Cryptography UniversalSimulator
variable {Q : ℕ → Type} [∀ n, Fintype (Q n)] [∀ n, DecidableEq (Q n)] [∀ n, Layout (Q n)] (A B : IdealModel)

theorem full [A.OnStrings] (n : ℕ) : FullLayout (A.Query n) := OnStrings.full n

theorem polyTime_width [A.OnStrings] : PolyTime fun n => width (A.Query n) := OnStrings.polyTime_width

/-! ## The experiments -/

/-- The real world: the distinguisher queries `A`, and what `build` makes of it. -/
def real (build : A.Map B) (n : ℕ) (D : QueryAlgorithm (A.Query n ⊕ B.Query n) Bool) : ℝ :=
  (A.law n).ex fun f => measuredAcceptance D (memoryless (standardOracle f)) (standardOracle (build n f))

/-- The distinguisher calls a machine `S` that queries `A`, and she queries what `build` makes of `A`. -/
def through (S : ℕ → UniversalSimulator) (build : A.Map B) (n : ℕ) (D : QueryAlgorithm (Q n ⊕ B.Query n) Bool) : ℝ :=
  (A.law n).ex fun f => measuredAcceptance D ((S n).withOracle D.queries f) (standardOracle (build n f))

/-- The ideal world: the machine `S` and the distinguisher both query `B`. -/
abbrev ideal (S : ℕ → UniversalSimulator) : ∀ n, QueryAlgorithm (Q n ⊕ B.Query n) Bool → ℝ :=
  B.through B S fun _ f => f

variable {A B} [A.OnStrings] [B.OnStrings] {build : A.Map B}

theorem stronglyIndifferentiable_iff :
    A.StronglyIndifferentiable B build ↔ ∃ S, Generated S ∧ LookAlike (A.real B build) (B.ideal S) := by
  refine exists_congr fun S => and_congr_right fun _ => ?_
  have advantage {n q D} (few : D.queries ≤ q) :
      (Construction.mk (A.law n) (B.law n) (build n)).measuredAdvantage ((S n).withOracle q) D =
        |A.real B build n D - B.ideal (Q := A.Query) S n D| :=
    congrArg (|_ - ·|) <| Law.ex_congr _ fun f =>
      (S n).acceptance_eq_of_le (B.full n) (A.full n) f few (isUnitary_standardOracle f)
  refine ⟨fun close q poly => ?_, fun alike q poly => ?_⟩
  · obtain ⟨ε, small, close⟩ := close q poly
    exact ⟨ε, small, .of_forall fun n D few => (advantage few).ge.trans (close n D few)⟩
  have real_mem (n D) : A.real B build n D ∈ Set.Icc 0 1 := ex_measuredAcceptance_mem D _
    (fun f => isValid_memoryless (isUnitary_standardOracle f)) fun _ => isUnitary_standardOracle _
  have ideal_mem (n D) : B.ideal (Q := A.Query) S n D ∈ Set.Icc 0 1 := ex_measuredAcceptance_mem D _
    (fun f => (S n).isValid_withOracle (B.full n) (A.full n) f _) fun _ => isUnitary_standardOracle _
  obtain ⟨ε, small, close⟩ := alike.exists_bound real_mem ideal_mem poly
  exact ⟨ε, small, fun n D few => (advantage few).trans_le (close n D few)⟩

theorem StronglyIndifferentiable.of_alike {S : ℕ → UniversalSimulator} (generated : Generated S)
    (alike : LookAlike (A.real B build) (B.ideal S)) : A.StronglyIndifferentiable B build :=
  stronglyIndifferentiable_iff.2 ⟨S, generated, alike⟩

/-! ## Composition -/

/-- Any efficient machine that queries the primitive can query the ideal object instead, through the simulator. -/
theorem StronglyIndifferentiable.exists_stacked (h : A.StronglyIndifferentiable B build) (full : ∀ n, FullLayout (Q n))
    (widthQ : PolyTime fun n => width (Q n)) {S : ℕ → UniversalSimulator} (generated : Generated S) :
    ∃ T, Generated T ∧ LookAlike (A.through (Q := Q) B S build) (B.ideal T) := by
  obtain ⟨S', generated', alike⟩ := stronglyIndifferentiable_iff.1 h
  have widthA := A.polyTime_width
  refine ⟨fun n => stack (width (Q n)) (width (A.Query n)) (S n) (S' n), generated.stack widthQ widthA generated', ?_⟩
  have count := generated.polyTime_before widthA
  refine alike.reduce (fun n q => q * ((S n).before (width (A.Query n)) q + 1)) (by polytime) fun n D => ?_
  obtain ⟨D', queries, same⟩ := (S n).exists_running (full n) D (A.full n) (B.full n) (S' n)
  exact ⟨D', queries, Law.ex_congr _ fun f => (same _ (isUnitary_standardOracle _)).1 f,
    Law.ex_congr _ fun f => (same _ (isUnitary_standardOracle _)).2 f⟩

/-- **The composition theorem,** for efficient attackers. -/
theorem StronglyIndifferentiable.preservesSecurity (h : A.StronglyIndifferentiable B build) :
    A.PreservesSecurity B build := by
  intro game attacker generated
  obtain ⟨attacker', generated', alike⟩ := h.exists_stacked (Q := fun n => Fin (game.length n) → Bool)
    (fun _ => Function.bijective_id) game.polyTime_length generated
  exact ⟨attacker', generated', alike.negligible game.play game.polyBounded_queries⟩

end QuantumIdealCipher.IdealModel
