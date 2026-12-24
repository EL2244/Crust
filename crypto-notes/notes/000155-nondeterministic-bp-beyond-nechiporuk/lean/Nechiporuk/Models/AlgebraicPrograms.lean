import Nechiporuk.Basic.Networks
import Shared.Algebra.MvPolynomial.Multilinear

/-!
# Algebraic programs: every polynomial has one, and on bits it is an arithmetic program
-/

noncomputable section

namespace Nechiporuk.AlgebraicProgram

open Finset MvPolynomial

variable {ι K : Type} [Field K] (P : AlgebraicProgram K ι)

/-! ## On Boolean inputs -/

/-- Each edge is replaced by parallel edges, one for each term of its label. The coefficient becomes the weight. -/
abbrev toArithmetic : ArithmeticProgram K ι where
  Node := P.Node
  Edge := Σ e : P.Edge, Option (P.coefficient e).support
  tail e := P.tail e.1
  head e := P.head e.1
  source := P.source
  sink := P.sink
  label e := e.2.map fun i => (i.1, true)
  weight e := e.2.elim (P.constant e.1) fun i => P.coefficient e.1 i
  acyclic := have ⟨rank, h⟩ := P.acyclic.exists_rank; Graph.acyclic_of_rank rank fun e => h e.1

theorem size_toArithmetic : P.toArithmetic.size = P.occurrences := by
  rw [Network.size_eq_sum]
  refine (Fintype.sum_sigma _).trans (sum_congr rfl fun e _ => ?_)
  rw [Fintype.sum_option]
  simp

theorem value_toArithmetic (x : ι → Bool) : P.toArithmetic.value x = aeval (cubePoint x : ι → K) P.polynomial := by
  classical
  rw [ArithmeticProgram.value_eq_pathSum, aeval_polynomial, Graph.pathSum_eq_walkSum, Graph.pathSum_eq_walkSum]
  refine P.toArithmetic.acyclic.walkSum_unique (P.walkSum _ · P.sink) (fun u => ?_) _
  refine (P.acyclic.walkSum_eq _ u _).trans (congrArg _ ((sum_congr rfl fun e _ => ?_).trans (Fintype.sum_sigma _).symm))
  rw [Fintype.sum_option, ← sum_coe_sort (P.coefficient e).support]
  by_cases he : P.tail e = u <;> simp [he, add_mul, sum_mul, cubePoint]

/-! ## Every polynomial has a program -/

/-- The polynomials that the program computes from its various nodes. -/
private def nodeValues : Set (MvPolynomial ι K) := Set.range (P.walkSum P.label · P.sink)

/-- A new node with two edges computes `(a + l) * f + b * g`, where `l` is a linear form. -/
private theorem exists_extension {f g : MvPolynomial ι K} (hf : f ∈ P.nodeValues) (hg : g ∈ P.nodeValues) (a b : K)
    (l : ι →₀ K) : ∃ Q : AlgebraicProgram K ι,
      P.nodeValues ⊆ Q.nodeValues ∧ (C a + sumSMulX l) * f + C b * g ∈ Q.nodeValues := by
  classical
  obtain ⟨u, hu⟩ := hf
  obtain ⟨v, hv⟩ := hg
  obtain ⟨rank, increases⟩ := P.acyclic.exists_rank
  let Q : AlgebraicProgram K ι :=
    { Node := Option P.Node, Edge := P.Edge ⊕ Bool, source := none, sink := some P.sink
      tail := Sum.elim (some ∘ P.tail) fun _ => none
      head := some ∘ Sum.elim P.head (bif · then u else v)
      constant := Sum.elim P.constant (bif · then a else b)
      coefficient := Sum.elim P.coefficient (bif · then l else 0)
      acyclic := Graph.acyclic_of_rank (Option.elim · 0 (rank · + 1)) (by simp [increases]) }
  have values := Q.acyclic.walkSum_unique (w := Q.label) (t := Q.sink)
    (Option.elim · ((C a + sumSMulX l) * f + C b * g) (P.walkSum P.label · P.sink)) <| by
      rintro (_ | n)
      · simp [Q, ← hu, ← hv, label]
      · exact (P.acyclic.walkSum_eq _ n _).trans (by simp [Q, label])
  exact ⟨Q, Set.range_subset_iff.2 fun n => ⟨some n, values _⟩, none, values _⟩

theorem exists_polynomial_eq (f : MvPolynomial ι K) : ∃ P : AlgebraicProgram K ι, P.polynomial = f := by
  classical
  have extend : ∀ P : AlgebraicProgram K ι, 1 ∈ P.nodeValues →
      ∃ Q : AlgebraicProgram K ι, P.nodeValues ⊆ Q.nodeValues ∧ f ∈ Q.nodeValues := by
    induction f using MvPolynomial.induction_on with
    | C a => exact fun P one => by simpa using P.exists_extension one one a 0 0
    | add f g hf hg =>
      intro P one
      obtain ⟨P₁, sub₁, hf⟩ := hf P one
      obtain ⟨P₂, sub₂, hg⟩ := hg P₁ (sub₁ one)
      obtain ⟨P₃, sub₃, h⟩ := P₂.exists_extension (sub₂ hf) hg 1 1 0
      exact ⟨P₃, (sub₁.trans sub₂).trans sub₃, by simpa using h⟩
    | mul_X f i hf =>
      intro P one
      obtain ⟨P₁, sub₁, hf⟩ := hf P one
      obtain ⟨P₂, sub₂, h⟩ := P₁.exists_extension hf hf 0 0 (Finsupp.single i 1)
      exact ⟨P₂, sub₁.trans sub₂, by simpa [sumSMulX, mul_comm] using h⟩
  let point : AlgebraicProgram K ι :=
    { Node := Unit, Edge := Empty, source := (), sink := (), tail := nofun, head := nofun, constant := nofun,
      coefficient := nofun, acyclic := Graph.acyclic_of_rank (fun _ => 0) nofun }
  obtain ⟨Q, -, u, hu⟩ := extend point ⟨(), (point.acyclic.walkSum_eq _ _ _).trans (by simp [point])⟩
  let P : AlgebraicProgram K ι :=
    { Q with source := u, acyclic := have ⟨rank, h⟩ := Q.acyclic.exists_rank; Graph.acyclic_of_rank rank h }
  exact ⟨P, (P.acyclic.walkSum_unique (Q.walkSum Q.label · Q.sink) (fun v => Q.acyclic.walkSum_eq _ v _) u).trans hu⟩

end Nechiporuk.AlgebraicProgram
