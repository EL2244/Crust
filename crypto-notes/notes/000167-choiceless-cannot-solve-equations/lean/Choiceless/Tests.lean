import Choiceless.Statements
import Choiceless.Grid
import Choiceless.LowerBound.Growth
import Choiceless.LowerBound.SameRun
import Choiceless.Systems.Size
import Choiceless.Tests.Arrays
import Choiceless.Tests.BruteForce
import Choiceless.Tests.Degrees
import Choiceless.Tests.Ordered.Encoding
import Choiceless.Tests.Reducts
import Choiceless.Tests.Twist.Run
/-!
# Tests of the definitions

None of this is in the paper, and the lower bounds do not depend on it. It checks that the programs defined in
`Definitions.lean` can do what choiceless programs are known to do, and that they cannot choose. The folder
`Tests/Programming` shows how to write such programs: set operations, arithmetic by counting, loops and
pairs.
-/
namespace Choiceless
open Tests

theorem objects_are_sets : ObjectsAreSets := fun A => by
  refine ⟨⟨?_, fun x => ?_⟩, HF.elems_atom, HF.elems_set, HF.wellFounded⟩
  · rintro (_ | _) (_ | _) <;> simp
  · induction x with
    | atom a => exact ⟨.inl a, rfl⟩
    | set s => exact ⟨.inr s, rfl⟩

theorem active_finite : ActiveFinite := fun _ P 𝔄 i => (P.isDomain_active 𝔄 i).finite

theorem cannot_choose : CannotChoose := fun _ P => P.closedUnderIso

/-- Whether all out-degrees are even is decided in one step. -/
theorem can_count : CanCount := by
  obtain ⟨P, hP⟩ := exists_loop (τ := .graph) (next := fun _ X => X) (done := fun _ _ => True)
    (yes := fun 𝔄 _ => ∀ x ∈ atoms 𝔄, (degree 𝔄 x : ZMod 2) = 0)
    (by express []) (by express []) (by unfold degree; express [Expressible.ite])
  refine ⟨P, .X + 2, fun 𝔄 => ?_⟩
  obtain ⟨i, le, -, halts, accepts, few⟩ := hP 𝔄 0 trivial
  obtain ⟨D, hD, -, small⟩ := exists_small_domain (A := 𝔄.Elem) (N := 0) (fun _ => 0) (by simp) 0
  refine ⟨⟨⟨_, by simp; omega, halts⟩, ?_⟩,
    accepts.trans (by simp [atoms, degree_atom, ZMod.natCast_eq_zero_iff, even_iff_two_dvd])⟩
  have inside := few D hD fun j _ => by rw [Function.iterate_fixed rfl]; exact hD.zero
  exact (Set.ncard_le_ncard inside hD.finite).trans (by simpa [FinStructure.size] using small)

/-- **CPT captures polynomial time on linearly ordered structures**, as fixed-point logic does by the theorem of
Immerman and Vardi. The program writes its input as a string, and runs a Turing machine on the string. -/
theorem captures_on_ordered : CapturesOnOrdered := by
  rintro τ _ _ _ K ⟨closed, decidable⟩
  have language := polyDecidable_ofString decidable
  exact ⟨_, definable_of_string expressible_stringOf stringOf_short language, fun 𝔄 ordered =>
    (isomorphic_ofString ordered).some.mem_iff closed⟩

/-- So nothing is missed there in the sense of `ColorsByCutoff` either. -/
theorem not_missed_on_ordered {τ : Vocabulary} [τ.IsRelational] [Finite τ.Symbols] [τ.IsOrdered] :
    ¬MissedByCutoffOn {𝔄 : FinStructure τ | 𝔄.IsColored 1} := fun ⟨K, hK, missed⟩ =>
  let ⟨_, ⟨P, q, defines⟩, agree⟩ := captures_on_ordered τ K hK
  missed P q.eval q.eval ⟨q, fun _ => le_rfl⟩ fun 𝔄 ordered => (agree 𝔄 ordered).trans
    ⟨fun mem => ⟨(defines 𝔄).2.2 mem, (defines 𝔄).1⟩, fun accepted => (defines 𝔄).2.1 accepted.1⟩

/-- The cube has 12 edges and 6 faces, and the grid of side 2 has 54 edges and 36 faces. -/
theorem cells_of_small_grids : Fintype.card (Edge 1) = 12 ∧ Fintype.card (Face 1) = 6 ∧
    Fintype.card (Edge 2) = 54 ∧ Fintype.card (Face 2) = 36 := by decide +kernel

/-- An injective numbering of a finite type gives each element a rank. -/
theorem exists_rank {V : Type} [Fintype V] {f : V → ℕ} (injective : f.Injective) :
    ∃ rank : V ≃ Fin (Fintype.card V), ∀ v w, f v ≤ f w ↔ (rank v : ℕ) ≤ rank w :=
  letI := LinearOrder.lift' f injective
  ⟨(monoEquivOfFin V rfl).symm.toEquiv, fun _ _ => (monoEquivOfFin V rfl).symm.le_iff_le.symm⟩

/-- **A program finds the twist when there are no labels.** -/
theorem finds_the_twist : FindsTheTwist := by
  obtain ⟨P, q, hP⟩ := Twist.exists_program
  refine ⟨P, q, fun V E _ _ ends two number injective c => ?_⟩
  obtain ⟨rankV, le_V⟩ := exists_rank (injective.comp Sum.inr_injective)
  obtain ⟨rankE, le_E⟩ := exists_rank (injective.comp Sum.inl_injective)
  exact hP { V, E, ends, two, c, number, rankV, rankE, le_V, le_E, n := _, k := _ }

/-- The grid is such a graph, and over it that is a test of solvability. -/
theorem unlabeled_grid {m : ℕ} (c : C₀ 2 m) :
    (∀ e : Edge m, e.vertices.card = 2) ∧ ((unlabeled Edge.vertices c).Solvable ↔ ∑ v, c v = 0) := by
  classical
  have boundary (φ : C₁ 2 m) (v) : ∂₁ φ v = ∑ e : {e : Edge m // v ∈ e.vertices}, φ e := by
    rw [boundary₁_apply]
    refine (Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ (fun e h => ?_) fun e => ?_).symm
    · rw [Edge.boundary_eq_zero fun mem => h ⟨⟨e, mem⟩, rfl⟩, mul_zero]
    · rw [bits (P := fun b => b ≠ 0 → b = 1) (absurd rfl) (fun _ => rfl) _ (Edge.boundary_ne_zero_iff.2 e.2), mul_one]
  have left (X : Edge m × ZMod 2 → ZMod 2) (v) (z : {e : Edge m // v ∈ e.vertices} → ZMod 2) :
      ∑ u, (unlabeled Edge.vertices c).coeff ⟨v, z⟩ u * X u = ∑ e : {e : Edge m // v ∈ e.vertices}, X (e, z e) := by
    refine (Fintype.sum_of_injective (fun e : {e : Edge m // v ∈ e.vertices} => (e.1, z e))
      (fun _ _ h => Subtype.ext (congrArg Prod.fst h)) _ _ (fun u h => ?_) fun e => ?_).symm
    · exact mul_eq_zero_of_left
        (ite_eq_right fun (⟨mem, eq⟩ : ∃ h : v ∈ u.1.vertices, z ⟨u.1, h⟩ = u.2) => h ⟨⟨u.1, mem⟩, Prod.ext rfl eq⟩) _
    · have one : (unlabeled Edge.vertices c).coeff ⟨v, z⟩ (e.1, z e) = 1 := ite_eq_left ⟨e.2, rfl⟩
      rw [one, one_mul]
  refine ⟨fun e => Finset.card_pair e.head_ne_tail.symm, ?_⟩
  rw [LinearSystem.solvable_def, ← exists_boundary_iff]
  constructor
  · rintro ⟨X, solves⟩
    refine ⟨fun e => X (e, 0), funext fun v => ?_⟩
    simpa [boundary] using (left X v 0).symm.trans (solves ⟨v, 0⟩)
  · rintro ⟨φ, rfl⟩
    refine ⟨fun u => φ u.1 + u.2, fun ⟨v, z⟩ => (left _ v z).trans ?_⟩
    simp only [boundary, Finset.sum_add_distrib]
    convert rfl

theorem size_unlabeled {m : ℕ} (hm : 1 ≤ m) (c : C₀ 2 m) (number) :
    ((unlabeled Edge.vertices c).ordered number).size ≤ 560 * m ^ 3 := by
  have degree (v : Vertex m) : Nat.card ({e : Edge m // v ∈ e.vertices} → ZMod 2) ≤ 2 ^ 6 := by
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_congr (Equiv.subtypeEquivRight fun _ => Finset.singleton_subset_iff.symm),
      Nat.card_eq_fintype_card]
    exact Nat.pow_le_pow_right two_pos (card_edges_at_vertex v)
  calc _ = Nat.card (Edge m × ZMod 2 ⊕ Σ v : Vertex m, {e : Edge m // v ∈ e.vertices} → ZMod 2) :=
        Fintype.card_eq_nat_card (α := ((unlabeled Edge.vertices c).ordered number).Elem)
    _ ≤ (m + 1) ^ 3 * 3 * 2 + ∑ _v : Vertex m, 2 ^ 6 := by
        rw [Nat.card_sum, Nat.card_prod, Nat.card_sigma, Nat.card_zmod, Nat.card_eq_fintype_card]
        exact Nat.add_le_add (Nat.mul_le_mul_right _ card_edge_le) (Finset.sum_le_sum fun v _ => degree v)
    _ = 70 * (m + 1) ^ 3 := by simp; ring
    _ ≤ 70 * (m + m) ^ 3 := by gcongr
    _ = 560 * m ^ 3 := by ring

/-- So `ExponentialBoundWithOrder` is false for the systems without labels. -/
theorem labels_are_needed : ¬∀ P : Program (linearWithOrder 2), ∃ ε > (0 : ℝ), ∀ m : ℕ, 1 ≤ m →
    ∀ number : Edge m ⊕ Vertex m → ℕ,
      let 𝔄 (c : C₀ 2 m) := (unlabeled Edge.vertices c).ordered fun x => number (x.map Prod.fst Sigma.fst)
      ¬(P.Accepts (𝔄 0) ↔ P.Accepts (𝔄 (point 2 0))) → ∀ c ∈ [0, point 2 0], P.NeedsMoreThan (𝔄 c) (2 ^ (ε * m)) := by
  intro bound
  obtain ⟨P, q, finds⟩ := finds_the_twist
  obtain ⟨ε, pos, needs⟩ := bound P
  obtain ⟨m, below, hm⟩ := ((polynomial_le_exponential 560 q pos).and (Filter.eventually_ge_atTop 1)).exists
  obtain ⟨number, injective⟩ := exists_injective_nat (Edge m ⊕ Vertex m)
  have runs := finds _ _ Edge.vertices (unlabeled_grid 0).1 number injective
  obtain ⟨i, run, many⟩ := needs m hm number
    (fun same => by simpa using (runs _).2.1 (same.1 ((runs 0).2.2 (by simp)))) 0 List.mem_cons_self
  obtain ⟨⟨n, -, halts⟩, few⟩ := (runs 0).1
  exact many.not_ge (le_trans (Nat.cast_le.2 ((halts.active_le run).trans few)) (below _ (size_unlabeled hm ..)))

/-- **With enough objects a program can test solvability.** It builds all sets of atoms and tries all assignments. -/
theorem solvable_without_bound : SolvableWithoutBound := fun p _ => by
  obtain ⟨P, hP⟩ := exists_loop (τ := linear p) (next := grow) (done := fun 𝔄 X => .set (atoms 𝔄) ∈ X.elems)
    (by unfold grow; express []) (by express []) expressible_hasSolution
  refine ⟨P, fun L => ?_⟩
  obtain ⟨i, -, done, -, accepts, -⟩ := hP L.toStructure _ (mem_grow.2 ⟨_, subset_rfl, Nat.lt_succ_self _, rfl⟩)
  exact accepts.trans (hasSolution_iff L (all_subsets done))

/-- The same program serves when the cells are in order, so the hypothesis of `ExponentialBoundWithOrder` can be met. -/
theorem solvable_with_order (p : ℕ) [Fact (1 < p)] : ∃ P : Program (linearWithOrder p),
    ∀ (m : ℕ) (number : Edge m ⊕ Vertex m → ℕ) (c : C₀ p m), P.Accepts (located number c) ↔ (system c).Solvable :=
  let ⟨P, tests⟩ := solvable_without_bound p
  ⟨P.lift, fun _ number c => (P.accepts_lift (located number c)).trans (tests (system c))⟩

end Choiceless
