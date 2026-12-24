import ShiftConjugacy.Williams.MarkovCodings
import ShiftConjugacy.Williams.EssentialVertices
/-!
# Coding by edges

A bijection `g` from X_B to X_A codes the points of X_B by edges of A. Steps join A to the graph of this coding: delete
the sources and sinks, and then pass from vertices to edges. So one of them leads to B exactly when the other does.
-/
namespace ShiftConjugacy.Markov
open Matrix Finset
variable {ι κ : Type} {A : Matrix ι ι ℕ} {B : Matrix κ κ ℕ} (g : edgeShift B ≃ edgeShift A)

/-- The symbol of `x` at time `i` is the edge that `g x` takes. -/
def edgeCoding (x : edgeShift B) : ℤ → Arc A := arcAt (g x)

theorem isMarkov_edgeCoding : IsMarkov (edgeCoding g) := fun p hp =>
  have path (i) : (p i).2.1 = (p (i + 1)).1 := by obtain ⟨x, j, e, e'⟩ := hp i; rw [← e, ← e']; exact ((g x).2 j).2
  ⟨g.symm (ofArcs p path), by simp [edgeCoding]⟩

/-! ## The edges between essential vertices -/

/-- Both ends of the edge are in `U`. -/
abbrev Inside (U : Finset ι) (e : Arc A) : Prop := e.1 ∈ U ∧ e.2.1 ∈ U

section
variable {U : Finset ι} (hU : ∀ v, v ∈ U ↔ Essential A v) {e f : Arc A}
include hU

theorem inside_edgeCoding (x : edgeShift B) (i : ℤ) : Inside U (edgeCoding g x i) :=
  ⟨(hU _).2 ⟨g x, i, rfl⟩, (hU _).2 ⟨g x, i + 1, ((g x).2 i).2.symm⟩⟩

theorem Inside.exists_point (he : Inside U e) : ∃ x : edgeShift A, arcAt x 0 = e :=
  exists_point_through Essential.succ Essential.pred e ((hU _).1 he.1) ((hU _).1 he.2) 0

/-- Any past that arrives at such an edge can be continued by it. -/
theorem Inside.exists_continuation (he : Inside U e) (x : edgeShift B) (i : ℤ) (meet : ((g x).1 i).tgt = e.1) :
    ∃ z, (∀ k ≤ i, (g z).1 k = (g x).1 k) ∧ edgeCoding g z (i + 1) = e := by
  obtain ⟨y, rfl⟩ := he.exists_point hU
  obtain ⟨z, hz⟩ := exists_splice (g x) y meet
  exact ⟨g.symm z, by simpa [edgeCoding, arcAt_eq_iff] using hz⟩

/-- So the transitions of the coding are the pairs of such edges that meet. -/
theorem meet_edgeCoding :
    Meet (edgeCoding g) (next (edgeCoding g)) e f ↔ Inside U e ∧ f.1 = e.2.1 ∧ Inside U f := by
  refine ⟨?_, fun ⟨he, meet, hf⟩ => ?_⟩
  · rintro ⟨x, i, rfl, rfl⟩
    exact ⟨inside_edgeCoding g hU x i, ((g x).2 i).2.symm, inside_edgeCoding g hU x _⟩
  obtain ⟨y, rfl⟩ := he.exists_point hU
  obtain ⟨x, rfl⟩ := g.surjective y
  obtain ⟨z, before, after⟩ := hf.exists_continuation g hU x 0 meet.symm
  exact ⟨z, 0, arcAt_eq_iff.2 (before 0 le_rfl), after⟩

/-- And a ray of A breaks into one ray of the coding for each such edge that can come next. -/
theorem Inside.exists_past (he : Inside U e) {x : edgeShift B} {s : ℕ} (meet : e.1 = ((g x).1 s).src) :
    ∃ z, edgeCoding g z s = e ∧ {y | y ∈ g ⁻¹' ray (g x) s ∧ edgeCoding g y s = e} = past (edgeCoding g) z s := by
  obtain ⟨z, before, after⟩ := he.exists_continuation g hU x (s - 1) ((src_eq_tgt ..).symm.trans meet.symm)
  rw [← after, sub_add_cancel]
  refine ⟨z, rfl, Set.ext fun y => ⟨fun ⟨agree, last⟩ i hi => ?_, fun agree => ⟨fun i hi => ?_, agree _ le_rfl⟩⟩⟩
  · obtain rfl | ne := eq_or_ne i s
    exacts [last, arcAt_eq_iff.2 ((agree i (by omega)).trans (before i (by omega)).symm)]
  · exact (arcAt_eq_iff.1 (agree i (by omega))).trans (before i (by omega))

end

/-! ## From vertices to edges -/

variable [DecidableEq ι] {U : Finset ι}

/-- The edges of A between vertices in `U`. -/
def subgraph (A : Matrix ι ι ℕ) (U : Finset ι) : Matrix ι ι ℤ := of fun v w => if v ∈ U ∧ w ∈ U then A v w else 0

/-- The 0-1 matrix that joins each vertex to the edges of the subgraph that leave it. -/
def tails (A : Matrix ι ι ℕ) (U : Finset ι) : Matrix ι (Arc A) ℤ := of fun v e => if e.1 = v ∧ Inside U e then 1 else 0

/-- The 0-1 matrix that joins each edge of the subgraph to the vertex that it enters. -/
def heads (A : Matrix ι ι ℕ) (U : Finset ι) : Matrix (Arc A) ι ℤ :=
  of fun e w => if e.2.1 = w ∧ Inside U e then 1 else 0

theorem subgraph_nonneg : Nonneg (subgraph A U) := fun _ _ => by rw [subgraph, of_apply]; split_ifs <;> simp

theorem tails_nonneg : Nonneg (tails A U) := fun _ _ => by rw [tails, of_apply]; split_ifs <;> simp

theorem heads_nonneg : Nonneg (heads A U) := fun _ _ => by rw [heads, of_apply]; split_ifs <;> simp

variable [Fintype ι]

theorem tails_mul_heads : tails A U * heads A U = subgraph A U := by
  ext v w
  refine (sum_congr rfl fun e _ => ?_).trans
    ((sum_arcs A v fun j => if j = w then if v ∈ U ∧ w ∈ U then 1 else 0 else 0).trans ?_)
  · simp only [tails, heads, of_apply, Inside]; grind
  · simp [subgraph]

theorem heads_mul_tails (hU : ∀ v, v ∈ U ↔ Essential A v) : heads A U * tails A U = transitions (edgeCoding g) := by
  ext e f
  rw [Matrix.mul_apply, Fintype.sum_eq_single e.2.1 fun w ne => by simp [heads, ne.symm]]
  simp only [tails, heads, incidence, of_apply, meet_edgeCoding g hU, true_and, ite_zero_mul_ite_zero, mul_one]

variable [Fintype κ] [DecidableEq κ]

/-- A graph `M` on the vertices of A leads to B, when the rays of A are carried to X_B by `g`. -/
def GraphLeadsTo (M : Matrix ι ι ℤ) : Prop :=
  LeadsTo M (fun x s => ((g x).1 s).src) fun x s => g ⁻¹' ray (g x) s

/-- The graph on the essential vertices and the graph of the coding are RS and SR, for the tails R and the heads S. -/
theorem leadsTo_essential (hU : ∀ v, v ∈ U ↔ Essential A v) :
    GraphLeadsTo g (subgraph A U) ↔ CodingLeadsTo (edgeCoding g) := by
  unfold GraphLeadsTo CodingLeadsTo
  rw [← tails_mul_heads, ← heads_mul_tails g hU]
  constructor
  · -- A ray of the coding is a single ray of A, which ends one unit later.
    refine fun h => h.step heads_nonneg tails_nonneg 1 fun x s F hF => ?_
    convert hF x using 1
    · exact Set.ext fun y => forall_congr' fun i => imp_congr (by omega) arcAt_eq_iff
    · simp only [heads, of_apply, eq_true (inside_edgeCoding g hU x s), and_true, ite_smul, one_smul, zero_smul,
        sum_ite_eq, mem_univ, ite_true]
      exact congrArg F ((g x).2 s).2
  · refine fun h => h.step tails_nonneg heads_nonneg 0 fun x s F hF => .fibers (edgeCoding g · s) fun e => ?_
    rw [tails, of_apply]
    split_ifs with he
    · obtain ⟨z, rfl, ray⟩ := he.2.exists_past g hU he.1
      rw [one_smul, ray]
      exact hF z
    · rw [zero_smul]
      exact .of_empty fun y hy => he (hy.2 ▸ ⟨src_eq_of_mem_ray hy.1, inside_edgeCoding g hU y s⟩)

/-! ## Deleting sources and sinks -/

/-- At a vertex that no point visits, deleting the edges out and deleting the edges in differ by a step. -/
theorem leadsTo_delete {M : Matrix ι ι ℤ} (hM : Nonneg M) {z : ι} (inessential : ¬ Essential A z) :
    let E : Matrix ι ι ℤ := diagonal fun v => if v = z then 0 else 1
    GraphLeadsTo g (E * M) ↔ GraphLeadsTo g (M * E) := by
  intro E
  have unvisited (x : edgeShift B) (s : ℤ) : ((g x).1 s).src ≠ z := fun e => inessential ⟨g x, s, e⟩
  have hE : Nonneg E := fun v w => by simp only [E, diagonal_apply]; split_ifs <;> simp
  constructor
  · rintro ⟨R, a, steps, classes⟩
    refine ⟨M * R, a + 1, .trans (.step E hM hE rfl rfl) steps, fun x s => ?_⟩
    have row : (M * R) ((g x).1 s).src = (R * toInt B) ((g x).1 s).src := funext fun j => by
      rw [← steps.isEquivalence.AR, Matrix.mul_assoc, diagonal_mul, ite_eq_right (unvisited x s), one_mul]
    rw [row, mul_apply_eq_vecMul, ← add_assoc, ← atLevel_succ]
    exact classes x s
  · exact fun h => LeadsTo.step h hE hM 0 fun x s F hF => by simpa [E, diagonal_apply, unvisited] using hF x

/-- At a source or a sink, one of the two deletions does nothing and the other removes the vertex. -/
theorem leadsTo_erase {z : ι} (inessential : ¬ Essential A z) (dead : (∀ w ∈ U, A z w = 0) ∨ ∀ u ∈ U, A u z = 0) :
    GraphLeadsTo g (subgraph A U) ↔ GraphLeadsTo g (subgraph A (U.erase z)) := by
  have step : GraphLeadsTo g _ ↔ GraphLeadsTo g _ := leadsTo_delete g (subgraph_nonneg (A := A) (U := U)) inessential
  obtain sink | source := dead
  · convert step using 2 <;> ext v w <;>
      simp only [subgraph, diagonal_mul, mul_diagonal, of_apply, mem_erase] <;> grind
  · convert step.symm using 2 <;> ext v w <;>
      simp only [subgraph, diagonal_mul, mul_diagonal, of_apply, mem_erase] <;> grind

/-- **A leads to B exactly when the graph of its edge coding does.** -/
theorem leadsTo_edgeCoding : GraphLeadsTo g (toInt A) ↔ CodingLeadsTo (edgeCoding g) := by
  have whole : subgraph A univ = toInt A := by ext; simp [subgraph]
  obtain ⟨U, essential, same⟩ := essential_induction (A := A)
    (P := fun U => GraphLeadsTo g (toInt A) ↔ GraphLeadsTo g (subgraph A U)) (by rw [whole])
    fun U z inessential dead h => h.trans (leadsTo_erase g inessential dead)
  exact same.trans (leadsTo_essential g essential)

end ShiftConjugacy.Markov
