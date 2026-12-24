import MonotoneMatching.Statements
import MonotoneMatching.Lifting.Walk
import Shared.Complexity.Boolean.Basic
import Shared.ProofSystems.RandomCNF.Expansion
import Shared.ProofSystems.RandomCNF.Unsatisfiable
import Shared.ProofSystems.Resolution.WidthFromExpansion

/-!
# The lifting theorem is not vacuous

A search problem has a rectangle-dag exactly if every input has a solution, so the problem of finding a falsified clause of an
unsatisfiable CNF has one. A monotone circuit of fan-in two is a rectangle-dag. There are unsatisfiable 3-CNFs that need linear
resolution width, and without that hypothesis the bound fails.
-/

namespace MonotoneMatching

open Finset Filter ProofSystems

section
variable {U W O : Type} {Solves : U → W → O → Prop}

/-- A rectangle-dag cannot cheat: every input is led to a leaf, where it finds a solution. -/
theorem RectangleDag.exists_solution (D : RectangleDag Solves) (x : U) (y : W) : ∃ o, Solves x y o := by
  obtain ⟨g, rows, columns⟩ := D.root
  have inside : x ∈ D.rows g ∧ y ∈ D.columns g := by simp [rows, columns]
  clear rows columns
  induction g using WellFoundedLT.induction with | _ g ih => ?_
  by_cases leaf : D.children g = ∅
  · exact (D.leaf g leaf).imp fun _ solves => solves x inside.1 y inside.2
  · obtain ⟨g', child, inside'⟩ := D.covered g leaf x inside.1 y inside.2
    exact ih g' (D.acyclic g g' child) inside'

/-- If every input has a solution, then all rectangles together form a rectangle-dag: split off one row or one column at a
time. -/
theorem nonempty_rectangleDag [Finite U] [Finite W] [Nonempty U] [Nonempty W] (total : ∀ x y, ∃ o, Solves x y o) :
    Nonempty (RectangleDag Solves) := by
  classical
  have := Fintype.ofFinite U
  have := Fintype.ofFinite W
  -- Number the rectangles in the order of their perimeters.
  obtain ⟨number, ordered⟩ := Complexity.Circuit.exists_listing fun R : Finset U × Finset W => #R.1 + #R.2
  generalize Fintype.card (Finset U × Finset W) = n at number ordered
  let node := number.symm
  have node_number (R) : node (number R) = R := number.symm_apply_apply R
  have split (g : Fin n) : ∃ children : Finset (Fin n), (∀ g' ∈ children, g' < g) ∧ #children ≤ 2 ∧
      (children ≠ ∅ → ∀ x ∈ (node g).1, ∀ y ∈ (node g).2, ∃ g' ∈ children, x ∈ (node g').1 ∧ y ∈ (node g').2) ∧
      (children = ∅ → ∃ o, ∀ x ∈ (node g).1, ∀ y ∈ (node g).2, Solves x y o) := by
    have smaller (g') : #(node g').1 + #(node g').2 < #(node g).1 + #(node g).2 → g' < g := by
      simpa [node] using ordered (node g') (node g)
    generalize node g = R at smaller
    obtain ⟨A, B⟩ := R
    by_cases rows : 1 < #A
    · obtain ⟨a, ha⟩ := card_pos.1 (Nat.zero_lt_of_lt rows)
      refine ⟨{number ({a}, B), number (A.erase a, B)}, fun g' child => smaller g' ?_, card_le_two,
        fun _ x hx y hy => ?_, by simp⟩
      · obtain rfl | rfl := (mem_insert.1 child).imp_right mem_singleton.1 <;>
          simp only [node_number, card_singleton, card_erase_of_mem ha] <;> omega
      · simpa [node_number, show x ∈ A from hx, show y ∈ B from hy] using em (x = a)
    by_cases columns : 1 < #B
    · obtain ⟨b, hb⟩ := card_pos.1 (Nat.zero_lt_of_lt columns)
      refine ⟨{number (A, {b}), number (A, B.erase b)}, fun g' child => smaller g' ?_, card_le_two,
        fun _ x hx y hy => ?_, by simp⟩
      · obtain rfl | rfl := (mem_insert.1 child).imp_right mem_singleton.1 <;>
          simp only [node_number, card_singleton, card_erase_of_mem hb] <;> omega
      · simpa [node_number, show x ∈ A from hx, show y ∈ B from hy] using em (y = b)
    -- A rectangle with at most one input is a leaf.
    obtain ⟨a, ha⟩ := card_le_one_iff_subset_singleton.1 (not_lt.1 rows)
    obtain ⟨b, hb⟩ := card_le_one_iff_subset_singleton.1 (not_lt.1 columns)
    refine ⟨∅, by simp, by simp, by simp, fun _ => (total a b).imp fun o solves x hx y hy => ?_⟩
    rwa [mem_singleton.1 (ha hx), mem_singleton.1 (hb hy)]
  choose children acyclic outdegree covered leaf using split
  exact ⟨{
    size := n, children, acyclic, outdegree, covered, leaf
    rows g := {x | x ∈ (node g).1}
    columns g := {y | y ∈ (node g).2}
    root := ⟨number (univ, univ), by simp [node_number]⟩ }⟩

end

/-- A monotone circuit of fan-in two is a rectangle-dag of the same size for its Karchmer–Wigderson problem: given an input that
it accepts and one that it rejects, find a variable that is 1 in the first and 0 in the second. -/
theorem MonotoneCircuit.exists_rectangleDag {ι : Type} [Nonempty ι] (C : MonotoneCircuit ι)
    (fanIn : ∀ g, (C.gate g).children.ncard ≤ 2) :
    ∃ D : RectangleDag fun (X : {X // C.Accepts X}) (Y : {Y // ¬C.Accepts Y}) i => i ∈ X.1 ∧ i ∉ Y.1, D.size = C.size := by
  classical
  have step (g) (X Y : Set ι) (hX : C.Fires X g) (hY : ¬C.Fires Y g) :
      (∃ i, C.gate g = .input i ∧ i ∈ X ∧ i ∉ Y) ∨ ∃ g' ∈ (C.gate g).children, C.Fires X g' ∧ ¬C.Fires Y g' := by
    cases h : C.gate g with
    | input i => exact .inl ⟨i, rfl, (fires_input h).1 hX, mt (fires_input h).2 hY⟩
    | and s =>
      obtain ⟨g', child, fails⟩ := not_forall₂.1 (mt (fires_and h).2 hY)
      exact .inr ⟨g', child, (fires_and h).1 hX g' child, fails⟩
    | or s =>
      obtain ⟨g', child, fires⟩ := (fires_or h).1 hX
      exact .inr ⟨g', child, fires, fun fires' => hY ((fires_or h).2 ⟨g', child, fires'⟩)⟩
  refine ⟨{
    size := C.size
    children g := (C.gate g).children.toFinset
    acyclic g g' child := C.acyclic g g' (Set.mem_toFinset.1 child)
    outdegree g := (Set.ncard_eq_toFinset_card' _).ge.trans (fanIn g)
    rows g := {X | C.Fires X.1 g}
    columns g := {Y | ¬C.Fires Y.1 g}
    root := ⟨C.output, Set.eq_univ_of_forall (·.2), Set.eq_univ_of_forall (·.2)⟩
    covered g inner X hX Y hY := ?_
    leaf g leaf := ?_ }, rfl⟩
  · obtain ⟨i, h, -⟩ | ⟨g', child, both⟩ := step g X Y hX hY
    exacts [(inner (Set.toFinset_eq_empty.2 (by rw [h]; rfl))).elim, ⟨g', Set.mem_toFinset.2 child, both⟩]
  · have variable_read (X Y : Set ι) (hX : C.Fires X g) (hY : ¬C.Fires Y g) : ∃ i, C.gate g = .input i ∧ i ∈ X ∧ i ∉ Y :=
      (step g X Y hX hY).resolve_right fun ⟨_, child, _⟩ => notMem_empty _ (leaf ▸ Set.mem_toFinset.2 child)
    by_cases input : ∃ i, C.gate g = .input i
    · refine input.imp fun i hi X hX Y hY => ?_
      obtain ⟨j, hj, differ⟩ := variable_read X Y hX hY
      rwa [Gate.input.inj (hi.symm.trans hj)]
    · exact ⟨Classical.arbitrary ι, fun X hX Y hY => (input ((variable_read X Y hX hY).imp fun _ => And.left)).elim⟩

instance {J : ℕ} : Finite (Share J) :=
  .of_injective (fun x => (x.table, x.position)) fun ⟨_, _⟩ ⟨_, _⟩ same => by cases same; rfl

/-- The rectangle-dags of which the lifting theorem speaks exist for every unsatisfiable CNF. -/
theorem nonempty_rectangleDag_falsifiedClause {v J : ℕ} {F : CNF (Fin v)} (unsatisfiable : ¬F.Satisfiable) (hJ : 0 < J) :
    Nonempty (RectangleDag (FalsifiedClause F J)) := by
  have : Nonempty (Share J) := ⟨fun _ => false, 0, hJ⟩
  refine nonempty_rectangleDag fun x y => not_not.1 fun none => unsatisfiable ⟨fun u => gadget (x u) (y u), fun C hC => ?_⟩
  exact not_not.1 fun falsified => none ⟨C, hC, falsified⟩

/-- The CNF `z₀ ∧ ¬z₀` has rectangle-dags whose size does not grow with the number of variables. -/
theorem exists_small_rectangleDag {J : ℕ} (hJ : 0 < J) : ∃ s, ∀ v,
    ∃ D : RectangleDag (FalsifiedClause (v := v + 1) [[(0, true)], [(0, false)]] J), D.size = s := by
  have : Nonempty (Share J) := ⟨fun _ => false, 0, hJ⟩
  -- Evaluate the first gadget, and ignore the others.
  obtain ⟨D⟩ := nonempty_rectangleDag (Solves := fun x y : Share J => (gadget x y = ·)) fun _ _ => ⟨_, rfl⟩
  refine ⟨D.size, fun v => ⟨{
    size := D.size, children := D.children, acyclic := D.acyclic, outdegree := D.outdegree
    rows g := {x | x 0 ∈ D.rows g}
    columns g := {y | y 0 ∈ D.columns g}
    root := D.root.imp fun g h => by simp [h.1, h.2]
    covered g inner x hx y hy := D.covered g inner _ hx _ hy
    leaf g leaf := ?_ }, rfl⟩⟩
  obtain ⟨b, value⟩ := D.leaf g leaf
  exact ⟨[(0, !b)], fun x hx y hy => ⟨by cases b <;> simp, by simp [Clause.Holds, value _ hx _ hy]⟩⟩

/-- The hypothesis of the lifting theorem is met by a random 3-CNF with `8 v` clauses, which is also unsatisfiable. -/
theorem exists_cnf_of_linear_width : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∃ v₀ : ℕ, ∀ v ≥ v₀, ∃ F : CNF (Fin v),
    F.WidthAtMost 3 ∧ ¬F.Satisfiable ∧ ¬∃ lines, Resolution.Refutation F lines ∧ lines.WidthAtMost ⌊η * v⌋₊ := by
  obtain ⟨α, hα, expands⟩ :=
    RandomCNF.exists_tendsto_boundaryExpands (k := 3) (c := 1 / 2) (Δ := 8) (by norm_num) (by norm_num) (by norm_num)
  have likely := RandomCNF.tendsto_one_and
    (RandomCNF.tendsto_unsatisfiable (k := fun _ => 3) (m := fun v => 8 * v)
      ((eventually_ge_atTop 3).mono fun _ h => ⟨h, le_rfl⟩))
    (expands (fun v => 8 * v) (.of_forall fun v => by simp))
  refine ⟨min 1 (α / 4), lt_min one_pos (by positivity), min_le_left _ _, eventually_atTop.1 ?_⟩
  filter_upwards [likely.eventually (lt_mem_nhds one_pos), eventually_ge_atTop ⌈α⁻¹⌉₊] with v possible large
  obtain ⟨ω, good⟩ := not_forall.1 fun none => possible.ne' (RandomCNF.prob_eq_zero none)
  obtain ⟨unsatisfiable, expander⟩ := not_not.1 good
  refine ⟨ω.toCNF, ω.widthAtMost, unsatisfiable, fun ⟨lines, refutation, narrow⟩ => ?_⟩
  have radius : 1 ≤ α * v := (mul_inv_cancel₀ hα.ne').symm.trans_le (mul_le_mul_of_nonneg_left (Nat.ceil_le.1 large) hα.le)
  obtain ⟨C, line, wide⟩ := Resolution.exists_wide_line radius (by norm_num) expander refutation
  have short := (Nat.le_floor_iff (mul_nonneg (le_min zero_le_one (by positivity)) v.cast_nonneg)).1 (narrow C line)
  linarith [mul_le_mul_of_nonneg_right (min_le_right 1 (α / 4)) (v.cast_nonneg (α := ℝ))]

/-- Lemma 4.4 needs its bound on the width: if every assignment violates a constraint, then some circuit is labeled by DNFs that
fix all the nodes. -/
theorem exists_labeling {V A Constraint : Type} [Fintype V] [Finite A] [AddCommGroup A]
    {Violates : (V → A) → Constraint → Prop} (total : ∀ z, ∃ c, Violates z c) :
    ∃ C : MonotoneCircuit Unit, Nonempty (Labeling Violates (Fintype.card V) C) := by
  classical
  have := Fintype.ofFinite A
  -- An OR over all `a` of an AND over all `b`. A gate knows both vectors, the first, or none.
  let rank : Option ((V → A) × Option (V → A)) → ℕ := fun | none => 2 | some (_, none) => 1 | some (_, some _) => 0
  obtain ⟨number, ordered⟩ := Complexity.Circuit.exists_listing rank
  let gate : Option ((V → A) × Option (V → A)) → Gate Unit (Fin _) := fun
    | none => .or (Set.range fun a => number (some (a, none)))
    | some (a, none) => .and (Set.range fun b => number (some (a, some b)))
    | some (_, some _) => .input ()
  have wide (D : Set (V → A)) : IsDNF (Fintype.card V) D := fun a ha =>
    ⟨univ, le_rfl, fun z hz => by rwa [show z = a from funext fun u => hz u (mem_univ u)]⟩
  refine ⟨⟨_, fun g => gate (number.symm g), number.surjective.forall.2 ?_, number none⟩, ⟨{
    pos g := {a | ∀ p ∈ number.symm g, a = p.1}
    neg g := {b | ∀ p ∈ number.symm g, ∀ b' ∈ p.2, b = b'}
    pos_dnf _ := wide _
    neg_dnf _ := wide _
    output := by simp
    or := number.surjective.forall.2 ?_
    and := number.surjective.forall.2 ?_
    input := number.surjective.forall.2 ?_ }⟩⟩
  · rintro (_ | ⟨a, _ | b⟩) g' child <;> simp only [Equiv.symm_apply_apply, gate, Gate.children] at child
    · obtain ⟨a, rfl⟩ := child; exact ordered _ _ (by simp [rank])
    · obtain ⟨a, rfl⟩ := child; exact ordered _ _ (by simp [rank])
    · cases child
  all_goals rintro (_ | ⟨a, _ | b⟩) s h <;> simp only [Equiv.symm_apply_apply, gate] at h <;> cases h <;> simp [total]

end MonotoneMatching
