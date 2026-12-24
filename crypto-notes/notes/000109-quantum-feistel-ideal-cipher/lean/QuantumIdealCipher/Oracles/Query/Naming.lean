import QuantumIdealCipher.Oracles.Query.Sketches
import QuantumIdealCipher.Oracles.Held
import QuantumIdealCipher.TestCircuits.Frame

/-! # The steps of a query, on formal variables

While a query is being answered, the output words of the cursor's cell have names, and the spare words of the later
cells do not. This file runs each of the four steps on such a sketch. The uniformity test turns out to ask exactly
whether the answer is `Free`. -/

noncomputable section
namespace QuantumIdealCipher
open Classical Submodule
variable {σ : Shape} {s k : ℕ} {C W V : Type} [AddCommGroup V] [Module F2 V] {K : Submodule F2 V}

/-! ## Registers without names -/

/-- The sketch in which the registers in `spare` have no names. -/
def Sketch.hide (spare : W → Prop) (u : C × (W → V)) : Sketch C W V :=
  (u.1, fun i => if spare i then none else some (u.2 i))

/-- A linear step that neither reads nor moves the spare registers. -/
theorem TestCircuit.Moves.hide [Fintype W] [DecidableEq W] {spare : W → Prop} {S : Step C W}
    (linear : ∃ π M, S = .linear π M) (u : C × (W → V))
    (fixes : ∀ j, spare j → act (S.matrix u.1) (Form.reg j) = Form.reg j) :
    Moves [S] K (.hide spare u) (.hide spare (S.run (fun _ _ _ => False) u)) := by
  obtain ⟨π, M, rfl⟩ := linear
  have sums (N : (Matrix W W F2)ˣ) (x : W → V) (fixes : ∀ j, spare j → act N (Form.reg j) = Form.reg j) (i v)
      (value : (if spare i then none else some (act N x i)) = some v) :
      Sums (fun i => if spare i then none else some (x i)) (N.val i) v := by
    split_ifs at value with named
    have unread (j) (hj : spare j) : N.val i j = 0 := by
      have ne : i ≠ j := fun same => named (same ▸ hj)
      simpa [act, combine_eq_sum, Form.reg_apply, ne] using congrFun (fixes j hj) i
    refine ⟨fun j hj => unread j (by simpa using hj), Option.some.inj value ▸ Finset.sum_congr rfl fun j _ => ?_⟩
    by_cases hj : spare j <;> simp [hj, unread]
  refine .linear π (sums _ _ fixes) fun i v value => sums _ _ (fun j hj => ?_) i v ?_
  · exact (congrArg _ (fixes j hj).symm).trans (act_inv_act _ _)
  · exact (congrArg (fun x : W → V => if spare i then none else some (x i)) (act_inv_act (M u.1) u.2)).trans value

namespace Query
variable {z : Point σ V} {y : σ.Block V} {T : Table σ s V} {spot : Spot s}

/-- The output words of the cells from `k` on. -/
def SpareFrom (k : ℕ) : σ.Port ⊕ Cells σ s → Prop
  | .inl _ => False
  | .inr c => k ≤ c.1.val ∧ ∃ l, c.2 = σ.answered false l

/-- The registers in the middle of a query, when the output words at the spot have names. -/
abbrev during (z : Point σ V) (y : σ.Block V) (T : Table σ s V) (spot : Spot s) (cursor : Cursor s) :
    Sketch (σ.Request × Hidden σ s) (σ.Port ⊕ Cells σ s) V :=
  .hide (SpareFrom (spot.1 + 1)) (state z y T cursor)

/-- The span of `K` and the words in the port. -/
def withPort (K : Submodule F2 V) (z : Point σ V) (y : σ.Block V) : Submodule F2 V :=
  K ⊔ span F2 (Set.range (Sum.elim z.word y))

theorem withPort_le {U : Submodule F2 V} : withPort K z y ≤ U ↔ K ≤ U ∧ z.In U ∧ ∀ l, y l ∈ U := by
  simp only [withPort, sup_le_iff, span_le, Set.range_subset_iff]
  exact and_congr_right fun _ => Sum.forall

omit [Module F2 V] in
theorem atPort_sketch (h : T.Filled k) : Sketch.atPort z y T.sketch = .hide (SpareFrom k) (state z y T none) := by
  refine Prod.ext rfl (funext ?_)
  rintro (i | c)
  · exact (ite_eq_right id).symm
  · exact if_congr (and_congr_left' h.occupied.eq_none) rfl rfl

/-! ## The search and the two linear steps -/

theorem look_moves (h : T.1.Occupied k) (le : k ≤ spot.1 + 1) {u : Spot s × Bool} (finds : T.1.Finds (T.Hit z) u) :
    TestCircuit.Moves [look σ s] K (during z y T spot none) (during z y T spot (some u)) := by
  have compares (i a) (occupied : T.1.1 i ≠ none) :
      (knowledge K (during z y T spot none).2).Passes .equality (compare z.back (i, a)) ↔
        T.2 (i, σ.asked z.back a) = z.word a := by
    have sums : Sums (during z y T spot none).2 (compare z.back (i, a)) (T.2 (i, σ.asked z.back a) + z.word a) :=
      Sums.add (.reg (ite_eq_right fun spare => occupied (h.eq_none.2 (le.trans spare.1)))) (.reg (ite_eq_right id))
    rw [Knowledge.equality_iff, ← xor_eq_zero]
    exact ⟨fun zero => sums.2.symm.trans zero.2, fun zero => zero ▸ sums⟩
  refine Prod.ext ((next_look z T none compares).trans ?_) rfl
  rw [Equiv.swap_apply_left, Labels.find_eq_some.2 finds]
  rfl

theorem restore_moves (found : Bool) : TestCircuit.Moves [restore σ s] K (during z y T spot (some (spot, found)))
    (during z y (restored z T (some (spot, found))) spot (some (spot, found))) := by
  rw [during, during, ← run_restore z y T _ fun _ _ _ => False]
  refine .hide ⟨_, _, rfl⟩ _ ?_
  rintro (j | ⟨j, p⟩) spare
  · exact spare.elim
  have beyond : spot.1.val < j := spare.1
  simp only [Step.matrix, act_matrixOf, combine_restoreWords]
  ext (i | ⟨i, p'⟩)
  · rfl
  cases found
  · rfl
  have stays : spot.swap i = j ↔ i = j := by rw [← spot.swap.injective.eq_iff, spot.swap_swap, spot.swap_of_lt beyond]
  have zero : (Point.entry ⟨z.back, z.tag, fun _ => (0 : F2)⟩ 0).word p' = 0 := by cases p' <;> simp [Point.entry]
  by_cases new : spot.swap i = spot.1 <;>
    simp [restoreWords, state, restored, Table.put, Form.reg_apply, zero, ← stays, new, Fin.ne_of_val_ne beyond.ne]

theorem add_moves : TestCircuit.Moves [add σ s] K (during z y T spot (some (spot, true)))
    (during z (y + T.output spot.1) T spot (some (spot, true))) := by
  rw [during, during, show T.output spot.1 = answer T (some (spot, true)) from rfl,
    ← run_add z y T _ fun _ _ _ => False]
  refine .hide ⟨_, _, rfl⟩ _ ?_
  rintro (j | ⟨j, p⟩) spare
  · exact spare.elim
  have ne : spot.1 ≠ j := Fin.ne_of_val_ne (Nat.ne_of_lt spare.1)
  simp only [Step.matrix, act_matrixOf, combine_addWords]
  ext ((i | i) | i) <;> simp [addWords, state, answer, Table.output, Form.reg_apply, ne]

/-! ## The uniformity test -/

section Test
variable (h : T.Ready z spot) {cursor : Cursor s} {l : Fin σ.width}
include h

theorem free_of_passes (passes :
      (knowledge K (during z y T spot cursor).2).Passes .uniformity (.reg (.inr (spot.1, σ.answered false l)))) :
    Free (withPort K z y) (insert (z.entry (T.output spot.1)) T.content) (z.entry (T.output spot.1))
      (σ.answered z.back l) := by
  obtain ⟨f, known, values⟩ := Knowledge.uniformity_iff.1 passes
  have port (i) : f (Sum.elim z.word y i) = 0 := (values (.inl i) _ (ite_eq_right id)).trans (by simp [Form.reg_apply])
  have cells (i : Fin s) (p) (le : i.val ≤ spot.1) :
      f (T.2 (i, p)) = if i = spot.1 ∧ p = σ.answered false l then 1 else 0 := by
    simpa [Form.reg_apply, state] using values (.inr (i, p)) _ (ite_eq_right fun spare => le.not_gt spare.1)
  refine ⟨f, (withPort_le (U := LinearMap.ker f)).2 ⟨known, fun a => port (.inl a), fun l => port (.inr l)⟩, ?_, ?_⟩
  · simp [Table.output, cells]
  rintro e (rfl | old) p ne
  · rcases σ.asked_or_answered z.back p with ⟨a, rfl⟩ | ⟨l', rfl⟩
    · rw [z.entry_asked]
      exact port (.inl a)
    · rw [z.entry_answered, Table.output, cells _ _ le_rfl]
      exact ite_eq_right fun same => ne (by rw [σ.answered_injective _ same.2])
  · obtain ⟨i, cell⟩ := Table.mem_content.1 old
    have earlier := h.filled.lt_of_cell cell
    obtain ⟨tag, -, rfl⟩ := Option.map_eq_some_iff.1 cell
    exact (cells i p earlier.le).trans (ite_eq_right fun same => Fin.ne_of_val_ne earlier.ne same.1)

theorem passes_of_free
    (free : Free (withPort K z y) (insert (z.entry (T.output spot.1)) T.content) (z.entry (T.output spot.1))
      (σ.answered z.back l)) :
    (knowledge K (during z y T spot cursor).2).Passes .uniformity (.reg (.inr (spot.1, σ.answered false l))) := by
  obtain ⟨f, outside, one, others⟩ := free
  obtain ⟨known, point, response⟩ := (withPort_le (U := LinearMap.ker f)).1 outside
  refine Knowledge.uniformity_iff.2 ⟨f, known, fun w v value => ?_⟩
  obtain ⟨named, rfl⟩ : ¬ SpareFrom (spot.1 + 1) w ∧ (state z y T cursor).2 w = v := by simpa [Sketch.hide] using value
  rcases w with (a | l') | ⟨i, p⟩
  · exact (point a).trans (by simp [Form.reg_apply])
  · exact (response l').trans (by simp [Form.reg_apply])
  show f (T.2 (i, p)) = _
  rcases cell : T.cell i with _ | e
  · -- The named words of an empty cell are zero, or belong to the new answer.
    have unused := h.filled.cell_eq_none.1 cell
    rcases σ.asked_or_answered false p with ⟨a, rfl⟩ | ⟨l', rfl⟩
    · simp [h.filled.blank i unused, Form.reg_apply, σ.asked_ne_answered]
    obtain rfl : i = spot.1 := Fin.ext (le_antisymm (not_lt.1 fun beyond => named ⟨beyond, l', rfl⟩) unused)
    by_cases same : l' = l
    · simpa [Form.reg_apply, same, Table.output] using one
    · simpa [Form.reg_apply, (σ.answered_injective _).eq_iff, same, Table.output] using
        others _ (.inl rfl) (σ.answered z.back l')
  · have old := Table.mem_content.2 ⟨i, cell⟩
    have ne : i ≠ spot.1 := Fin.ne_of_val_ne (h.filled.lt_of_cell cell).ne
    have zero := others e (.inr old) p fun same => h.notMem _ ((Prod.mk.inj same).1 ▸ old :)
    obtain ⟨tag, -, rfl⟩ := Option.map_eq_some_iff.1 cell
    simpa [Form.reg_apply, ne] using zero

end Test
end Query
end QuantumIdealCipher
