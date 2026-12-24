import QuantumIdealCipher.MerkleDamgard.Tree
import QuantumIdealCipher.MerkleDamgard.Cells

/-! # A call of the iteration's simulator touches one cell

It is the cell of a message, for the inner part of that message's state, or else a cell of the private copy of the
primitive. So a call is a change of format that brings this cell to the front, one query to it, and the change of format
undone. -/

noncomputable section
namespace QuantumIdealCipher.MerkleDamgard
open Matrix Shared.Quantum Complexity
open QuantumSponge (Setting Iteration Reading)
open scoped Kronecker
set_option synthInstance.maxSize 2048
attribute [local irreducible] found

/-! ## The change of format -/

section
variable (ℓ o c : ℕ)

/-- The query and the response, the inner parts of the messages, and the private copy of the primitive. -/
abbrev Raw : Type :=
  (Word (o + c + 1) × Word (o + c)) × Finset (Word ℓ × Word c) × Finset (Word (o + c + 1) × Word (o + c))

/-- A cell of each table with its response. One of the two is active. -/
abbrev Front : Type := (Bool × Word c × Option (Word c)) × Bool × Word (o + c) × Option (Word (o + c))

/-- The query, the node that was found, and the tables without the active cell. -/
abbrev Back : Type :=
  Word (o + c + 1) × Option (Option (Word ℓ)) × Finset (Word ℓ × Word c) × Finset (Word (o + c + 1) × Word (o + c))

variable {ℓ o c} (hash next : Word o)

/-- Here `hash` is the hash of the node that is found, and `next`, the hash of its child, is added to the response on
the way. -/
def front : Raw ℓ o c → Front o c
  | ((z, response), g, D) =>
    (target z hash (found z g)).elim ((false, 0, none), true, response, lookup D z)
      fun w => ((true, innerPart response, lookup g w), false, Fin.append (outerPart response + next) 0, none)

def back : Raw ℓ o c → Back ℓ o c
  | ((z, _), g, D) =>
    let aim := target z hash (found z g)
    (z, found z g, setAt g aim none, setAt D (aim.elim (some z) fun _ => none) none)

def rejoin : Front o c → Back ℓ o c → Raw ℓ o c
  | ((_, inner, cell), _, response, cell'), (z, node, g, D) =>
    let aim := target z hash node
    ((z, aim.elim response fun _ => Fin.append (outerPart response + next) inner),
      setAt g aim cell, setAt D (aim.elim (some z) fun _ => none) cell')

/-- The same data in the registers of the sponge paper's simulator (note 000094). -/
def spread (x : Raw ℓ o c) : (Word (o + c + 1) × Word (o + c)) × (setting ℓ o c).Memory := (x.1, cells o x.2.1, x.2.2)

variable (o c) in
/-- A query to the active cell. -/
def frontQuery : Op (Front o c) := cellQuery (Word c) ⊗ₖ cellQuery (Word (o + c))

variable {hash next} {x : Raw ℓ o c} (inner : IsTable x.2.1) (copy : IsTable x.2.2)
include inner copy

theorem rejoin_front : rejoin hash next (front hash next x) (back hash x) = x := by
  obtain ⟨⟨z, response⟩, g, D⟩ := x
  simp only [rejoin, front, back]
  cases target z hash (found z g) <;>
    simp [setAt_lookup (E := g) inner, setAt_lookup (E := D) copy, add_add_cancel_right]

/-- Whatever the query makes of the active cell, the format can be undone. -/
theorem front_rejoin {u : Front o c} (nonzero : frontQuery o c u (front hash next x) ≠ 0) :
    front hash 0 (rejoin hash 0 u (back hash x)) = u ∧ back hash (rejoin hash 0 u (back hash x)) = back hash x := by
  obtain ⟨⟨z, response⟩, g, D⟩ := x
  revert nonzero
  simp only [frontQuery, rejoin, front, back, setAt_setAt, found_setAt (g := g) inner, and_true]
  rcases u with ⟨⟨_ | _, _⟩, _ | _, _⟩ <;> cases target z hash (found z g) <;>
    simp +contextual [cellQuery_idle, cellQuery_active, lookup_setAt (E := g) inner, lookup_setAt (E := D) copy]

end

/-! ## The two kinds of call -/

variable {ℓ o c : ℕ} {f : (setting ℓ o c).paths → Word (o + c)} {z : Word (o + c + 1)} {g : Finset (Word ℓ × Word c)}
  {D : Finset (Word (o + c + 1) × Word (o + c))}

theorem unpack_mul_of_route {B : Type} {memory : B → (setting ℓ o c).Memory} {route}
    (same : ∀ b, (setting ℓ o c).routeOf z f (memory b) = route) :
    ((setting ℓ o c).reading id f z).unpack * basisMap memory = (setting ℓ o c).unpackOn z route * basisMap memory := by
  rw [mul_basisMap, mul_basisMap]
  exact Matrix.ext fun m b => congrArg (fun route => (setting ℓ o c).unpackOn z route m (memory b)) (same b)

theorem lookup_copy (cell) : (setting ℓ o c).prim.lookup z (setAt D (some z) cell) = cell := by
  cases answer : (setting ℓ o c).prim.lookup z (setAt D (some z) cell) with
  | none =>
    refine (Option.eq_none_iff_forall_ne_some.2 fun a full => IdealOracle.lookup_eq_none.1 answer ⟨a, ?_⟩).symm
    show (z, a) ∈ _
    simp [mem_setAt, full]
  | some a =>
    have mem : (z, a) ∈ _ := IdealOracle.entry_mem_of_lookup answer
    simpa [mem_setAt, eq_comm] using mem

/-- A query that continues no message goes to the private copy. -/
theorem query_off_tree (copy : IsTable D) (route : ∀ D, (setting ℓ o c).routeOf z f (cells o g, D) = none)
    (y response cell) :
    Reading.query ((setting ℓ o c).reading id f) y ((z, response), cells o g, setAt D (some z) cell) =
      ∑ x : Word (o + c) × _, if y = ((z, x.1), cells o g, setAt D (some z) x.2)
        then cellQuery _ (true, x) (true, response, cell) else 0 := by
  refine query_apply_of_cell (memory := fun cell => (cells o g, setAt D (some z) cell)) id id ?_ (fun b cell => ?_) ..
  · have compresses := compress_mul_cell copy z
    rw [unpack_mul_of_route fun _ => route _]
    rw [mul_basisMap] at compresses ⊢
    ext ⟨g', D'⟩ cell
    by_cases same : g' = cells o g
    · simpa [Setting.unpackOn, same, Matrix.mul_apply, basisMap_apply] using congrFun₂ compresses D' cell
    · simp [Setting.unpackOn, same, Matrix.mul_apply, basisMap_apply]
  · simp only [Setting.reading, route, Setting.answerOn]
    rw [show IdealOracle.lookup _ z _ = cell from lookup_copy (ℓ := ℓ) cell]
    cases cell <;> rfl

theorem cells_setAt (table : IsTable g) (w : Word ℓ) (cell) :
    cells o (setAt g (some w) cell) = Function.update (cells o g) ⟨_, numeral_mem w⟩ cell := by
  funext ⟨path, mem⟩
  obtain ⟨w', -, rfl⟩ := Finset.mem_image.1 mem
  simp [cells, lookup_setAt table, Function.update_apply]

theorem onCell_mul_update {I A M : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] [Fintype M]
    [DecidableEq M] (U : Op A) (i : I) (t : I → A) (m : M) :
    onCell i U ⊗ₖ (1 : Op M) * basisMap (fun a => (Function.update t i a, m)) =
      basisMap (fun a => (Function.update t i a, m)) * U := by
  refine mul_basisMap_eq (fun _ _ same => by simpa using congrFun (congrArg Prod.fst same) i)
    (fun _ _ => by simp +contextual [onCell]) fun ⟨t', m'⟩ a nonzero => ?_
  obtain ⟨first, second⟩ := mul_ne_zero_iff.1 nonzero
  refine ⟨t' i, Prod.ext (Function.update_eq_iff.2 ⟨rfl, fun j other => ?_⟩) (ite_ne_right_iff.1 second).1.symm⟩
  by_contra differs
  exact first (ite_eq_right fun agree => differs ((agree j other).trans (Function.update_of_ne other ..)).symm)

/-- A query that leads to the message `w` gets the hash of `w` as its outer part, and its inner part from the cell of
`w`. -/
theorem query_on_tree (table : IsTable g) {w : Word ℓ} {path : List F2} (child : numeral w = path ++ [z 0])
    (route : ∀ cell, (setting ℓ o c).routeOf z f (cells o (setAt g (some w) cell), D) = some (path, z 0))
    (y outer inner cell) :
    Reading.query ((setting ℓ o c).reading id f) y ((z, Fin.append outer inner), cells o (setAt g (some w) cell), D) =
      ∑ x : Word c × _, if y = ((z, Fin.append (outer + hashOf f w) x.1), cells o (setAt g (some w) x.2), D)
        then cellQuery _ (true, x) (true, inner, cell) else 0 := by
  have source : Iteration.source ((setting ℓ o c).prim.point z) (path, z 0) = numeral w := child.symm
  refine query_apply_of_cell (memory := fun cell => (cells o (setAt g (some w) cell), D)) (Fin.append outer)
    (Fin.append (outer + hashOf f w)) ?_ (fun b cell => ?_) ..
  · rw [unpack_mul_of_route route]
    simp only [Setting.unpackOn, source, Setting.openCell, dite_eq_left (numeral_mem (o := o) (c := c) w), cells_setAt table]
    exact onCell_mul_update ..
  · have read : (setting ℓ o c).extend none (cells o (setAt g (some w) cell)) (numeral w) = cell := by
      rw [Setting.extend, dite_eq_left (numeral_mem w), cells_setAt table, Function.update_self]
    simp only [Setting.reading, route, Setting.answerOn, source, read]
    simp [Iteration.reply, Iteration.stateAt, append_add, hashOf]
    rfl

/-- **A call is one query to the cell in front.** -/
theorem call_apply {x : Raw ℓ o c} (inner : IsTable x.2.1) (copy : IsTable x.2.2) {hash next : Word o}
    (hhash : hash = hashOf f ((found x.1.1 x.2.1).join.getD 0))
    (hnext : next = hashOf f (child x.1.1 (found x.1.1 x.2.1).join)) (y) :
    Reading.query ((setting ℓ o c).reading id f) y (spread x) =
      ∑ u, if y = spread (rejoin hash 0 u (back hash x)) then frontQuery o c u (front hash next x) else 0 := by
  obtain ⟨⟨z, response⟩, g, D⟩ := x
  dsimp only at inner copy hhash hnext
  have route (cell D) := routeOf_eq (z := z) (f := f) (hash := hash)
    (isTable_setAt (key := target z hash (found z g)) (cell := cell) inner)
    (fun w node => by rw [hhash, ← found_setAt inner hash cell, node]; rfl) D
  simp only [found_setAt inner] at route
  simp only [frontQuery, rejoin, front, back, spread, setAt_setAt]
  cases aim : target z hash (found z g) with
  | none =>
    have route (D) : (setting ℓ o c).routeOf z f (cells o g, D) = none := by
      refine (setAt_none (E := g) ▸ aim ▸ route none D).trans ?_
      simpa only [target, Option.bind_eq_none_iff, ite_eq_right_iff, reduceCtorEq] using aim
    simp only [Option.elim_none, sum_second_active, setAt_none]
    rw [← query_off_tree copy route, setAt_lookup copy]
  | some w =>
    obtain ⟨p, node, continues, rfl⟩ := target_eq_some aim
    have route (cell) := (aim ▸ route cell D).trans (by rw [node]; exact ite_eq_left continues : _ = some (pathOf p, z 0))
    simp only [Option.elim_some, sum_first_active, setAt_none, outerPart_append, add_zero, hnext, node,
      Option.join_some]
    rw [← query_on_tree inner continues.2 route, setAt_lookup inner, append_parts]

end QuantumIdealCipher.MerkleDamgard
