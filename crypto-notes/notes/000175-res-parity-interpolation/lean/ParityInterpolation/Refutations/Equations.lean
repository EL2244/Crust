import Shared.Complexity.PolyTime.Search.Elimination
import Shared.Complexity.Circuit.Bool
import Shared.ProofSystems.ParityResolution.Basic

/-!
# Linear equations modulo 2

The set on which a linear clause is false is affine: with any three points it contains their sum. From this we get that an
inference asks for the value of one form (Lemma 5.2). By linear algebra, a clause in `m` variables needs only `m + 1`
equations. All the computing in Section 5 is done by one test, for whether a system of equations has a solution.
-/

namespace ParityInterpolation

open Finset Complexity ProofSystems

section

variable {V : Type} {u v w : V → Bool} {C P Q : LinearClause V}

/-- The variables of a list of clauses. -/
def variablesOf (Φ : List (LinearClause V)) : List V := Φ.flatMap fun C => C.flatMap Prod.fst

theorem parity_congr {h : List V} (agree : ∀ i ∈ h, u i = v i) : parity u h = parity v h := by
  induction h <;> simp_all [parity]

theorem parity_sum_three (h : List V) : parity (fun i => u i ^^ v i ^^ w i) h = (parity u h ^^ parity v h ^^ parity w h) := by
  rw [parity_xor, parity_xor]

theorem not_holds_iff : ¬C.Holds u ↔ ∀ e ∈ C, parity u e.1 = !e.2 := by
  simp only [LinearClause.Holds, not_exists, not_and, Bool.eq_not]

theorem not_holds_sum_three (hu : ¬C.Holds u) (hv : ¬C.Holds v) (hw : ¬C.Holds w) : ¬C.Holds fun i => u i ^^ v i ^^ w i := by
  rw [not_holds_iff] at *
  exact fun e he => by rw [parity_sum_three, hu e he, hv e he, hw e he]; simp

/-- `C'` is false wherever `C` is false and the form `h` has the value `b`. -/
def Leads (C : LinearClause V) (h : List V) (b : Bool) (C' : LinearClause V) : Prop :=
  ∀ a, ¬C.Holds a → parity a h = b → ¬C'.Holds a

/-- **Lemma 5.2.** If `C` follows from `P` and `Q`, then the value of one form tells which of them is false. The form is zero or
occurs in `P`, so it can be found by trying. -/
theorem exists_splitting_form (follows : ∀ a, P.Holds a → Q.Holds a → C.Holds a) :
    ∃ h ∈ [] :: P.map Prod.fst, ∀ b, Leads C h b P ∨ Leads C h b Q := by
  by_cases always : (∀ a, ¬C.Holds a → ¬P.Holds a) ∨ ∀ a, ¬C.Holds a → ¬Q.Holds a
  · exact ⟨[], .head _, fun _ => always.imp (fun h a ha _ => h a ha) fun h a ha _ => h a ha⟩
  push Not at always
  obtain ⟨⟨u, Cu, e, he, eu⟩, v, Cv, Qv⟩ := always
  have ev := not_holds_iff.1 (fun Pv => Cv (follows v Pv Qv)) e he
  have toQ : Leads C e.1 e.2 Q := fun a Ca ea Qa => Ca (follows a ⟨e, he, ea⟩ Qa)
  -- Were `P` true at `w`, then `Q` would be false at `u`, at `w` and at `u + v + w`, and so at `v`.
  have toP : Leads C e.1 (!e.2) P := fun w Cw ew Pw =>
    not_holds_sum_three (toQ u Cu eu) (fun Qw => Cw (follows w Pw Qw))
      (toQ _ (not_holds_sum_three Cu Cv Cw) (by rw [parity_sum_three, eu, ev, ew]; simp))
      (by rwa [show (fun i => u i ^^ w i ^^ (u i ^^ v i ^^ w i)) = v from funext fun i => by cases u i <;> cases w i <;> simp])
  exact ⟨e.1, .tail _ (List.mem_map_of_mem he), fun b =>
    (Bool.eq_or_eq_not b e.2).symm.imp (by rintro rfl; exact toP) (by rintro rfl; exact toQ)⟩

end

/-! ## Forms as vectors -/

/-- The coefficients of the first `m` variables in a form. -/
def coefficients (m : ℕ) (h : List ℕ) (j : Fin m) : F2 := h.count j.val

variable {m : ℕ}

theorem ofBool_parity {h : List ℕ} (lt : ∀ v ∈ h, v < m) (a : ℕ → Bool) :
    F2.ofBool (parity a h) = coefficients m h ⬝ᵥ fun j => F2.ofBool (a j) := by
  induction h with
  | nil => simp [parity, coefficients, dotProduct, F2.ofBool]
  | cons v h ih =>
    have first : coefficients m (v :: h) = coefficients m h + Pi.single ⟨v, lt v (.head _)⟩ 1 := by
      ext j
      simp [coefficients, List.count_cons, Pi.single_apply, Fin.ext_iff, eq_comm (a := v)]
    rw [first, add_dotProduct, single_one_dotProduct, ← ih fun v hv => lt v (.tail _ hv), parity]
    cases a v <;> cases parity a h <;> rfl

theorem parity_eq_iff {h : List ℕ} (lt : ∀ v ∈ h, v < m) {a : ℕ → Bool} {b : Bool} :
    parity a h = b ↔ (coefficients m h ⬝ᵥ fun j => F2.ofBool (a j)) = F2.ofBool b := by
  rw [← ofBool_parity lt, (Function.LeftInverse.injective F2.toBool_ofBool).eq_iff]

/-! ## Short clauses -/

/-- A form needs each variable at most once. -/
theorem exists_short_form {h : List ℕ} (lt : ∀ v ∈ h, v < m) : ∃ h' ⊆ h, h'.length ≤ m ∧ ∀ a, parity a h' = parity a h := by
  let odd := (List.range m).filter fun v => (h.count v : F2) ≠ 0
  have sub : odd ⊆ h := fun v hv => by_contra fun absent => by simp [odd, List.count_eq_zero.2 absent] at hv
  have same : coefficients m odd = coefficients m h := funext fun j => by
    simp only [coefficients, odd, (List.nodup_range.filter _).count, List.mem_filter, List.mem_range, j.2, true_and]
    generalize (h.count j.val : F2) = t
    decide +revert
  exact ⟨odd, sub, (List.length_filter_le ..).trans_eq List.length_range, fun a =>
    (parity_eq_iff fun v hv => lt v (sub hv)).2 (by rw [same, ofBool_parity lt])⟩

/-- A clause is false where the negations of its equations are all true, and the equations that are true at a point form a
subspace. So a basis of the negations is enough. -/
theorem exists_few_equations {C : LinearClause ℕ} (lt : ∀ e ∈ C, ∀ v ∈ e.1, v < m) :
    ∃ C' : LinearClause ℕ, C' ⊆ C ∧ C'.length ≤ m + 1 ∧ ∀ a, C'.Holds a ↔ C.Holds a := by
  let row (e : LinearEquation ℕ) := (coefficients m e.1, F2.ofBool !e.2)
  obtain ⟨basis, isRow, spans, -⟩ := Submodule.exists_fun_fin_finrank_span_eq F2 (row '' {e | e ∈ C})
  choose kept inC isRow using isRow
  refine ⟨List.ofFn kept, List.forall_mem_ofFn_iff.2 inC, by simpa using (Submodule.span F2 (row '' {e | e ∈ C})).finrank_le,
    fun a => ?_⟩
  let falseAt := (Fintype.linearCombination F2 fun j : Fin m => F2.ofBool (a j)).graph
  have mem {e} (he : e ∈ C) : parity a e.1 = !e.2 ↔ row e ∈ falseAt := (parity_eq_iff (lt e he)).trans eq_comm
  rw [← not_iff_not, not_holds_iff, not_holds_iff, List.forall_mem_ofFn_iff]
  refine ⟨fun h e he => ?_, fun h i => h _ (inC i)⟩
  have le : Submodule.span F2 (Set.range basis) ≤ falseAt :=
    Submodule.span_le.2 (Set.range_subset_iff.2 fun i => isRow i ▸ (mem (inC i)).1 (h i))
  exact (mem he).2 (spans.ge.trans le (Submodule.subset_span ⟨e, he, rfl⟩))

/-- A clause in `m` variables can be written with `m + 1` equations of `m` terms each. -/
theorem exists_short_clause (C : LinearClause ℕ) (lt : ∀ v ∈ C.flatMap Prod.fst, v < m) : ∃ C' : LinearClause ℕ,
    C'.length ≤ m + 1 ∧ (∀ e ∈ C', e.1.length ≤ m) ∧ (C = [] → C' = []) ∧
      C'.flatMap Prod.fst ⊆ C.flatMap Prod.fst ∧ ∀ a, C'.Holds a ↔ C.Holds a := by
  rw [List.forall_mem_flatMap] at lt
  obtain ⟨C', sub, few, same⟩ := exists_few_equations lt
  choose! short subset length value using fun e (he : e ∈ C') => exists_short_form (lt e (sub he))
  refine ⟨C'.map fun e => (short e, e.2), by simpa using few, List.forall_mem_map.2 length,
    fun empty => by simpa [empty] using sub, fun v hv => ?_, fun a => Iff.trans ?_ (same a)⟩
  · rw [List.flatMap_map] at hv
    obtain ⟨e, he, hv⟩ := List.mem_flatMap.1 hv
    exact List.mem_flatMap.2 ⟨e, sub he, subset e he hv⟩
  · rw [← not_iff_not, not_holds_iff, not_holds_iff, List.forall_mem_map]
    exact forall₂_congr fun e he => by rw [value e he]

/-! ## Gaussian elimination -/

/-- The equations have a common solution. -/
def Solvable (E : List (LinearEquation ℕ)) : Prop := ∃ a, ∀ e ∈ E, parity a e.1 = e.2

theorem solvable_iff {E : List (LinearEquation ℕ)} (lt : ∀ e ∈ E, ∀ v ∈ e.1, v < m) :
    Solvable E ↔ ∃ y, (Matrix.of fun i => coefficients m (E.get i).1).mulVec y = fun i => F2.ofBool (E.get i).2 := by
  refine ⟨fun ⟨a, solves⟩ => ⟨_, funext fun i => (parity_eq_iff (lt _ (E.get_mem i))).1 (solves _ (E.get_mem i))⟩,
    fun ⟨y, solves⟩ => ⟨Function.extend Fin.val (F2.toBool ∘ y) default, List.forall_mem_iff_get.2 fun i => ?_⟩⟩
  simp only [parity_eq_iff (lt _ (E.get_mem i)), Fin.val_injective.extend_apply, Function.comp_apply, F2.ofBool_toBool]
  exact congrFun solves i

theorem polyDecidable_solvable : PolyDecidable {E | Solvable E} :=
  PDec.polyDecidable <| .congr (p := fun E : List (LinearEquation ℕ) => ∃ y,
      (Matrix.of fun i j => coefficients ((E.flatMap Prod.fst).sum + 1) (E.get i).1 j).mulVec y =
        fun i => F2.ofBool (E.get i).2) (by polytime) fun _ =>
    solvable_iff fun e he _ hv => Nat.lt_succ_of_le (List.le_sum_of_mem (List.mem_flatMap.2 ⟨e, he, hv⟩))

variable {α : Type} {e : α → Tree}

@[ptime] theorem pdec_solvable {E : α → List (LinearEquation ℕ)} (hE : PTime e E) : PDec e fun a => Solvable (E a) :=
  polyDecidable_solvable.call hE

@[ptime] theorem pdec_leads {C C' : α → LinearClause ℕ} {h : α → List ℕ} {b : α → Bool} (hC : PTime e C) (hh : PTime e h)
    (hb : PTime e b) (hC' : PTime e C') : PDec e fun a => Leads (C a) (h a) (b a) (C' a) :=
  .congr (p := fun a => ∀ q ∈ C' a, ¬Solvable (q :: (h a, b a) :: (C a).map fun q => (q.1, !q.2))) (by polytime) fun a => by
    simp only [Solvable, List.forall_mem_cons, List.forall_mem_map, ← not_holds_iff]
    exact ⟨fun leads q hq ⟨x, qx, hx, Cx⟩ => leads x Cx hx ⟨q, hq, qx⟩, fun no x Cx hx ⟨q, hq, qx⟩ => no q hq ⟨x, qx, hx, Cx⟩⟩

end ParityInterpolation
