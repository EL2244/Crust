import ConstantNoise.RunCost.BandElimination
import ConstantNoise.RunCost.Programs

/-! # The elimination as a routine

A band system is solved in three steps: collect the forced equations, bring them into echelon form, and substitute back.
Only the first g equations are treated, where g is the number of columns, since more would be dependent. So the
expensive step is paid for each column, and not for each position. -/

noncomputable section
namespace ConstantNoise.Band
open Complexity
variable {l g : ℕ}

theorem len_column : len Column = 21 := Cryptography.len_fin.trans (Nat.clog_pow 2 21 one_lt_two)

/-- Count the bits of columns, rows and equations, and compare the costs. -/
local macro "add_costs" : tactic => `(tactic| simp only [len_prod, len_str, len_F2, len_unit, len_column,
  Cryptography.len_option, Fintype.card_fin, List.length_finRange, count_table] <;> omega)

/-! ## Collecting the equations -/

/-- The bit that says whether there is an equation. -/
def present (e : Option Equation) : F2 := bit (α := Option Equation) (Sum.inl ()) e

@[fun_prop] theorem isProj_present {α : Type} [Bits α] {f : α → Option Equation} (h : IsProj f) :
    IsProj fun a => present (f a) := h.bit _

/-- The first `count` of the equations that are present. -/
def collect (count : ℕ) (x : Fin l → Option Equation) : Fin count → Option Equation := fun j =>
  ((List.finRange l).filterMap x)[j.val]?

/-- Write an entry at the place `next` of the table. If there was no equation, the same place is used again. -/
def push (table : Table Column (Option Equation)) (next : Column) (e : Option Equation) :
    Table Column (Option Equation) × Column := (Function.update table next e, if present e = 1 then next + 1 else next)

theorem foldl_push (x : Fin l → Option Equation) (list : List (Fin l)) (short : list.length < 2 ^ 21) :
    ∃ next : Column, next.val = (list.filterMap x).length ∧
      list.foldl (fun y i => push y.1 y.2 (x i)) (blank, 0) = (fun j : Column => (list.filterMap x)[j.val]?, next) := by
  induction list using List.reverseRecOn with
  | nil => exact ⟨0, rfl, rfl⟩
  | append_singleton list i ih =>
    rw [List.length_append, List.length_singleton] at short
    obtain ⟨next, length, before⟩ := ih (by omega)
    have := List.length_filterMap_le x list
    rw [List.foldl_append, before]
    simp only [push, List.foldl, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
    refine ⟨_, ?_, Prod.ext (funext fun j => ?_) rfl⟩
    · rw [List.length_append, ← length]
      cases x i
      · rfl
      · exact Fin.val_add_one_of_lt' (by omega)
    · simp only [Function.update_apply, Fin.ext_iff, length]
      cases x i <;> grind

theorem computes_collect (count : ℕ) (hl : l < 2 ^ 21) (hcount : count ≤ 2 ^ 21) :
    Computes (collect (l := l) count) (l * 520 + count * 258 + 1) := by
  have advance := Computes.table (fun q : Column × F2 => if q.2 = 1 then q.1 + 1 else q.1) 22 21 (by add_costs)
  have pushes (i : Fin l) : Updates (fun table (p : (Fin l → Option Equation) × Column) => push table p.2 (p.1 i)) 520 :=
    .of_program (program% (x, next) =>
      let _ ← Updates.store at (next, x i)
      let next' ← advance.updates at (next, present (x i))
      return next') (by add_costs)
  have read : Updates (fun (table : Table Column (Option Equation)) (_ : Unit) =>
      (table, fun j : Fin count => table (j.castLE hcount))) _ :=
    Updates.reads fun j => Updates.lookup.comp_proj (.const (j.castLE hcount))
  refine .of_program (Updates.fromBlank (τ := Table Column (Option Equation)) (program% x =>
    let _ ← Updates.foldlWith (List.finRange l) fun i _ => pushes i at (x, 0)
    let first ← read at ()
    return first)) (by add_costs) fun x => ?_
  obtain ⟨_, -, pushed⟩ := foldl_push x (List.finRange l) (by simpa using hl)
  simp only [pushed, Fin.val_castLE]
  rfl

/-! ## Echelon form -/

/-- The table holds each stored row times 0 and times 1, so that one look-up gives what has to be added. -/
abbrev Multiples : Type := Table (Column × F2) Row

def multiples (stored : Column → Row) : Multiples := fun key => key.2 • stored key.1

def Multiples.reduce (table : Multiples) (e : Equation) : Equation :=
  let row := e.2 + table (e.1, e.2.1 0)
  if row.1 0 = 1 then e else (e.1 + 1, row.shift)

def Multiples.keep (table : Multiples) (e : Equation) : Multiples :=
  if e.2.1 0 = 1 then Function.update table (e.1, 1) e.2 else table

def Multiples.insert (steps : ℕ) (table : Multiples) (flag : F2) (e : Equation) : Multiples × F2 :=
  let e := table.reduce^[steps] e
  (table.keep e, flag * e.2.1 0)

/-- On such a table these operations do what `Band.insert` does. -/
theorem insert_multiples (state : (Column → Row) × F2) (e : Equation) :
    (multiples state.1).insert 192 state.2 e = (multiples (insert state e).1, (insert state e).2) := by
  simp only [insert, Multiples.insert, Multiples.keep, show (multiples state.1).reduce = reduce state.1 from rfl]
  generalize (reduce state.1)^[192] e = e'
  refine congrArg (·, _) ?_
  split
  · funext ⟨c, b⟩
    rcases F2.eq_zero_or_one b with rfl | rfl <;> simp [multiples, Function.update_apply]
  · rfl

theorem updates_reduce : Updates (fun (table : Multiples) e => (table, table.reduce e)) 692 := by
  have moveOn : Computes (fun p : Equation × Row => ((p.1.1 + 1, p.2.shift) : Equation)) 45 :=
    .of_program (program% (e, row) =>
      let column ← Computes.table (fun c : Column => c + 1) 21 21 (by add_costs) at e.1
      return (column, fun j => tape row.1 (j + 1), row.2)) le_rfl
  have stopOrMove := Computes.ite IsProj.id.fst.computes moveOn (IsProj.id.snd.fst.at 0) fun _ => Iff.rfl
  exact .of_program (program% e =>
    let multiple ← Updates.lookup at (e.1, e.2.1 0)
    let row ← (computes_plus (β := Row)).updates at (e.2, multiple)
    let e' ← stopOrMove.updates at (e, row)
    return e') (by add_costs)

theorem updates_keep : Updates (fun (table : Multiples) e => (table.keep e, ())) 434 := by
  have store : Updates (fun (table : Multiples) (e : Equation) => (Function.update table (e.1, 1) e.2, ())) _ :=
    Updates.store.comp_proj (.of fun e : Equation => ((e.1, (1 : F2)), e.2))
  exact .of_program (Updates.ite store (.result (.const ())) (IsProj.id.snd.fst.at 0) fun _ => Iff.rfl) (by add_costs)
    fun _ _ => apply_ite (·, ()) _ _ _

theorem updates_insert (steps : ℕ) :
    Updates (fun (table : Multiples) (p : F2 × Equation) => table.insert steps p.1 p.2) (steps * 692 + 435) := by
  have reduces : Updates (fun (table : Multiples) e => (table, table.reduce^[steps] e)) (0 + steps * 692) :=
    Updates.unrolled (state := fun i (table : Multiples) e => (table, table.reduce^[i] e)) (.result .id)
      (fun _ _ => updates_reduce.comp_proj IsProj.id.snd) fun i _ _ _ => congrArg _ (Function.iterate_succ_apply' _ i _)
  exact .of_program (program% (flag, e) =>
    let reduced ← reduces at e
    let _ ← updates_keep at reduced
    let flag' ← (computes_gate (· * ·)).updates at (flag, reduced.2.1 0)
    return flag') (by omega)

/-- The stored rows after all the equations that are present, and the bit that says whether they were independent. -/
def eliminate (hg : g ≤ 2 ^ 21) (x : Fin g → Option Equation) : (Fin g → Row) × F2 :=
  let state := ((List.finRange g).filterMap x).foldl insert (0, 1)
  (fun c => state.1 (c.castLE hg), state.2)

theorem computes_eliminate (hg : g ≤ 2 ^ 21) : Computes (eliminate hg) (g * 133550 + 1) := by
  obtain ⟨step, inserts, spec⟩ : ∃ step : Multiples → F2 × Equation → Multiples × F2, Updates step (192 * 692 + 435) ∧
      ∀ state e, step (multiples state.1) (state.2, e) = (multiples (insert state e).1, (insert state e).2) :=
    ⟨_, updates_insert 192, insert_multiples⟩
  have treat (j : Fin g) : Updates (fun table (p : (Fin g → Option Equation) × F2) =>
      if (p.1 j).isSome then step table (p.2, (p.1 j).getD zeroBits) else (table, p.2)) _ :=
    Updates.ite (inserts.comp_proj (IsProj.id.snd.prodMk (isProj_getD (IsProj.id.fst.at j)))) (.result IsProj.id.snd)
      (isProj_present (IsProj.id.fst.at j)) fun p => isSome_iff_bit (p.1 j)
  have read : Updates (fun (table : Multiples) (_ : Unit) => (table, fun c : Fin g => table (c.castLE hg, 1))) _ :=
    Updates.reads fun c => Updates.lookup.comp_proj (.const (c.castLE hg, (1 : F2)))
  refine .of_program (Updates.fromBlank (τ := Multiples) (program% x =>
    let flag ← Updates.foldlWith (List.finRange g) fun j _ => treat j at (x, 1)
    let rows ← read at ()
    return (rows, flag))) (by add_costs) fun x => ?_
  have fold (list : List (Fin g)) : ∀ state : (Column → Row) × F2,
      list.foldl (fun y j => if (x j).isSome then step y.1 (y.2, (x j).getD zeroBits) else (y.1, y.2))
          (multiples state.1, state.2) =
        (multiples ((list.filterMap x).foldl insert state).1, ((list.filterMap x).foldl insert state).2) := by
    induction list with
    | nil => exact fun _ => rfl
    | cons j list ih => cases h : x j <;> simp only [List.foldl, List.filterMap_cons, h, spec] <;> exact fun _ => ih _
  have start : (blank : Multiples) = multiples 0 := funext fun key => (smul_zero key.2).symm
  simp only [start, fold _ (0, 1)]
  simp only [eliminate, multiples, one_smul]

/-! ## Back substitution -/

def backSubstitute (rows : Fin g → Row) (free : Str g) (c : ℕ) : F2 :=
  if h : c < g then substitute (rows ⟨c, h⟩) (free ⟨c, h⟩) fun j => backSubstitute rows free (c + 1 + j) else 0
termination_by g - c

/-- The equations of back substitution have exactly one solution. -/
theorem backSubstitute_iff (rows : Fin g → Row) (free z : Str g) :
    (∀ c, z c = substitute (rows c) (free c) (((tape z).drop (c + 1)).take 191)) ↔
      z = Tape.take (backSubstitute rows free) g := by
  constructor
  · intro h
    have same (c : ℕ) : tape z c = backSubstitute rows free c := by
      induction c using backSubstitute.induct (g := g) with
      | case1 c lt ih => rw [tape_str, backSubstitute, dite_eq_left lt, dite_eq_left lt, h]; exact congrArg _ (funext ih)
      | case2 c ge => rw [tape_str, backSubstitute, dite_eq_right ge, dite_eq_right ge]
    rw [← funext same, take_tape]
  · rintro rfl c
    have same : tape (Tape.take (backSubstitute rows free) g) = backSubstitute rows free := funext fun c => by
      rw [tape_take, ite_eq_left_iff]
      exact fun ge => by rw [backSubstitute, dite_eq_right ge]
    rw [same, Tape.take_apply, backSubstitute, dite_eq_left c.2]; rfl

theorem hasCirc_substitute {α : Type} [Bits α] {row : α → Row} {free : α → F2} {later : α → Str 191} (hrow : IsProj row)
    (hfree : IsProj free) (hlater : IsProj later) : HasCirc (fun a => substitute (row a) (free a) (later a)) 390 := by
  have value := (hrow.snd.hasCirc (s := 0)).add (Binary.hasCirc_dot hrow.fst.tail hlater)
  exact (HasCirc.ite ((hrow.fst.at 0).hasCirc (s := 0)) value (hfree.hasCirc (s := 0))).mono (by add_costs)

/-- The unknowns are computed from the last to the first. -/
theorem computes_backSubstitute :
    Computes (fun p : (Fin g → Row) × Str g => Tape.take (backSubstitute p.1 p.2) g) (g * 390) := by
  refine (HasCirc.rank (fun c : Fin g => g - c)
    (step := fun c (q : ((Fin g → Row) × Str g) × Str g) => substitute (q.1.1 c) (q.1.2 c) (((tape q.2).drop (c + 1)).take 191))
    (fun c => hasCirc_substitute (by fun_prop) (by fun_prop) ((IsProj.id.snd.wiredTape.drop (c + 1)).take 191))
    (fun c _ z z' same => congrArg _ (funext fun j => ?_)) fun p => (backSubstitute_iff p.1 p.2 _).2 rfl).computes.mono (by simp)
  simp only [Tape.take_apply, Tape.drop_apply, tape_str]
  exact dite_congr rfl (fun _ => same _ (by dsimp only; omega)) fun _ => rfl

/-! ## The whole solver -/

/-- A bit that says whether the equations are independent, and their solution. -/
def solve (hg : g ≤ 2 ^ 21) (x : Fin l → Option Equation) (free : Str g) : F2 × Str g :=
  let equations := collect (g + 1) x
  let echelon := eliminate hg fun j => equations j.castSucc
  (echelon.2 * (1 + present (equations (Fin.last g))), Tape.take (backSubstitute echelon.1 free) g)

/-- A band system is solved at about 134,000 operations for each column. -/
theorem computes_solve (hl : l < 2 ^ 21) (hg : g < 2 ^ 21) :
    Computes (fun p : (Fin l → Option Equation) × Str g => solve hg.le p.1 p.2) (l * 520 + g * 134200 + 300) :=
  .of_program (program% (x, free) =>
    let equations ← computes_collect (g + 1) hl hg at x
    let (rows, independent) ← computes_eliminate hg.le at fun j => equations j.castSucc
    let ok ← computes_gate fun flag more => flag * (1 + more) at (independent, present (equations (Fin.last g)))
    let z ← computes_backSubstitute (g := g) at (rows, free)
    return (ok, z)) (by omega)

theorem filterMap_getElem? (es : List Equation) (count : ℕ) :
    ((List.finRange count).filterMap fun j => es[j.val]?) = es.take count := by
  induction count with
  | zero => rfl
  | succ count ih =>
    rw [List.finRange_succ_last, List.filterMap_append, List.filterMap_map, List.take_add_one, ← ih]
    cases h : es[count]? <;> simp [h, Function.comp_def]

/-- The solver finds out whether the forced rows are dependent, and otherwise gives the vector of the specification. -/
theorem Describes.solve {equation : Fin l → Equation} {G : Fin l → Str g} {side : Str l} (h : Describes equation G side)
    (hg : g ≤ 2 ^ 21) (forced : Finset (Fin l)) (free : Str g) :
    let result := solve hg (fun i => if i ∈ forced then some (equation i) else none) free
    result.1 = 0 ∧ Dependent G forced ∨ result = (1, solveForced G forced side free) ∧ ¬ Dependent G forced := by
  obtain ⟨list, sorted, rfl, collected⟩ : ∃ list : List (Fin l), list.Pairwise (· < ·) ∧ list.toFinset = forced ∧
      ((List.finRange l).filterMap fun i => if i ∈ forced then some (equation i) else none) = list.map equation :=
    ⟨(List.finRange l).filter (· ∈ forced), (List.pairwise_lt_finRange l).filter _, by ext; simp, by
      rw [← List.filterMap_eq_map, List.filterMap_filter]; simp⟩
  simp only [Band.solve, Band.eliminate, collect, collected, Fin.val_castSucc, Fin.val_last]
  rcases lt_or_ge g list.length with many | few
  · refine .inl ⟨?_, dependent_of_lt (by rwa [List.toFinset_card_of_nodup (sorted.imp ne_of_lt)])⟩
    rw [List.getElem?_eq_getElem (by simpa using many)]
    exact mul_zero _
  rw [filterMap_getElem?, List.take_of_length_le (by simpa using few), List.getElem?_eq_none (by simpa using few)]
  rcases h.eliminate sorted with ⟨flag, dependent⟩ | ⟨flag, independent, echelon, spans⟩
  · exact .inl ⟨by rw [flag, zero_mul], dependent⟩
  refine .inr ⟨Prod.ext (by rw [flag]; rfl) ?_, independent⟩
  simp only [solveForced, spans.solves_iff echelon hg, backSubstitute_iff, Classical.epsilon_singleton]

end ConstantNoise.Band
