import ConstantNoise.Definitions.Compression
import ConstantNoise.Background.Strings
import Shared.Complexity.Math.F2

/-! # Elimination in a band matrix

The rows are brought into echelon form in their order. When a row is treated, every stored row ends within its window.
So an equation always fits in 192 bits, and after 192 steps it has found a free column or become zero. -/

noncomputable section
namespace ConstantNoise.Band
open Complexity Finset Submodule

abbrev Column : Type := Fin (2 ^ 21)
/-- The coefficients of 192 consecutive unknowns, and the right-hand side. -/
abbrev Row : Type := Str 192 × F2
/-- A row with the column at which it begins. -/
abbrev Equation : Type := Column × Row

/-- All the coefficients, and the right-hand side. -/
def vector (c : ℕ) (row : Row) : Tape × F2 := (fun p => if c ≤ p then tape row.1 (p - c) else 0, row.2)

def Row.shift (row : Row) : Row := (fun j => tape row.1 (j + 1), row.2)

/-- Clear the first coefficient by the stored row and move on, unless no row is stored at this column. -/
def reduce (stored : Column → Row) (e : Equation) : Equation :=
  let row := e.2 + e.2.1 0 • stored e.1
  if row.1 0 = 1 then e else (e.1 + 1, row.shift)

/-- Treat one row. The flag stays 1 as long as all rows are independent. -/
def insert (state : (Column → Row) × F2) (e : Equation) : (Column → Row) × F2 :=
  let e := (reduce state.1)^[192] e
  (if e.2.1 0 = 1 then Function.update state.1 e.1 e.2 else state.1, state.2 * e.2.1 0)

theorem vector_add (c : ℕ) (row row' : Row) : vector c (row + row') = vector c row + vector c row' := by
  refine Prod.ext (funext fun p => ?_) rfl
  simp only [vector, tape_str, Prod.fst_add, Pi.add_apply]
  split_ifs <;> rfl

theorem vector_zero (c : ℕ) : vector c 0 = 0 := by simpa using vector_add c 0 0

theorem vector_self (c : ℕ) (row : Row) : (vector c row).1 c = row.1 0 := by simp [vector, tape_str]

theorem vector_below {c p : ℕ} (row : Row) (h : p < c) : (vector c row).1 p = 0 := ite_eq_right (by omega)

theorem vector_beyond {c p : ℕ} (row : Row) (h : c + 192 ≤ p) : (vector c row).1 p = 0 :=
  (ite_eq_left (by omega)).trans ((tape_str _ _).trans (dite_eq_right (by omega)))

theorem vector_shift (c : ℕ) {row : Row} (h : row.1 0 = 0) : vector (c + 1) row.shift = vector c row := by
  refine Prod.ext (funext fun p => ?_) rfl
  rcases lt_trichotomy p c with lt | rfl | gt
  · rw [vector_below _ lt, vector_below _ (by omega)]
  · rw [vector_self, vector_below _ (by omega), h]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt gt
    simp only [vector, Row.shift, tape_str, show c + j + 1 - (c + 1) = j by omega, show c + j + 1 - c = j + 1 by omega]
    split_ifs <;> first | rfl | omega

def spanOf (stored : Column → Row) : Submodule F2 (Tape × F2) := span F2 (Set.range fun c : Column => vector c (stored c))

/-- Each stored row begins with a 1 at its column. -/
def Echelon (stored : Column → Row) : Prop := ∀ c, (stored c).1 0 = 1 ∨ stored c = 0

variable {stored : Column → Row}

/-- A sum of stored rows has its first 1 where one of them begins. -/
theorem Echelon.lead (h : Echelon stored) {v} (mem : v ∈ spanOf stored) {p : Column} (one : v.1 p = 1)
    (zeros : ∀ c < p.val, v.1 c = 0) : (stored p).1 0 = 1 := by
  obtain ⟨a, sum⟩ := (mem_span_range_iff_exists_fun F2).1 mem
  have value (q : Column) (none : ∀ c < q, a c • vector c (stored c) = 0) : v.1 q = a q * (stored q).1 0 := by
    rw [← sum, Prod.fst_sum, Finset.sum_apply, Fintype.sum_eq_single q]
    · simp [vector_self]
    intro c ne
    rcases ne.lt_or_gt with lt | gt
    · rw [none c lt]; rfl
    · simp [vector_below _ gt]
  have none (c : Column) : c < p → a c • vector c (stored c) = 0 := by
    induction c using WellFoundedLT.induction with
    | _ c ih =>
      intro lt
      have zero := (value c fun c' lt' => ih c' lt' (lt'.trans lt)).symm.trans (zeros c lt)
      rcases h c with e | e
      · rw [e, mul_one] at zero; rw [zero, zero_smul]
      · rw [e, vector_zero, smul_zero]
  rw [value p none] at one
  exact (F2.eq_zero_or_one _).resolve_left fun e => by simp [e] at one

/-- After `j` steps an equation has changed by stored rows, and has either stopped at a free column or moved by `j`. -/
theorem reduce_iterate (stored : Column → Row) (e : Equation) {j : ℕ} (fits : e.1 + j < 2 ^ 21) :
    let e' := (reduce stored)^[j] e
    vector e'.1 e'.2 - vector e.1 e.2 ∈ spanOf stored ∧ (e'.2.1 0 = 1 ∧ (stored e'.1).1 0 = 0 ∨ e'.1.val = e.1 + j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨same, place⟩ := ih (by omega)
    rw [Function.iterate_succ_apply']
    generalize (reduce stored)^[j] e = e' at same place
    have stops : (e'.2 + e'.2.1 0 • stored e'.1).1 0 = 1 ↔ e'.2.1 0 = 1 ∧ (stored e'.1).1 0 = 0 :=
      (by decide : ∀ a b : F2, a + a * b = 1 ↔ a = 1 ∧ b = 0) _ _
    simp only [reduce]
    split_ifs with h
    · exact ⟨same, .inl (stops.1 h)⟩
    have column := place.resolve_left (mt stops.2 h)
    have next : (e'.1 + 1).val = e'.1 + 1 := Fin.val_add_one_of_lt' (by omega)
    refine ⟨?_, .inr (by dsimp only; omega)⟩
    dsimp only
    rw [next, vector_shift _ ((F2.eq_zero_or_one _).resolve_right h), vector_add, add_sub_right_comm]
    refine add_mem same ?_
    rcases F2.eq_zero_or_one (e'.2.1 0) with b | b <;> rw [b]
    · rw [zero_smul, vector_zero]; exact zero_mem _
    · rw [one_smul]; exact subset_span ⟨_, rfl⟩

/-- A row is either found to depend on the stored ones, or it is independent of them and joins them. -/
theorem Echelon.insert (h : Echelon stored) (flag : F2) {e : Equation} (fits : e.1.val + 192 < 2 ^ 21)
    (ends : ∀ v ∈ spanOf stored, ∀ p, e.1.val + 192 ≤ p → v.1 p = 0) :
    (insert (stored, flag) e).2 = 0 ∧ (∃ v ∈ spanOf stored, v.1 = (vector e.1 e.2).1) ∨
      (insert (stored, flag) e).2 = flag ∧ (∀ v ∈ spanOf stored, v.1 ≠ (vector e.1 e.2).1) ∧
        Echelon (insert (stored, flag) e).1 ∧ spanOf (insert (stored, flag) e).1 = span F2 {vector e.1 e.2} ⊔ spanOf stored := by
  obtain ⟨same, place⟩ := reduce_iterate stored e fits
  simp only [Band.insert]
  generalize (reduce stored)^[192] e = e' at same place
  rcases place with ⟨one, free⟩ | moved
  · have empty : stored e'.1 = 0 := (h _).resolve_left (by simp [free])
    rw [ite_eq_left one, one, mul_one]
    refine .inr ⟨rfl, fun v mem eq => ?_, fun c => ?_, ?_⟩
    · have first : (vector e'.1 e'.2 - vector e.1 e.2 + v).1 = (vector e'.1 e'.2).1 := by simp [eq]
      simpa [free] using h.lead (add_mem same mem) (p := e'.1) (by rw [first, vector_self, one])
        fun c lt => by rw [first, vector_below _ lt]
    · rcases eq_or_ne c e'.1 with rfl | ne
      · exact .inl (by rwa [Function.update_self])
      · rw [Function.update_of_ne ne]; exact h c
    have old : spanOf stored ≤ spanOf (Function.update stored e'.1 e'.2) := span_le.2 <| Set.range_subset_iff.2 fun c => by
      rcases eq_or_ne c e'.1 with rfl | ne
      · rw [empty, vector_zero]; exact zero_mem _
      · exact subset_span ⟨c, by simp only [Function.update_of_ne ne]⟩
    have new : vector e'.1 e'.2 ∈ spanOf (Function.update stored e'.1 e'.2) := subset_span ⟨e'.1, by simp⟩
    refine le_antisymm (span_le.2 <| Set.range_subset_iff.2 fun c => ?_)
      (sup_le (span_le.2 (Set.singleton_subset_iff.2 (by simpa using sub_mem new (old same)))) old)
    rcases eq_or_ne c e'.1 with rfl | ne
    · simpa using add_mem_sup (mem_span_singleton_self (vector e.1 e.2)) same
    · rw [Function.update_of_ne ne]; exact mem_sup_right (subset_span ⟨c, rfl⟩)
  · have zero : (vector e'.1 e'.2).1 = 0 := funext fun p => by
      rcases lt_or_ge p e'.1 with lt | ge
      · exact vector_below _ lt
      · simpa [vector_beyond e.2 (moved ▸ ge)] using ends _ same p (moved ▸ ge)
    exact .inl ⟨by rw [← vector_self e'.1, zero]; simp, _, neg_mem same, by simp [zero]⟩

/-! ## A whole system -/

variable {l g : ℕ} {G : Fin l → Str g} {side : Str l} {equation : Fin l → Equation} {forced : Finset (Fin l)}

/-- The equations describe the system G z = side, and their windows move from left to right. -/
structure Describes (equation : Fin l → Equation) (G : Fin l → Str g) (side : Str l) : Prop where
  vector : ∀ i, vector (equation i).1 (equation i).2 = (tape (G i), side i)
  monotone : Monotone fun i => (equation i).1.val
  fits : ∀ i, (equation i).1.val + 192 < 2 ^ 21

/-- The stored rows span the same space as the forced equations. -/
def Spans (stored : Column → Row) (G : Fin l → Str g) (side : Str l) (forced : Finset (Fin l)) : Prop :=
  spanOf stored = span F2 ((fun i => (tape (G i), side i)) '' forced)

/-- The same then holds without the right-hand sides. -/
theorem Spans.coefficients (spans : Spans stored G side forced) (s : Tape) :
    (∃ v ∈ spanOf stored, v.1 = s) ↔ ∃ row ∈ span F2 (G '' forced), tape row = s := by
  let pad : Str g →ₗ[F2] Tape := F2.linearMap <| .mk' tape fun x y => funext fun p => by
    simp only [Pi.add_apply, tape_str]
    split <;> rfl
  have same : (spanOf stored).map (LinearMap.fst F2 Tape F2) = (span F2 (G '' forced)).map pad := by
    rw [spans, map_span, map_span, Set.image_image, Set.image_image]
    rfl
  exact SetLike.ext_iff.1 same s

/-- A further row makes the rows dependent exactly if its coefficients are those of a sum of stored rows. -/
theorem Spans.dependent_insert_iff {i : Fin l} (spans : Spans stored G side forced) (new : i ∉ forced)
    (independent : ¬ Dependent G forced) : Dependent G (Insert.insert i forced) ↔ ∃ v ∈ spanOf stored, v.1 = tape (G i) := by
  rw [Dependent, coe_insert, linearIndepOn_insert new, and_iff_right (not_not.1 independent), spans.coefficients]
  simp [tape_injective.eq_iff]

/-- Sums of earlier rows end within the window of row `i`. -/
theorem Describes.ends_within {i : Fin l} (h : Describes equation G side) (spans : Spans stored G side forced)
    (before : ∀ j ∈ forced, j < i) : ∀ v ∈ spanOf stored, ∀ p, (equation i).1.val + 192 ≤ p → v.1 p = 0 := fun v mem p le => by
  rw [spans] at mem
  induction mem using span_induction with
  | mem _ mem =>
    obtain ⟨j, hj, rfl⟩ := mem
    simpa only [h.vector] using
      vector_beyond (equation j).2 ((Nat.add_le_add_right (h.monotone (before j hj).le) _).trans le)
  | _ => simp [*]

/-- **The elimination** either finds that the rows are dependent, or ends with an echelon form of them. -/
theorem Describes.eliminate (h : Describes equation G side) {list : List (Fin l)} (sorted : list.Pairwise (· < ·)) :
    let state := (list.map equation).foldl insert (0, 1)
    state.2 = 0 ∧ Dependent G list.toFinset ∨
      state.2 = 1 ∧ ¬ Dependent G list.toFinset ∧ Echelon state.1 ∧ Spans state.1 G side list.toFinset := by
  induction list using List.reverseRecOn with
  | nil =>
    have nothing : spanOf 0 = ⊥ := span_eq_bot.2 fun _ ⟨c, e⟩ => e ▸ vector_zero c
    exact .inr ⟨rfl, by simp [Dependent], fun _ => .inr rfl, nothing.trans (by simp)⟩
  | append_singleton list i ih =>
    obtain ⟨sorted, -, last⟩ := List.pairwise_append.1 sorted
    have before (j) (hj : j ∈ list.toFinset) : j < i := last j (List.mem_toFinset.1 hj) i (.head _)
    replace ih := ih sorted
    rw [List.map_append, List.foldl_append, show (list ++ [i]).toFinset = Insert.insert i list.toFinset by ext; simp]
    generalize (list.map equation).foldl insert (0, 1) = state at ih
    generalize list.toFinset = forced at ih before
    obtain ⟨stored, flag⟩ := state
    have new : i ∉ forced := fun mem => (before i mem).false
    simp only [List.map, List.foldl]
    rcases ih with ⟨rfl : flag = 0, dependent⟩ | ⟨rfl : flag = 1, independent, echelon, spans⟩
    · exact .inl ⟨zero_mul _, fun independent => dependent (independent.mono (by simp))⟩
    have outcome := echelon.insert 1 (h.fits i) (h.ends_within spans before)
    rw [h.vector] at outcome
    rw [spans.dependent_insert_iff new independent]
    refine outcome.imp_right fun ⟨flag, fresh, echelon', larger⟩ => ⟨flag, fun ⟨v, mem, same⟩ => fresh v mem same, echelon', ?_⟩
    rw [Spans, larger, spans, coe_insert, Set.image_insert_eq, span_insert]

/-! ## Back substitution -/

/-- The unknown at a column, given the later ones. -/
def substitute (row : Row) (free : F2) (later : Str 191) : F2 := if row.1 0 = 1 then row.2 + Fin.tail row.1 ⬝ᵥ later else free

/-- How far `z` is from satisfying an equation. -/
def defect (z : Str g) : (Tape × F2) →ₗ[F2] F2 where
  toFun v := v.2 + v.1.take g ⬝ᵥ z
  map_add' u v := by
    simp only [dotProduct, Tape.take_apply, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, sum_add_distrib]
    ring
  map_smul' a v := by simp [dotProduct, mul_add, mul_sum, mul_assoc]

/-- An equation involves only the unknowns in its window. -/
theorem vector_dot (z : Str g) (c : ℕ) (row : Row) : (vector c row).1.take g ⬝ᵥ z = row.1 ⬝ᵥ ((tape z).drop c).take 192 := by
  let term (p : ℕ) := (vector c row).1 p * tape z p
  calc _ = ∑ p ∈ range g, term p := by simp [← Fin.sum_univ_eq_sum_range, dotProduct, term]
    _ = ∑ p ∈ range (g + (c + 192)), term p := sum_subset (range_subset_range.2 (by omega)) fun p _ h => by
      simp only [term, tape_str z, dite_eq_right (mt mem_range.2 h), mul_zero]
    _ = ∑ p ∈ range (c + 192), term p := (sum_subset (range_subset_range.2 (by omega)) fun p _ h => by
      simp only [term, vector_beyond row (Nat.not_lt.1 (mt mem_range.2 h)), zero_mul]).symm
    _ = _ := by
      rw [sum_range_add, sum_eq_zero fun p h => by simp only [term, vector_below row (mem_range.1 h), zero_mul], zero_add,
        ← Fin.sum_univ_eq_sum_range]
      simp [term, vector, dotProduct]

theorem defect_vector (z : Str g) (c : ℕ) (row : Row) :
    defect z (vector c row) = row.1 0 * tape z c + (row.2 + Fin.tail row.1 ⬝ᵥ ((tape z).drop (c + 1)).take 191) := by
  show row.2 + (vector c row).1.take g ⬝ᵥ z = _
  rw [vector_dot, dotProduct, Fin.sum_univ_succ, add_left_comm]
  simp only [dotProduct, Fin.tail, Tape.take_apply, Tape.drop_apply, Fin.val_succ, Fin.val_zero, Nat.add_zero,
    Nat.add_assoc, Nat.add_comm 1]

/-- Over F₂ the span of some rows consists of their sums. -/
theorem mem_span_iff_sum {row : Str g} : row ∈ span F2 (G '' forced) ↔ ∃ rows ⊆ forced, syndrome rows G = row := by
  refine ⟨fun mem => ?_, fun ⟨rows, sub, e⟩ => e ▸ sum_mem fun i hi => subset_span ⟨i, sub hi, rfl⟩⟩
  obtain ⟨a, rfl⟩ := (mem_span_image_finset_iff_exists_fun' F2).1 mem
  refine ⟨_, filter_subset (a · = 1) _, (sum_filter _ _).trans (sum_congr rfl fun i _ => ?_)⟩
  rcases F2.eq_zero_or_one (a i) with e | e <;> simp [e]

theorem Spans.isPivot_iff (spans : Spans stored G side forced) (echelon : Echelon stored)
    (small : g ≤ 2 ^ 21) (p : Fin g) : IsPivot G forced p ↔ (stored (p.castLE small)).1 0 = 1 := by
  refine ⟨fun ⟨rows, sub, one, zeros⟩ => ?_, fun one => ?_⟩
  · obtain ⟨v, mem, e⟩ := (spans.coefficients _).2 ⟨_, mem_span_iff_sum.2 ⟨rows, sub, rfl⟩, rfl⟩
    exact echelon.lead mem (by rw [e]; exact (tape_str_val _ p).trans one)
      fun c lt => by rw [e]; exact (tape_str_val _ ⟨c, lt.trans p.2⟩).trans (zeros _ lt)
  obtain ⟨_, mem, e⟩ := (spans.coefficients _).1 ⟨_, subset_span ⟨p.castLE small, rfl⟩, rfl⟩
  obtain ⟨rows, sub, rfl⟩ := mem_span_iff_sum.1 mem
  exact ⟨rows, sub, by rw [← tape_str_val (syndrome rows G), e]; exact (vector_self _ _).trans one,
    fun c lt => by rw [← tape_str_val (syndrome rows G), e]; exact vector_below _ lt⟩

/-- The conditions on the solution are the equations of back substitution. -/
theorem Spans.solves_iff (spans : Spans stored G side forced) (echelon : Echelon stored)
    (small : g ≤ 2 ^ 21) (free z : Str g) :
    ((∀ i ∈ forced, G i ⬝ᵥ z = side i) ∧ ∀ c, ¬ IsPivot G forced c → z c = free c) ↔
      ∀ c, z c = substitute (stored (c.castLE small)) (free c) (((tape z).drop (c + 1)).take 191) := by
  have cancel : ∀ a b : F2, a + b = 0 ↔ a = b := by decide
  have row (i) : defect z (tape (G i), side i) = 0 ↔ G i ⬝ᵥ z = side i := by simp [defect, cancel, eq_comm]
  have equations : (∀ i ∈ forced, G i ⬝ᵥ z = side i) ↔ ∀ c : Column, defect z (vector c (stored c)) = 0 := by
    have same := congrArg (· ≤ LinearMap.ker (defect z)) spans.symm
    simp only [spanOf, span_le, Set.image_subset_iff, Set.range_subset_iff] at same
    exact (forall₂_congr fun i _ => (row i).symm).trans same.to_iff
  simp only [equations, spans.isPivot_iff echelon small, substitute]
  refine ⟨fun h c => ?_, fun h => ⟨fun c => ?_, fun c no => (h c).trans (ite_eq_right no)⟩⟩
  · split_ifs with one
    · simpa [defect_vector, one, cancel] using h.1 (c.castLE small)
    · exact h.2 c one
  rcases echelon c with one | zero
  · obtain ⟨_, -, e⟩ := (spans.coefficients _).1 ⟨_, subset_span ⟨c, rfl⟩, rfl⟩
    have lt : c.val < g := by
      by_contra no
      simpa [vector_self, one, tape_str, no] using congrFun e c
    rw [defect_vector, one, one_mul, cancel]
    exact (tape_str_val z ⟨c, lt⟩).trans ((h _).trans (ite_eq_left one))
  · rw [zero, vector_zero, map_zero]

/-- More rows than columns are dependent. -/
theorem dependent_of_lt (many : g < forced.card) : Dependent G forced := fun independent =>
  many.not_ge (by simpa using independent.fintype_card_le_finrank)

end ConstantNoise.Band
