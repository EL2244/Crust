import Mathlib
import Shared.Complexity.Computability.Search

/-!
# Systems of linear inequalities, and the elimination of a variable

A formula is a disjunction of systems of linear inequalities with integer coefficients. Formulas are closed under
conjunction, negation and, by the method of Fourier and Motzkin, existential quantification over the real numbers. All
three operations are computable.
-/
noncomputable section

namespace FourSphere

open Complexity

/-- A linear inequality: a list of variables with their coefficients, a constant term, and whether it is strict. -/
abbrev Inequality : Type := List (ℕ × ℤ) × ℤ × Bool

/-- A disjunction of conjunctions of inequalities. -/
abbrev Formula : Type := List (List Inequality)

variable {x : ℕ → ℝ}

namespace Inequality

/-- The value of the affine function that the inequality compares with zero. -/
def value (a : Inequality) (x : ℕ → ℝ) : ℝ := (a.1.map fun t => t.2 * x t.1).sum + a.2.1

def Holds (a : Inequality) (x : ℕ → ℝ) : Prop := if a.2.2 then 0 < value a x else 0 ≤ value a x

/-- The sum of `m` times `a` and `n` times `b`. -/
def combine (m : ℤ) (a : Inequality) (n : ℤ) (b : Inequality) (strict : Bool) : Inequality :=
  (a.1.map (fun t => (t.1, m * t.2)) ++ b.1.map fun t => (t.1, n * t.2), m * a.2.1 + n * b.2.1, strict)

theorem value_combine (m n : ℤ) (a b : Inequality) (s : Bool) :
    value (combine m a n b s) x = m * value a x + n * value b x := by
  have scale (m : ℤ) (l : List (ℕ × ℤ)) :
      ((l.map fun t => (t.1, m * t.2)).map fun t => t.2 * x t.1).sum = m * (l.map fun t => t.2 * x t.1).sum := by
    induction l with
    | nil => simp
    | cons t l ih => simp only [List.map_cons, List.sum_cons, ih]; push_cast; ring
  simp only [value, combine, List.map_append, List.sum_append, scale]
  push_cast; ring

def neg (a : Inequality) : Inequality := combine (-1) a 0 a (!a.2.2)

theorem holds_neg (a : Inequality) : Holds (neg a) x ↔ ¬Holds a x := by
  rw [Holds, Holds, neg, value_combine]
  cases a.2.2 <;> simp [combine]

def coefficient (a : Inequality) (v : ℕ) : ℤ := (a.1.map fun t => if t.1 = v then t.2 else 0).sum

theorem value_add_single (a : Inequality) (v : ℕ) (y : ℝ) :
    value a (x + Pi.single v y) = value a x + coefficient a v * y := by
  simp only [value, coefficient]
  induction a.1 with
  | nil => simp
  | cons t l ih =>
    simp only [List.map_cons, List.sum_cons, Int.cast_add]
    rw [add_assoc, ih, Pi.add_apply, Pi.single_apply]
    split_ifs
    · ring
    · rw [Int.cast_zero]; ring

/-- A lower bound `a` and an upper bound `b` on a variable can be met together if and only if they are in order. -/
theorem holds_combine {a b : Inequality} {v : ℕ} (ha : 0 < coefficient a v) (hb : coefficient b v < 0) :
    Holds (combine (-coefficient b v) a (coefficient a v) b (a.2.2 || b.2.2)) x ↔
      ∃ y, Holds a (x + Pi.single v y) ∧ Holds b (x + Pi.single v y) := by
  have hm : (0 : ℝ) < coefficient a v := by exact_mod_cast ha
  have hn : (coefficient b v : ℝ) < 0 := by exact_mod_cast hb
  simp only [Holds, value_combine, value_add_single, Int.cast_neg]
  simp only [combine]
  generalize (coefficient a v : ℝ) = m, (coefficient b v : ℝ) = n at hm hn
  obtain ⟨l, hl⟩ : ∃ l, value a x = -(m * l) := ⟨-value a x / m, by field_simp⟩
  obtain ⟨u, hu⟩ : ∃ u, value b x = -(n * u) := ⟨-value b x / n, by have := hn.ne; field_simp⟩
  have hn' := neg_pos.2 hn
  have hmn := mul_pos hm hn'
  simp only [hl, hu, show -n * -(m * l) + m * -(n * u) = m * -n * (u - l) by ring,
    show ∀ y, -(m * l) + m * y = m * (y - l) from fun _ => by ring,
    show ∀ y, -(n * u) + n * y = -n * (u - y) from fun _ => by ring,
    mul_pos_iff_of_pos_left hm, mul_pos_iff_of_pos_left hn', mul_pos_iff_of_pos_left hmn,
    mul_nonneg_iff_of_pos_left hm, mul_nonneg_iff_of_pos_left hn', mul_nonneg_iff_of_pos_left hmn]
  clear * -
  exact ⟨fun h => ⟨(l + u) / 2, by grind⟩, by grind⟩

theorem exists_holds {a : Inequality} {v : ℕ} (h : coefficient a v ≠ 0) : ∃ y, Holds a (x + Pi.single v y) := by
  have : (coefficient a v : ℝ) ≠ 0 := by exact_mod_cast h
  exact ⟨(1 - value a x) / coefficient a v, by simp [Holds, value_add_single, mul_div_cancel₀ _ this]⟩

theorem Holds.of_le {a : Inequality} {x' : ℕ → ℝ} (h : Holds a x) (le : value a x ≤ value a x') : Holds a x' := by
  unfold Holds at *; split_ifs at h ⊢ <;> linarith

end Inequality

/-- If a set meets each of finitely many upward closed sets, then it meets their intersection. -/
theorem exists_forall_of_monotone {ι β : Type} [LinearOrder β] (l : List ι) {A : ι → β → Prop} {B : β → Prop}
    (mono : ∀ i ∈ l, ∀ y z, y ≤ z → A i y → A i z) (ne : ∃ y, B y) (meet : ∀ i ∈ l, ∃ y, A i y ∧ B y) :
    ∃ y, (∀ i ∈ l, A i y) ∧ B y := by
  induction l with
  | nil => simpa using ne
  | cons i l ih =>
    simp only [List.forall_mem_cons] at mono meet ⊢
    obtain ⟨y, hy, By⟩ := ih mono.2 meet.2
    obtain ⟨z, hz, Bz⟩ := meet.1
    rcases le_total y z with h | h
    exacts [⟨z, ⟨hz, fun j hj => mono.2 j hj y z h (hy j hj)⟩, Bz⟩, ⟨y, ⟨mono.1 z y h hz, hy⟩, By⟩]

namespace Formula

open Inequality

def Holds (φ : Formula) (x : ℕ → ℝ) : Prop := ∃ c ∈ φ, ∀ a ∈ c, Inequality.Holds a x

def and (φ ψ : Formula) : Formula := φ.flatMap fun c => ψ.map fun d => c ++ d

theorem holds_and (φ ψ : Formula) : Holds (and φ ψ) x ↔ Holds φ x ∧ Holds ψ x := by
  simp only [Holds, and, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨_, ⟨c, hc, d, hd, rfl⟩, h⟩
    exact ⟨⟨c, hc, (List.forall_mem_append.1 h).1⟩, d, hd, (List.forall_mem_append.1 h).2⟩
  · rintro ⟨⟨c, hc, h⟩, d, hd, h'⟩
    exact ⟨_, ⟨c, hc, d, hd, rfl⟩, List.forall_mem_append.2 ⟨h, h'⟩⟩

def not (φ : Formula) : Formula := φ.foldr (fun c ψ => and (c.map fun a => [neg a]) ψ) [[]]

theorem holds_not (φ : Formula) : Holds (not φ) x ↔ ¬Holds φ x := by
  induction φ with
  | nil => simp [Holds, not]
  | cons c φ ih =>
    rw [not, List.foldr_cons, holds_and, ← not, ih]
    simp only [Holds, List.mem_map, exists_exists_and_eq_and, List.forall_mem_singleton, holds_neg]
    simp only [List.mem_cons, exists_eq_or_imp, not_or, not_forall, exists_prop]

/-- The formula in which each variable `i` is replaced by the variable `σ i`. -/
def rename (σ : ℕ → ℕ) (φ : Formula) : Formula :=
  φ.map fun c => c.map fun a => (a.1.map fun t => (σ t.1, t.2), a.2)

theorem holds_rename (σ : ℕ → ℕ) (φ : Formula) : Holds (rename σ φ) x ↔ Holds φ fun i => x (σ i) := by
  simp only [Holds, rename, List.mem_map (l := φ), exists_exists_and_eq_and, List.forall_mem_map, Inequality.Holds,
    value, List.map_map, Function.comp_def]

/-- **Fourier-Motzkin elimination** in one system: keep the inequalities without the variable, and compare each lower
bound on it with each upper bound. -/
def eliminateIn (v : ℕ) (c : List Inequality) : List Inequality :=
  c.filter (fun a => coefficient a v = 0) ++ (c.filter fun a => 0 < coefficient a v).flatMap fun a =>
    (c.filter fun b => coefficient b v < 0).map fun b =>
      combine (-coefficient b v) a (coefficient a v) b (a.2.2 || b.2.2)

theorem holds_eliminateIn (v : ℕ) (c : List Inequality) :
    (∀ a ∈ eliminateIn v c, Inequality.Holds a x) ↔ ∃ y, ∀ a ∈ c, Inequality.Holds a (x + Pi.single v y) := by
  have free {a : Inequality} (h : coefficient a v = 0) (y) :
      Inequality.Holds a (x + Pi.single v y) ↔ Inequality.Holds a x := by
    simp [Inequality.Holds, value_add_single, h]
  simp only [eliminateIn, List.forall_mem_append, List.forall_mem_flatMap, List.forall_mem_map, List.forall_mem_filter,
    decide_eq_true_eq]
  refine ⟨fun ⟨zero, pairs⟩ => ?_, fun ⟨y, h⟩ => ⟨fun a ha e => (free e y).1 (h a ha),
    fun a ha pos b hb neg => (holds_combine pos neg).2 ⟨y, h a ha, h b hb⟩⟩⟩
  have lower {B} := exists_forall_of_monotone (c.filter fun a => 0 < coefficient a v) (B := B)
    (A := fun a y => Inequality.Holds a (x + Pi.single v y)) <| List.forall_mem_filter.2 fun a _ pos y z le h =>
      h.of_le <| by
        have : (0 : ℝ) < coefficient a v := by exact_mod_cast of_decide_eq_true pos
        rw [value_add_single, value_add_single]; nlinarith
  have upper {B} := exists_forall_of_monotone (c.filter fun a => coefficient a v < 0) (B := B)
    (A := fun a y => Inequality.Holds a (x + Pi.single v (-y))) <| List.forall_mem_filter.2 fun a _ neg y z le h =>
      h.of_le <| by
        have : (coefficient a v : ℝ) < 0 := by exact_mod_cast of_decide_eq_true neg
        rw [value_add_single, value_add_single]; nlinarith
  simp only [List.forall_mem_filter, decide_eq_true_eq] at lower upper
  obtain ⟨y, up, low⟩ := upper
    (B := fun y => ∀ a ∈ c, 0 < coefficient a v → Inequality.Holds a (x + Pi.single v (-y)))
    (let ⟨y, h, _⟩ := lower (B := fun _ => True) ⟨0, trivial⟩ fun a _ pos => by simpa using exists_holds pos.ne'
     ⟨-y, by rwa [neg_neg]⟩) fun b hb neg =>
    let ⟨y, h, h'⟩ := lower (exists_holds neg.ne) fun a ha pos => (holds_combine pos neg).1 (pairs a ha pos b hb neg)
    ⟨-y, by rw [neg_neg]; exact ⟨h', h⟩⟩
  refine ⟨-y, fun a ha => ?_⟩
  rcases lt_trichotomy (coefficient a v) 0 with h | h | h
  exacts [up a ha h, (free h _).2 (zero a ha h), low a ha h]

def eliminate (v : ℕ) (φ : Formula) : Formula := φ.map fun c => eliminateIn v c

theorem holds_eliminate (v : ℕ) (φ : Formula) : Holds (eliminate v φ) x ↔ ∃ y, Holds φ (x + Pi.single v y) := by
  simp only [Holds, eliminate, List.mem_map, exists_exists_and_eq_and, holds_eliminateIn]
  exact ⟨fun ⟨c, hc, y, h⟩ => ⟨y, c, hc, h⟩, fun ⟨y, c, hc, h⟩ => ⟨c, hc, y, h⟩⟩

theorem computable_and : TuringComputable fun p : Formula × Formula => and p.1 p.2 := by unfold and; computable

theorem computable_not : TuringComputable fun φ => not φ := by unfold not and neg combine; computable

theorem computable_eliminate (v : ℕ) : TuringComputable fun φ => eliminate v φ := by
  have : TuringComputable fun a => coefficient a v := by unfold coefficient; computable
  unfold eliminate eliminateIn combine; computable

/-- The truth of a formula without variables can be decided. -/
theorem isDecidable_holds : IsDecidable {φ : Formula | Holds φ 0} :=
  IsDecidable.congr (A := {φ : Formula | ∃ c ∈ φ, ∀ a ∈ c, 0 < a.2.1 ∨ a.2.2 = false ∧ 0 ≤ a.2.1})
      (by computable) fun φ =>
    exists_congr fun c => and_congr_right fun _ => forall₂_congr fun a _ => by
      have : value a 0 = a.2.1 := by simp [value]
      simp only [Inequality.Holds, this]
      norm_cast
      grind

end Formula

end FourSphere
