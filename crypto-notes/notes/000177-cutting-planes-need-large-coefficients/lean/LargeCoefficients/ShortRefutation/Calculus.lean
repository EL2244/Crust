import Shared.ProofSystems.CuttingPlanes.Basic
/-!
# Writing cutting planes derivations

A line is identified with its left side minus its right side, a function on assignments, so that two ways of writing a
line are compared by algebra. The rules of `Derives` are those of cutting planes. They count the lines and bound their
values, and `Derives.refutation` turns the result into an actual list of lines.
-/
namespace LargeCoefficients
open ProofSystems CuttingPlanes Finset
variable {V : Type}

/-- The form `f` stands for the line `f ≥ 0`. -/
abbrev Form (V : Type) := (V → Bool) → ℤ

/-- The value of a literal, 0 or 1. -/
def lit (v : V) (t : Bool) : Form V := fun x => if x v = t then 1 else 0

theorem lit_not (v : V) (t : Bool) (x) : lit v (!t) x = 1 - lit v t x := by cases t <;> cases h : x v <;> simp [lit, h]

theorem lit_false (v : V) (x) : lit v false x = 1 - lit v true x := lit_not v true x

theorem lit_mem (v : V) (t : Bool) (x) : 0 ≤ lit v t x ∧ lit v t x ≤ 1 := by rw [lit]; omega

variable [DecidableEq V]

/-- `Derives Φ known f n B`: from the clauses `Φ` and the lines `known`, the line `f ≥ 0` is derived in at most `n`
further lines, all of absolute value at most `B` on every assignment. -/
inductive Derives (Φ : CNF V) : Set (Form V) → Form V → ℕ → ℤ → Prop
  | reuse {known f} (B) : f ∈ known → (∀ x, |f x| ≤ B) → Derives Φ known f 0 B
  | bound {known} (v t) : Derives Φ known (lit v t) 1 1
  | given {known C} : C ∈ Φ → Derives Φ known (fun x => ∑ l ∈ C.toFinset, lit l.1 l.2 x - 1) 1 (C.length + 1)
  | add {known f g m n A B} : Derives Φ known f m A → Derives Φ known g n B →
      Derives Φ known (fun x => f x + g x) (m + n + 1) (A + B)
  | mul {known f n B} : Derives Φ known f n B → ∀ c, 0 < c → Derives Φ known (fun x => c * f x) (n + 1) (c * B)
  /-- Divide by `c`, and round away the remainder `r`. -/
  | div {known f n B} : Derives Φ known f n B → ∀ c r (g : Form V), 0 ≤ r ∧ r < c → (∀ x, f x = c * g x + r) →
      Derives Φ known g (n + 1) B
  /-- A line is counted once, and may then be used any number of times. -/
  | cut {known f g m n B} : Derives Φ known f m B → Derives Φ (insert f known) g n B → Derives Φ known g (m + n) B
  | weaken {known f m n A B} : Derives Φ known f m A → m ≤ n → A ≤ B → Derives Φ known f n B

namespace Derives
variable {Φ : CNF V} {known : Set (Form V)} {f g : Form V} {m n : ℕ} {A B : ℤ}

/-! ## Derived rules -/

/-- Rewrite the line, and round up its cost. -/
theorem as (h : Derives Φ known f m A) (eq : ∀ x, f x = g x) (lines : m ≤ n) (values : A ≤ B) : Derives Φ known g n B :=
  funext eq ▸ h.weaken lines values

theorem zero [Nonempty V] : Derives Φ known (fun _ => 0) 4 2 :=
  let ⟨v⟩ := ‹Nonempty V›
  ((bound v true).add (bound v false)).div 2 1 _ (by omega) fun x => by rw [lit_false]; ring

/-- The literals of a clause add up to at least 1, also if some are repeated. -/
theorem clause {C : Clause V} (h : C ∈ Φ) :
    Derives Φ known (fun x => (C.map fun l => lit l.1 l.2 x).sum - 1) (2 * C.length + 1) (2 * C.length + 1) := by
  have repeats (D : Clause V) : Derives Φ known (fun x => ∑ l ∈ C.toFinset, lit l.1 l.2 x - 1 +
      ((D.map fun l => lit l.1 l.2 x).sum - ∑ l ∈ D.toFinset, lit l.1 l.2 x))
      (2 * D.length + 1) (C.length + 1 + D.length) := by
    induction D with
    | nil => simpa using given h
    | cons l D ih =>
      by_cases hl : l ∈ D
      · exact (ih.add (bound l.1 l.2)).as (fun x => by simp [hl]; ring) (by grind) (by grind)
      · exact ih.as (fun x => by simp [hl]) (by simp) (by simp)
  exact (repeats C).as (fun x => by ring) le_rfl (by omega)

/-- Add `K` lines with the multipliers `1, 2, 4, …`. -/
theorem weighted [Nonempty V] {K : ℕ} {f : Fin K → Form V} (h : ∀ i, Derives Φ known (f i) n B) (hB : 2 ≤ B) :
    Derives Φ known (fun x => ∑ i, 2 ^ i.val * f i x) ((n + 2) * K + 4) (B * 2 ^ K) := by
  induction K with
  | zero => exact zero.as (by simp) (by omega) (by omega)
  | succ K ih =>
    exact ((ih fun i => h i.castSucc).add ((h (Fin.last K)).mul (2 ^ K) (by positivity))).as
      (fun x => by simp [Fin.sum_univ_castSucc]) (le_of_eq (by ring)) (le_of_eq (by ring))

/-- Derive a family of lines in the order of their ranks, and then a last line from all of them. -/
theorem inOrder {α : Type} [Fintype α] (rank : α → ℕ) (claim : α → Form V)
    (step : ∀ a known, (∀ a', rank a' < rank a → claim a' ∈ known) → Derives Φ known (claim a) n B)
    (last : ∀ known, (∀ a, claim a ∈ known) → Derives Φ known g n B) :
    Derives Φ ∅ g ((Fintype.card α + 1) * n) B := by
  classical
  suffices ∀ (todo : Finset α) known, (∀ a ∉ todo, claim a ∈ known) → Derives Φ known g ((#todo + 1) * n) B from
    this univ ∅ (by simp)
  intro todo
  induction todo using Finset.induction_on_min_value rank with
  | empty => simpa using last
  | insert a todo new least ih =>
    intro known h
    refine ((step a known fun a' lt => h a' ?_).cut (ih _ ?_)).weaken
      (le_of_eq (by rw [card_insert_of_notMem new]; ring)) le_rfl
    all_goals grind

/-! ## What the rules mean -/

theorem sound (h : Derives Φ known f n B) {x : V → Bool} (hΦ : Φ.Holds x) (hknown : ∀ g ∈ known, 0 ≤ g x) : 0 ≤ f x := by
  induction h with
  | reuse _ h => exact hknown _ h
  | bound v t => exact (lit_mem v t x).1
  | given h =>
    obtain ⟨l, hl, holds⟩ := hΦ _ h
    exact sub_nonneg.2 ((single_le_sum (fun l _ => (lit_mem l.1 l.2 x).1) (List.mem_toFinset.2 hl)).trans' (ite_eq_left holds).ge)
  | add _ _ ih ih' => exact add_nonneg (ih hknown) (ih' hknown)
  | mul _ c pos ih => exact mul_nonneg pos.le (ih hknown)
  | div _ c r g hr eq ih => have := eq x ▸ ih hknown; nlinarith
  | cut _ _ ih ih' => exact ih' (Set.forall_mem_insert.2 ⟨ih hknown, hknown⟩)
  | weaken _ _ _ ih => exact ih hknown

theorem abs_le (h : Derives Φ known f n B) (x : V → Bool) : |f x| ≤ B := by
  induction h with
  | reuse _ _ h => exact h x
  | bound v t => have := lit_mem v t x; exact _root_.abs_le.2 (by omega)
  | @given _ C h =>
    have lower := sum_nonneg (s := C.toFinset) fun l _ => (lit_mem l.1 l.2 x).1
    have upper := sum_le_sum (s := C.toFinset) fun l _ => (lit_mem l.1 l.2 x).2
    have := C.toFinset_card_le
    simp only [sum_const, nsmul_eq_mul] at upper
    exact _root_.abs_le.2 (by dsimp only; omega)
  | add _ _ ih ih' => exact (abs_add_le _ _).trans (add_le_add ih ih')
  | mul _ c pos ih => rw [abs_mul, abs_of_pos pos]; gcongr
  | div _ c r g hr eq ih =>
    rw [eq, _root_.abs_le] at ih
    obtain neg | nonneg := lt_or_ge (g x) 0
    · rw [abs_of_neg neg]; nlinarith
    · rw [abs_of_nonneg nonneg]; nlinarith
  | cut _ _ _ ih => exact ih
  | weaken _ _ le ih => exact ih.trans le

end Derives

/-! ## From the rules to a list of lines -/

variable [Fintype V] {Φ : CNF V}

/-- The left side of a line minus its right side. -/
def slack (I : Inequality V) : Form V := fun x => ∑ v, I.coeff v * (x v).toInt - I.bound

/-- The line of a linear form, read off from its values at 0 and at the unit vectors. -/
def lineOf (f : Form V) : Inequality V := ⟨fun v => f (· = v) - f fun _ => false, -f fun _ => false⟩

theorem lineOf_slack (I : Inequality V) : lineOf (slack I) = I := by
  have unit (u v : V) : (decide (u = v)).toInt = if u = v then 1 else 0 := by split <;> simp [*]
  ext <;> simp [lineOf, slack, unit]

theorem slack_ofClause (C : Clause V) (x) : slack (ofClause C) x = ∑ l ∈ C.toFinset, lit l.1 l.2 x - 1 := by
  rw [← univ_inter C.toFinset, ← sum_ite_mem, Fintype.sum_prod_type, slack]
  simp only [ofClause, sub_sub_eq_add_sub, ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun v _ => by cases h : x v <;> simp [lit, h]

/-- A derivation whose lines have absolute value at most `B`. -/
def BoundedDerivation (Φ : CNF V) (B : ℤ) (lines : List (Inequality V)) : Prop :=
  Derivation (Infers Φ) lines ∧ ∀ I ∈ lines, ∀ x, |slack I x| ≤ B

/-- Any derivation that has the known lines can be continued as the rules say. -/
theorem Derives.exists_lines {known f n B} (h : Derives Φ known f n B) {cap : ℤ} (le : B ≤ cap) {old}
    (valid : BoundedDerivation Φ cap old) (has : ∀ g ∈ known, ∃ I ∈ old, slack I = g) :
    ∃ new, BoundedDerivation Φ cap new ∧ old ⊆ new ∧ new.length ≤ old.length + n ∧ ∃ I ∈ new, slack I = f := by
  have nonneg {known f n B} (h : Derives Φ known f n B) : 0 ≤ B := (abs_nonneg _).trans (h.abs_le fun _ => false)
  have infer {old mid ps I known f n B} (h : Derives Φ known f n B) (le : B ≤ cap) (valid : BoundedDerivation Φ cap mid)
      (sub : old ⊆ mid) (len : mid.length < old.length + n) (rule : Infers Φ ps I) (premises : ps ⊆ mid)
      (eq : ∀ x, slack I x = f x) :
      ∃ new, BoundedDerivation Φ cap new ∧ old ⊆ new ∧ new.length ≤ old.length + n ∧ ∃ I ∈ new, slack I = f :=
    ⟨I :: mid, ⟨valid.1.cons rule premises, List.forall_mem_cons.2 ⟨fun x => eq x ▸ (h.abs_le x).trans le, valid.2⟩⟩,
      List.subset_cons_of_subset _ sub, len, I, .head _, funext eq⟩
  induction h generalizing old with
  | reuse _ h => exact ⟨old, valid, List.Subset.refl _, le_rfl, has _ h⟩
  | @bound known v t =>
    cases t
    · exact infer (known := known) (.bound v _) le valid (List.Subset.refl _) (by omega) (.given (.le_one v)) (by simp)
        fun x => by cases h : x v <;> simp [slack, lit, h]
    · exact infer (known := known) (.bound v _) le valid (List.Subset.refl _) (by omega) (.given (.nonneg v)) (by simp)
        fun x => by cases h : x v <;> simp [slack, lit, h]
  | @given known C h =>
    exact infer (known := known) (.given h) le valid (List.Subset.refl _) (by omega) (.given (.clause h)) (by simp)
      (slack_ofClause C)
  | add h h' ih ih' =>
    obtain ⟨mid, valid, sub, len, I, hI, rfl⟩ := ih (by linarith [nonneg h']) valid has
    obtain ⟨new, valid, sub', len', J, hJ, rfl⟩ := ih' (by linarith [nonneg h]) valid (by grind)
    refine infer (h.add h') le valid (List.Subset.trans sub sub') (by omega) (.add I J) (by simp [sub' hI, hJ]) fun x => ?_
    simp only [slack, add_mul, sum_add_distrib]; ring
  | mul h c pos ih =>
    obtain ⟨mid, valid, sub, len, I, hI, rfl⟩ := ih ((le_mul_of_one_le_left (nonneg h) pos).trans le) valid has
    refine infer (h.mul c pos) le valid sub (by omega) (.multiply I pos) (by simp [hI]) fun x => ?_
    simp only [slack, mul_sub, mul_sum, mul_assoc]
  | div h c r g hr eq ih =>
    obtain ⟨mid, valid, sub, len, I, hI, rfl⟩ := ih le valid has
    have pos : 0 < c := by omega
    -- The values of the line show that its coefficients are multiples of `c`.
    obtain ⟨a, b, rfl⟩ : ∃ (a : V → ℤ) (b : ℤ), I = ⟨fun v => c * a v, c * b - r⟩ :=
      ⟨(lineOf g).coeff, (lineOf g).bound, by rw [← lineOf_slack I]; ext <;> simp only [lineOf, eq] <;> ring⟩
    refine infer (h.div c r g hr eq) le valid sub (by omega) (.divide a (c * b - r) pos) (by simp [hI]) fun x => ?_
    rw [show c * b - r + c - 1 = c - 1 - r + c * b by ring, Int.add_mul_ediv_left _ _ pos.ne',
      Int.ediv_eq_zero_of_lt (by omega) (by omega)]
    have := eq x
    simp only [slack, mul_assoc, ← mul_sum] at this ⊢
    exact mul_left_cancel₀ pos.ne' (by linarith)
  | cut _ _ ih ih' =>
    obtain ⟨mid, valid, sub, len, found⟩ := ih le valid has
    obtain ⟨new, valid, sub', len', found'⟩ := ih' le valid (Set.forall_mem_insert.2 ⟨found, by grind⟩)
    exact ⟨new, valid, List.Subset.trans sub sub', by omega, found'⟩
  | weaken _ _ le' ih =>
    obtain ⟨new, valid, sub, len, found⟩ := ih (le'.trans le) valid has
    exact ⟨new, valid, sub, by omega, found⟩

/-- A derivation of `-1 ≥ 0` is a cutting planes refutation. A coefficient is a difference of two values of its line, and
the right side is a value up to sign. -/
theorem Derives.refutation {n B} (h : Derives Φ ∅ (fun _ => -1) n B) :
    ∃ lines, Refutation Φ lines ∧ lines.length ≤ n ∧ ∀ I ∈ lines, (∀ v, |I.coeff v| ≤ 2 * B) ∧ |I.bound| ≤ B := by
  obtain ⟨lines, valid, -, len, I, hI, eq⟩ := h.exists_lines le_rfl (old := []) ⟨.nil, by simp⟩ (by simp)
  rw [← lineOf_slack I, eq] at hI
  refine ⟨lines, ⟨valid.1, hI⟩, by simpa using len, fun J hJ => ⟨fun v => ?_, ?_⟩⟩
  · rw [← lineOf_slack J, two_mul]
    exact (abs_sub _ _).trans (add_le_add (valid.2 J hJ _) (valid.2 J hJ _))
  · simpa [slack] using valid.2 J hJ fun _ => false

end LargeCoefficients
