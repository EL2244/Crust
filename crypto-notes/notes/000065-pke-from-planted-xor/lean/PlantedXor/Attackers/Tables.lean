import PlantedXor.Hybrids.Basic

/-!
# One setting for all hard instances

The assumption does not say which numbers of summands are hard. So the parameter of the final setting carries an arbitrary
table of such numbers, one for each length, and the reductions are the same for every table.
-/

noncomputable section
namespace PlantedXor
open Complexity Cryptography Filter

/-- The sizes of a scheme, together with the number `u` of bits in a digit. -/
structure Sizes where
  (u n J t r K : ℕ)

/-- A bound on all the sizes. -/
def Sizes.total (x : Sizes) : ℕ := 2 ^ x.u + x.n + x.J + x.t + x.r + x.K

/-- The whole number `D` that stands in for `1 / δ`. -/
def ratio (δ : ℝ) : ℕ := max 2 ⌈1 / δ⌉₊

theorem two_le_ratio (δ : ℝ) : 2 ≤ ratio δ := le_max_left _ _

theorem inv_le_ratio (δ : ℝ) : 1 / δ ≤ ratio δ := (Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right _ _))

theorem tableSize_le_pow_ratio (δ : ℝ) (u w : ℕ) : tableSize δ (u * w) ≤ (2 ^ u) ^ (ratio δ * w) := by
  rw [← pow_mul, mul_comm (ratio δ), ← mul_assoc]
  refine Nat.pow_le_pow_right two_pos (Nat.ceil_le.2 ?_)
  grw [Nat.cast_mul (u * w), div_eq_mul_one_div, inv_le_ratio δ]

theorem length_le_tableSize {δ : ℝ} (pos : 0 < δ) (lt : δ < 1) (w : ℕ) : 2 ^ w ≤ tableSize δ w :=
  Nat.pow_le_pow_right two_pos <| Nat.cast_le.1 <|
    ((le_div_iff₀ pos).2 (mul_le_of_le_one_right (Nat.cast_nonneg w) lt.le)).trans (Nat.le_ceil _)

/-- Sizes that satisfy `Good`, and a choice of a number of summands for each of the lengths `q, …, q ^ top`. -/
structure Tabled (δ : ℝ) (top : ℕ) (Good : Sizes → Prop) where
  sizes : Sizes
  good : Good sizes
  pos : 0 < sizes.u
  choice : ℕ → ℕ

namespace Tabled
variable {δ : ℝ} {top : ℕ} {Good : Sizes → Prop}

/-- The number of strings at the length `q ^ w`. -/
def M (a : Tabled δ top Good) (w : ℕ) : ℕ := if w ≤ top then tableSize δ (a.sizes.u * w) else 0

/-- The number of summands there. A choice that is too large is cut down. -/
def t (a : Tabled δ top Good) (w : ℕ) : ℕ := min (min (a.choice w) a.sizes.t) (min (2 ^ a.sizes.u) (a.M w))

/-- All the numbers, which an algorithm receives in unary. -/
def numbers (a : Tabled δ top Good) : (List ℕ × List ℕ) × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  (((List.range (top + 1)).map a.M, (List.range (top + 1)).map a.t),
    2 ^ a.sizes.u, a.sizes.n, a.sizes.J, a.sizes.t, a.sizes.r, a.sizes.K)

theorem getD_table {f : ℕ → ℕ} {w : ℕ} (zero : ¬w ≤ top → f w = 0) :
    f w = ((List.range (top + 1)).map f).getD w 0 := by
  grind

theorem ptime_numbers : PTime (fun a : Tabled δ top Good => enc a.numbers) fun a => a.numbers := PTree.self

instance : Setting (ratio δ) (Tabled δ top Good) where
  code a := enc a.numbers
  u a := a.sizes.u
  strings w a := a.M w
  summands w a := a.t w
  longest := top
  two_le := two_le_ratio δ
  u_pos a := a.pos
  strings_le w a := by
    unfold M
    split_ifs
    exacts [tableSize_le_pow_ratio δ _ w, Nat.zero_le _]
  summands_le _ _ := (min_le_right _ _).trans (min_le_left _ _)
  summands_le_strings _ _ := (min_le_right _ _).trans (min_le_right _ _)
  ptime_two_pow := ptime_numbers.snd.fst
  ptime_strings w := (ptime_numbers.fst.fst.getD (.const w) (.const 0)).congr fun a =>
    getD_table (f := a.M) fun h => ite_eq_right h
  ptime_summands w := (ptime_numbers.fst.snd.getD (.const w) (.const 0)).congr fun a =>
    getD_table (f := a.t) fun h => by simp [t, M, h]

@[ptime] theorem ptime_u : PTime code fun a : Tabled δ top Good => a.sizes.u := PlantedXor.ptime_u
@[ptime] theorem ptime_n : PTime code fun a : Tabled δ top Good => a.sizes.n := ptime_numbers.snd.snd.fst
@[ptime] theorem ptime_J : PTime code fun a : Tabled δ top Good => a.sizes.J := ptime_numbers.snd.snd.snd.fst
@[ptime] theorem ptime_t : PTime code fun a : Tabled δ top Good => a.sizes.t := ptime_numbers.snd.snd.snd.snd.fst
@[ptime] theorem ptime_r : PTime code fun a : Tabled δ top Good => a.sizes.r := ptime_numbers.snd.snd.snd.snd.snd.fst
@[ptime] theorem ptime_K : PTime code fun a : Tabled δ top Good => a.sizes.K := ptime_numbers.snd.snd.snd.snd.snd.snd

theorem q_eq (a : Tabled δ top Good) : q a = 2 ^ a.sizes.u := rfl

theorem summands_le_weight (w : ℕ) (a : Tabled δ top Good) : summands w a ≤ a.sizes.t :=
  (min_le_left _ _).trans (min_le_right _ _)

/-- A choice that is not too large is followed. -/
theorem instance_eq (pos : 0 < δ) (lt : δ < 1) (a : Tabled δ top Good) {w : ℕ} (hw : 0 < w) (le : w ≤ top)
    (few : a.choice w ≤ a.sizes.t) (weight : a.sizes.t ≤ 2 ^ a.sizes.u) {β : Sort*} (f : ℕ → ℕ → ℕ → β) :
    f (q a ^ w) (strings w a) (summands w a) = f (2 ^ (a.sizes.u * w)) (tableSize δ (a.sizes.u * w)) (a.choice w) := by
  have many := (Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_right a.sizes.u hw)).trans
    (length_le_tableSize pos lt (a.sizes.u * w))
  have hM : a.M w = tableSize δ (a.sizes.u * w) := ite_eq_left le
  have ht : a.t w = a.choice w := by rw [t, hM]; omega
  rw [pow_mul, ← hM, ← ht]
  rfl

/-- The code of a parameter is made of a fixed number of numbers, each polynomial in the sizes. -/
theorem code_induction {β : Type} {P : (β → Tree) → Prop} (a : β → Tabled δ top Good)
    (node : ∀ e e', P e → P e' → P fun b => .node (e b) (e' b))
    (number : ∀ (m : β → ℕ) (k : ℕ), (∀ b, m b ≤ (a b).sizes.total ^ k) → P fun b => enc (m b)) :
    P fun b => code (a b) := by
  have size (m : β → ℕ) (le : ∀ b, m b ≤ (a b).sizes.total) : P fun b => enc (m b) := number m 1 (by simpa using le)
  have digit (b) : 2 ^ (a b).sizes.u ≤ (a b).sizes.total := by unfold Sizes.total; omega
  have list (f : β → ℕ → ℕ) (le : ∀ b w, f b w ≤ strings w (a b)) (l : List ℕ) : P fun b => enc (l.map (f b)) := by
    induction l with
    | nil => exact size (fun _ => 0) fun _ => Nat.zero_le _
    | cons w l ih =>
      exact node _ _ (number (f · w) _ fun b => (le b w).trans ((strings_le w _).trans (Nat.pow_le_pow_left (digit b) _))) ih
  show P fun b => enc (a b).numbers
  simp only [numbers]
  refine node _ _ (node _ _ (list _ (fun _ _ => le_rfl) _) (list _ (fun b w => summands_le_strings w (a b)) _))
    (node _ _ (size _ digit) (node _ _ (size _ ?_) (node _ _ (size _ ?_) (node _ _ (size _ ?_)
      (node _ _ (size _ ?_) (size _ ?_))))))
  all_goals
    intro b
    dsimp only [Sizes.total]
    generalize 2 ^ (a b).sizes.u = q
    omega

end Tabled

/-- For all sizes that satisfy `Good`, and whichever numbers of summands up to `t` are hard, the laws `μ` and `ν` are
connected by a sequence of hybrids that uses only the lengths `q, …, q ^ top`. -/
abbrev Connected (δ : ℝ) (top : ℕ) (Good : Sizes → Prop) {Y : Sizes → Type} [∀ x, Coded (Y x)] (μ ν : ∀ x, Law (Y x)) :
    Prop := (fun a : Tabled δ top Good => μ a.sizes) ≈ₕ fun a => ν a.sizes

/-- The sizes are polynomially related to the security parameter `n`, and `t` has one digit. -/
structure Sizes.Near (x : Sizes) (c n : ℕ) : Prop where
  large : n ≤ x.t ^ c
  weight : x.t ≤ 2 ^ x.u
  small : x.total ≤ n ^ c

end PlantedXor
