import WalkingOut.Definitions.Oracle
import WalkingOut.Oracle.Forest.Heights

/-!
# The forest of one length, and the walk on it (Sections 10.3 and 10.4)

There is a root for each clock and each extended height. A fresh string is a child of a root, and masking or moving a
string passes to one of its children. Strings have `4w` bits where the paper has `3w`, and `w` is slightly larger.
-/

noncomputable section
namespace WalkingOut.Oracle
open Complexity Cryptography

/-- The last clock `T`, the number `R` of steps, the lengths `α` of a move and `κ` of the coins, and a number `w` such
that the forest has at most `2^w` nodes. -/
structure Shape : Type where
  (T R α κ w : ℕ)
  wide : (κ + 3) * (T + 2) + R + α + 2 ≤ w

namespace Shape
variable (P : Shape)

/-- The linear part of `wide`: all the parameters are well below `w`. -/
theorem le_w : 3 * P.T + 2 * P.κ + P.R + P.α + 8 ≤ P.w := by linarith [P.wide, Nat.zero_le (P.κ * P.T)]

/-- The length of a string. -/
abbrev s : ℕ := 4 * P.w

theorem s_eq : P.s = 4 * P.w := rfl

/-- A label without its clock: the extended height of a root, where `R + 1` means dead, or a string. -/
abbrev Body : Type := Fin (P.R + 2) ⊕ Str P.s

theorem pr_zero (a : ℕ) : ((unif (Str a)).pr fun m => m = 0) = 1 / 2 ^ a := by simp [pr_unif_eq]

/-- The forest. A cell has a clock, a body, a bit that is true for a move and false for a mask, and coins. Its value is
a string and `α` bits, which are all zero if the move is correct. -/
@[reducible] def forest : Forest where
  Cell := Fin P.T × P.Body × Bool × Str P.κ
  Label := Fin (P.T + 1) × P.Body
  Value _ := Str P.s × Str P.α
  parent c := (c.1.castSucc, c.2.1)
  childOf c v := (c.1.succ, .inr v.1)
  Correct c v := c.2.2.1 = true → v.2 = 0
  drop c := if c.2.2.1 then P.α else 0
  root h t := ∃ c : Fin (P.R + 2), h.2 = .inl c ∧ c.val ≤ P.R ∧ t = P.α * c
  clock h := h.1
  Unfixed _ := True
  T := P.T
  clock_le h := h.1.is_le
  clock_childOf _ _ := rfl
  not_root_childOf _ _ _ := by simp
  unfixed_childOf _ _ := Iff.rfl
  pr_correct_le := by
    rintro ⟨j, b, _ | _, r⟩
    · simp
    · simpa using ((pr_unif_snd (Ξ := Str P.s) fun m : Str P.α => m = 0).trans (pr_zero _)).le

/-- The root of extended height `t`. -/
def rootAt (t : ℕ) : P.Body := .inl (Fin.clamp t (P.R + 1))

variable {P}

/-- The string of the child of `b` at clock `j`, under a move or a mask with the coins `r`. -/
def childString (x : P.forest.Config) (j : ℕ) (b : P.Body) (isMove : Bool) (r : Str P.κ) : Str P.s :=
  if h : j < P.T then (x ((⟨j, h⟩, b, isMove, r), false)).1 else 0

theorem childString_eq (x : P.forest.Config) (j : Fin P.T) (b : P.Body) (isMove : Bool) (r : Str P.κ) :
    childString x j b isMove r = (x ((j, b, isMove, r), false)).1 := dite_eq_left j.isLt

open scoped Classical in
/-- **The computational walk.** -/
def walk (x : P.forest.Config) : WalkMaps P.α P.s P.κ where
  correct _ m := if m = 0 then 1 else 0
  fresh j t r := childString x (j - 1) (P.rootAt t) false r
  miss j _ p := childString x (j - 1) (P.rootAt (P.R + 1)) false p.2
  remask j p := childString x j (.inr p.1) false p.2
  step j p := childString x j (.inr p.1) true p.2
  atBottom y := if Forest.HeightLe x (Fin.last _, .inr y) 0 then 1 else 0

end Shape
end WalkingOut.Oracle
