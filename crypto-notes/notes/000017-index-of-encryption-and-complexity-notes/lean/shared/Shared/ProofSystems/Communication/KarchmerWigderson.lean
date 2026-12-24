import Shared.ProofSystems.Communication
import Shared.Complexity.Definitions.Formula
/-!
# The Karchmer–Wigderson theorem

De Morgan formulas for a nonconstant function and protocols for its Karchmer–Wigderson game are the same trees: Alice speaks at
the OR gates and Bob at the AND gates. So depth is communication, and size is the number of leaves. The same holds for monotone
formulas and the monotone game.
-/
namespace Communication
open Complexity Protocol DeMorganFormula
variable {V : Type}

/-- From a formula to a protocol. The parties walk down from the root, always to a subformula that is true at `x` and false
at `y`. -/
theorem protocol_of_formula (F : DeMorganFormula V) (one : ∃ x, F.eval x = true) (zero : ∃ y, F.eval y = false) :
    ∃ P : Protocol (V → Bool) (V → Bool) V, P.cost ≤ F.depth ∧ P.leaves ≤ F.size ∧
      ∀ x y, F.eval x = true → F.eval y = false →
        x (P.run x y) ≠ y (P.run x y) ∧ (F.IsMonotone → x (P.run x y) = true) := by
  induction F with
  | const b => cases b <;> simp [eval] at one zero
  | lit v b => exact ⟨output v, Nat.le_refl _, Nat.le_refl _, by simp only [eval, run, IsMonotone]; grind⟩
  | and F G ihF ihG =>
    simp only [eval, Bool.and_eq_true, Bool.and_eq_false_iff, depth, size, IsMonotone] at one zero ⊢
    replace ihF := ihF (one.imp fun _ => And.left)
    replace ihG := ihG (one.imp fun _ => And.right)
    -- Bob need not speak if one side is never false.
    by_cases hF : ∃ y, F.eval y = false <;> by_cases hG : ∃ y, G.eval y = false
    · obtain ⟨P, _, _, hP⟩ := ihF hF
      obtain ⟨Q, _, _, hQ⟩ := ihG hG
      refine ⟨bob F.eval fun b => bif b then Q else P, by simp [cost]; omega, by simp [leaves]; omega, fun x y hx hy => ?_⟩
      cases h : F.eval y <;> simp only [run, h, cond]
      · exact (hP x y hx.1 h).imp_right (· ∘ And.left)
      · exact (hQ x y hx.2 (by simpa [h] using hy)).imp_right (· ∘ And.right)
    · obtain ⟨P, _, _, hP⟩ := ihF hF
      exact ⟨P, by omega, by omega, fun x y hx hy =>
        (hP x y hx.1 (hy.resolve_right fun h => hG ⟨y, h⟩)).imp_right (· ∘ And.left)⟩
    · obtain ⟨Q, _, _, hQ⟩ := ihG hG
      exact ⟨Q, by omega, by omega, fun x y hx hy =>
        (hQ x y hx.2 (hy.resolve_left fun h => hF ⟨y, h⟩)).imp_right (· ∘ And.right)⟩
    · exact ((exists_or.1 zero).elim hF hG).elim
  | or F G ihF ihG =>
    simp only [eval, Bool.or_eq_true, Bool.or_eq_false_iff, depth, size, IsMonotone] at one zero ⊢
    replace ihF := (ihF · (zero.imp fun _ => And.left))
    replace ihG := (ihG · (zero.imp fun _ => And.right))
    by_cases hF : ∃ x, F.eval x = true <;> by_cases hG : ∃ x, G.eval x = true
    · obtain ⟨P, _, _, hP⟩ := ihF hF
      obtain ⟨Q, _, _, hQ⟩ := ihG hG
      refine ⟨alice F.eval fun b => bif b then P else Q, by simp [cost]; omega, by simp [leaves]; omega, fun x y hx hy => ?_⟩
      cases h : F.eval x <;> simp only [run, h, cond]
      · exact (hQ x y (by simpa [h] using hx) hy.2).imp_right (· ∘ And.right)
      · exact (hP x y h hy.1).imp_right (· ∘ And.left)
    · obtain ⟨P, _, _, hP⟩ := ihF hF
      exact ⟨P, by omega, by omega, fun x y hx hy =>
        (hP x y (hx.resolve_right fun h => hG ⟨x, h⟩) hy.1).imp_right (· ∘ And.left)⟩
    · obtain ⟨Q, _, _, hQ⟩ := ihG hG
      exact ⟨Q, by omega, by omega, fun x y hx hy =>
        (hQ x y (hx.resolve_left fun h => hF ⟨x, h⟩) hy.2).imp_right (· ∘ And.right)⟩
    · exact ((exists_or.1 one).elim hF hG).elim

/-- From a protocol to a formula. If the protocol finds a differing position for all `x` in `A` and `y` in `B`, then a formula of
the same shape separates `A` from `B`. It is monotone if `x` always has a 1 in that position. -/
theorem formula_of_protocol (P : Protocol (V → Bool) (V → Bool) V) (monotone : Prop) (A B : (V → Bool) → Prop)
    (h : ∀ x y, A x → B y → x (P.run x y) ≠ y (P.run x y) ∧ (monotone → x (P.run x y) = true)) :
    ∃ F : DeMorganFormula V, F.depth ≤ P.cost ∧ F.size ≤ P.leaves ∧ (monotone → F.IsMonotone) ∧
      (∀ x, A x → F.eval x = true) ∧ ∀ y, B y → F.eval y = false := by
  induction P generalizing A B with
  | output v =>
    simp only [run] at h
    by_cases hA : ∃ x, A x
    case neg => exact ⟨const false, Nat.le_refl _, Nat.zero_le _, fun _ => trivial, fun x hx => (hA ⟨x, hx⟩).elim, fun _ _ => rfl⟩
    by_cases hB : ∃ y, B y
    case neg => exact ⟨const true, Nat.le_refl _, Nat.zero_le _, fun _ => trivial, fun _ _ => rfl, fun y hy => (hB ⟨y, hy⟩).elim⟩
    obtain ⟨x₀, hx₀⟩ := hA
    obtain ⟨y₀, hy₀⟩ := hB
    refine ⟨lit v (x₀ v), Nat.le_refl _, Nat.le_refl _, (h x₀ y₀ hx₀ hy₀).2, fun x hx => ?_, fun y hy => ?_⟩
    · simp [eval, Bool.eq_not_of_ne (h x y₀ hx hy₀).1, Bool.eq_not_of_ne (h x₀ y₀ hx₀ hy₀).1]
    · simp [eval, Bool.eq_not_of_ne (h x₀ y hx₀ hy).1]
  | alice bit next ih =>
    have part (b) := ih b (fun x => A x ∧ bit x = b) B fun x y hx hy => hx.2 ▸ h x y hx.1 hy
    obtain ⟨F, _, _, mF, aF, bF⟩ := part false
    obtain ⟨G, _, _, mG, aG, bG⟩ := part true
    refine ⟨F.or G, by simp only [depth, cost]; omega, by simp only [size, leaves]; omega, fun m => ⟨mF m, mG m⟩,
      fun x hx => ?_, fun y hy => by simp [eval, bF y hy, bG y hy]⟩
    cases hb : bit x
    · simp [eval, aF x ⟨hx, hb⟩]
    · simp [eval, aG x ⟨hx, hb⟩]
  | bob bit next ih =>
    have part (b) := ih b A (fun y => B y ∧ bit y = b) fun x y hx hy => hy.2 ▸ h x y hx hy.1
    obtain ⟨F, _, _, mF, aF, bF⟩ := part false
    obtain ⟨G, _, _, mG, aG, bG⟩ := part true
    refine ⟨F.and G, by simp only [depth, cost]; omega, by simp only [size, leaves]; omega, fun m => ⟨mF m, mG m⟩,
      fun x hx => by simp [eval, aF x hx, aG x hx], fun y hy => ?_⟩
    cases hb : bit y
    · simp [eval, bF y ⟨hy, hb⟩]
    · simp [eval, bG y ⟨hy, hb⟩]

variable {f : (V → Bool) → Bool}

/-- The Karchmer–Wigderson theorem, for depth and size at once. -/
theorem karchmer_wigderson (one : ∃ x, f x = true) (zero : ∃ y, f y = false) (d s : Nat) :
    (∃ F : DeMorganFormula V, F.eval = f ∧ F.depth ≤ d ∧ F.size ≤ s) ↔
      ∃ P : Protocol _ _ V, P.Solves (KarchmerWigderson f) ∧ P.cost ≤ d ∧ P.leaves ≤ s := by
  constructor
  · rintro ⟨F, rfl, _, _⟩
    obtain ⟨P, _, _, hP⟩ := protocol_of_formula F one zero
    exact ⟨P, fun x y hx hy => (hP x y hx hy).1, by omega, by omega⟩
  · rintro ⟨P, hP, _, _⟩
    obtain ⟨F, _, _, -, h1, h0⟩ := formula_of_protocol P False (f · = true) (f · = false)
      fun x y hx hy => ⟨hP x y hx hy, False.elim⟩
    exact ⟨F, funext fun x => by cases h : f x; exact h0 x h; exact h1 x h, by omega, by omega⟩

/-- The Karchmer–Wigderson theorem for monotone formulas. -/
theorem karchmer_wigderson_monotone (one : ∃ x, f x = true) (zero : ∃ y, f y = false) (d s : Nat) :
    (∃ F : DeMorganFormula V, F.IsMonotone ∧ F.eval = f ∧ F.depth ≤ d ∧ F.size ≤ s) ↔
      ∃ P : Protocol _ _ V, P.Solves (MonotoneKarchmerWigderson f) ∧ P.cost ≤ d ∧ P.leaves ≤ s := by
  constructor
  · rintro ⟨F, monotone, rfl, _, _⟩
    obtain ⟨P, _, _, hP⟩ := protocol_of_formula F one zero
    refine ⟨P, fun x y hx hy => ?_, by omega, by omega⟩
    obtain ⟨differ, h⟩ := hP x y hx hy
    simpa [h monotone] using differ
  · rintro ⟨P, hP, _, _⟩
    obtain ⟨F, _, _, monotone, h1, h0⟩ := formula_of_protocol P True (f · = true) (f · = false)
      fun x y hx hy => by simp [hP x y hx hy]
    exact ⟨F, monotone trivial, funext fun x => by cases h : f x; exact h0 x h; exact h1 x h, by omega, by omega⟩

end Communication
