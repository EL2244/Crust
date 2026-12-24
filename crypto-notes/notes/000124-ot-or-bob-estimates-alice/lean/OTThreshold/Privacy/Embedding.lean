import Shared.Complexity.Math.F2
import OTThreshold.Definitions.Tasks

/-! # A function of both inputs contains AND or XOR on neighboring inputs (Section 15.4) -/

namespace OTThreshold.Privacy
open Complexity Cryptography

variable {ℓ : ℕ} {φ : Str ℓ → Str ℓ → F2}

/-- Up to negating the output, `ψ` is the restriction of `φ` to two neighboring inputs of each party. -/
def Embeds (ψ : F2 → F2 → F2) (φ : Str ℓ → Str ℓ → F2) : Prop :=
  ∃ (ix iy : F2 → Str ℓ) (s : F2), (∀ x x', x ≠ x' → Neighbors (ix x) (ix x')) ∧
    (∀ y y', y ≠ y' → Neighbors (iy y) (iy y')) ∧ ∀ x y, φ (ix x) (iy y) + s = ψ x y

theorem neighbors_iff {x x' : Str ℓ} : Neighbors x x' ↔ ∃! i, x i ≠ x' i := (Fintype.existsUnique_iff_card_one _).symm

/-- Any two strings are joined by a path of neighbors. -/
theorem eq_of_neighbors {f : Str ℓ → F2} (h : ∀ x x', Neighbors x x' → f x = f x') (x x' : Str ℓ) : f x = f x' := by
  suffices path : ∀ s : Finset (Fin ℓ), f (s.piecewise x x') = f x' by simpa using path .univ
  intro s
  induction s using Finset.induction with
  | empty => simp
  | insert i s _ ih =>
    rw [Finset.piecewise_insert, ← ih]
    by_cases same : x i = s.piecewise x x' i
    · rw [same, Function.update_eq_self]
    · exact h _ _ <| neighbors_iff.2
        ⟨i, by simpa using same, fun j differ => by_contra fun ne => differ (Function.update_of_ne ne _ _)⟩

theorem exists_neighbors {f : Str ℓ → F2} {x x' : Str ℓ} (h : f x ≠ f x') : ∃ x x', Neighbors x x' ∧ f x ≠ f x' := by
  by_contra! all
  exact h (eq_of_neighbors all x x')

theorem neighbors_ite {x x' : Str ℓ} (h : Neighbors x x') (c a b : F2) (ne : a ≠ b) :
    Neighbors (if a = c then x else x') (if b = c then x else x') := by
  have one : b = c ↔ ¬a = c := by clear h; revert ne; revert a b c; decide
  by_cases first : a = c
  · simpa [one, first]
  · simpa [one, first, Neighbors, hammingDist_comm x'] using h

/-- A restriction with an odd number of ones is AND. If there is none, then changing one party's input changes the value in
the same way whatever the other input is, which gives XOR. -/
theorem embeds_and_or_xor (h : DependsOnBoth φ) : Embeds (· * ·) φ ∨ Embeds (· + ·) φ := by
  by_cases even : ∀ x x' y y', Neighbors x x' → Neighbors y y' → φ x y + φ x' y = φ x y' + φ x' y'
  · obtain ⟨⟨_, _, y₀, hx⟩, x₀, _, _, hy⟩ := h
    obtain ⟨x, x', nx, hx⟩ := exists_neighbors (f := (φ · y₀)) hx
    obtain ⟨y, y', ny, hy⟩ := exists_neighbors (f := φ x₀) hy
    have transpose : ∀ a b c d : F2, a + b = c + d → a + c = b + d := by decide
    have row := eq_of_neighbors (f := fun y => φ x y + φ x' y) (fun _ _ => even _ _ _ _ nx) y y₀
    have column := eq_of_neighbors (f := fun x => φ x y + φ x y') (fun _ _ n => transpose _ _ _ _ (even _ _ _ _ n ny)) x x₀
    have table : ∀ p q r s : F2, p + q = 1 → p + r = 1 → p + q = r + s → ∀ a b : F2,
        (if b = 0 then if a = 0 then p else q else if a = 0 then r else s) + p = a + b := by decide
    refine .inr ⟨_, _, φ x y, neighbors_ite nx 0, neighbors_ite ny 0, fun a b => .trans ?_
      (table _ _ _ _ (row.trans (F2.add_eq_one_iff.2 hx)) (column.trans (F2.add_eq_one_iff.2 hy)) (even _ _ _ _ nx ny) a b)⟩
    split_ifs <;> rfl
  · push Not at even
    obtain ⟨x, x', y, y', nx, ny, odd⟩ := even
    have table : ∀ p q r s : F2, p + q ≠ r + s → ∃ i j out : F2, ∀ a b : F2,
        (if b = j then if a = i then p else q else if a = i then r else s) + out = a * b := by decide
    obtain ⟨i, j, out, table⟩ := table _ _ _ _ odd
    refine .inl ⟨_, _, out, neighbors_ite nx i, neighbors_ite ny j, fun a b => .trans ?_ (table a b)⟩
    split_ifs <;> rfl

theorem embeds_xor : Embeds (· + ·) XOR :=
  have neighbors (a b : F2) (ne : a ≠ b) : Neighbors (ℓ := 1) (fun _ => a) fun _ => b :=
    neighbors_iff.2 ⟨0, ne, fun _ _ => Subsingleton.elim _ _⟩
  ⟨_, _, 0, neighbors, neighbors, fun _ _ => add_zero _⟩

end OTThreshold.Privacy
