import Vrf.Math.Chains.Main
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
/-! # The width is the least number of chains -/
namespace Vrf.Math.Chains.Witness
open Finset

/-- A cover by m chains bounds the width by m. -/
theorem width_of_chains {α : Type} [LE α] {m : ℕ} (c : α → Fin m) (h : ∀ a b, c a = c b → a ≤ b ∨ b ≤ a) :
    WidthLe α m := fun A hA => by
  simpa using card_le_card_of_injOn (t := univ) c (fun _ _ => mem_univ _) fun a ha b hb e => by_contra fun n =>
    (h a b e).elim (hA ha hb n) (hA hb ha (Ne.symm n))

/-- A linear order has width at most 1. -/
theorem line (n : ℕ) : WidthLe (Fin n) 1 := width_of_chains (fun _ => 0) fun a b _ => le_total a b

/-- The square of a two-point order has width 2. -/
theorem square : WidthLe (Fin 2 × Fin 2) 2 ∧ ¬ WidthLe (Fin 2 × Fin 2) 1 :=
  ⟨width_of_chains Prod.fst (by decide), fun h => absurd (h {(0, 1), (1, 0)} (by
    rw [coe_pair]; exact (IsAntichain.singleton).insert (by simp +decide) (by simp +decide))) (by decide)⟩

/-- `greedy` fails with T earlier elements named: T + 1 elements that name all earlier ones need T + 1 colours. -/
theorem greedy_needs : ¬ ∃ c : Fin 3 → Fin 2, ∀ i, ∀ j ∈ univ.filter (· < i), c j ≠ c i := by decide
/-- Three colours serve them, and the premises of `greedy` hold at T = 3. -/
theorem greedy_meets : (∀ i : Fin 3, ∀ j ∈ univ.filter (· < i), j < i) ∧ (∀ i : Fin 3, (univ.filter (· < i)).card < 3) ∧
    ∃ c : Fin 3 → Fin 3, ∀ i, ∀ j ∈ univ.filter (· < i), c j ≠ c i := by decide
/-- Four points in a line have width 1, and need two chains of length at most 3, the number 1 + 4/3 of `short_chains`. -/
theorem short_meets : WidthLe (Fin 4) 1 ∧ 1 + Fintype.card (Fin 4) / 3 = 2 ∧
    ¬ ∃ c : Fin 4 → Fin 1, ∀ x, (univ.filter (c · = x)).card ≤ 3 := ⟨line 4, by decide, by decide⟩
end Vrf.Math.Chains.Witness
