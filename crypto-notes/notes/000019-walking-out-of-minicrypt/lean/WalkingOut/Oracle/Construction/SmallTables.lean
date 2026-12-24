import WalkingOut.Oracle.Construction.Joined
import Shared.Complexity.Math.Counting

/-!
# Eve's advice is short (Section 10.5)

Eve has a restriction and the small tables wired in. These can be written down in polynomially many bits.
-/

noncomputable section
namespace WalkingOut.Oracle
open Complexity Cryptography Finset Forest
open scoped Classical

namespace Forest
variable (W : Forest)

/-- A set of at most `B` cells, with their values and those of the cells outside the random part. -/
abbrev Advice (B : ℕ) : Type := {p : Finset W.Cell × W.Config // #p.1 ≤ B ∧ ∃ x, p.2 = patch p.1 x W.blank}

/-- The cells outside the random part. -/
def smallTables : Finset W.Cell := {c | ¬W.Unfixed (W.parent c)}

/-- To give the advice, name the set and two values for each fixed cell. -/
theorem card_advice_le {V : ℕ} (pos : 0 < V) (values : ∀ c, Nat.card (W.Value c) ≤ V) (B : ℕ) :
    Nat.card (W.Advice B) ≤ (Fintype.card W.Cell + 1) ^ B * (V ^ 2) ^ (B + #W.smallTables) := by
  let Values (U : Finset W.Cell) : Type := ∀ c : ↥(U ∪ W.smallTables), Bool → W.Value c
  let write (p : W.Advice B) : Σ U : {U : Finset W.Cell // #U ≤ B}, Values U :=
    ⟨⟨p.1.1, p.2.1⟩, fun c b => p.1.2 (c, b)⟩
  have readable : write.Injective := by
    rintro ⟨⟨U, y⟩, _, x, (rfl : y = patch U x W.blank)⟩ ⟨⟨U', y'⟩, _, x', (rfl : y' = patch U' x' W.blank)⟩ same
    obtain ⟨⟨⟩, same⟩ := Sigma.mk.inj same
    refine Subtype.ext (Prod.ext rfl (mix_congr (fun (c, b) fixed => ?_) _))
    simpa only [patch_fix fixed] using congrFun₂ same.eq ⟨c, by simpa [smallTables, Fixed] using fixed⟩ b
  have given_set (U : Finset W.Cell) (few : #U ≤ B) : Nat.card (Values U) ≤ (V ^ 2) ^ (B + #W.smallTables) := by
    refine Nat.card_pi.trans_le ((prod_le_pow_card _ _ (V ^ 2) fun c _ => ?_).trans ?_)
    · simpa [Nat.card_fun] using Nat.pow_le_pow_left (values c) 2
    · exact Nat.pow_le_pow_right (by positivity) (by grw [card_univ, Fintype.card_coe, card_union_le, few])
  have sets : Fintype.card {U : Finset W.Cell // #U ≤ B} ≤ (Fintype.card W.Cell + 1) ^ B := by
    simpa [Fintype.card_subtype] using card_filter_powerset_card_le (univ : Finset W.Cell) B
  grw [Nat.card_le_card_of_injective write readable, Nat.card_sigma, ← sets]
  exact sum_le_card_nsmul _ _ _ fun U _ => given_set U.1 U.2

end Forest

namespace Shape
variable (P : Shape)

theorem card_cell_le : Fintype.card P.forest.Cell ≤ 2 ^ (8 * P.w) := by
  have := P.le_w
  have := P.s_eq
  have clocks : P.T ≤ 2 ^ P.T := Nat.lt_two_pow_self.le
  have roots : P.R + 2 ≤ 2 ^ P.s := le_trans (by omega) Nat.lt_two_pow_self.le
  calc Fintype.card P.forest.Cell = P.T * ((P.R + 2 + 2 ^ P.s) * (2 * 2 ^ P.κ)) := by simp
    _ ≤ 2 ^ P.T * ((2 ^ P.s + 2 ^ P.s) * (2 * 2 ^ P.κ)) := by gcongr
    _ = 2 ^ (P.T + P.s + P.κ + 2) := by ring
    _ ≤ 2 ^ (8 * P.w) := Nat.pow_le_pow_right two_pos (by omega)

theorem card_value_le (c : P.forest.Cell) : Nat.card (P.forest.Value c) ≤ 2 ^ (8 * P.w) :=
  calc Nat.card (P.forest.Value c) = 2 ^ (4 * P.w + P.α) := by simp [pow_add]
    _ ≤ 2 ^ (8 * P.w) := Nat.pow_le_pow_right two_pos (by have := P.le_w; omega)

end Shape

namespace Forests
variable (F : Forests) (n Θ : ℕ)

theorem two_pow_le_of_visible (ℓ : F.visible n) : 2 ^ (8 * (F.shape ℓ).w) ≤ 2 ^ (2 * n) :=
  Nat.pow_le_pow_right two_pos (by linarith [mem_visible.1 ℓ.2, (F.shape ℓ).s_eq])

theorem card_cell_lt : Fintype.card (F.joined n Θ).Cell < 2 ^ (3 * n + 1) :=
  calc Fintype.card (F.joined n Θ).Cell ≤ Fintype.card (F.visible n) * 2 ^ (2 * n) :=
        Fintype.card_sigma.trans_le <| sum_le_card_nsmul _ _ _ fun ℓ _ =>
          (F.shape ℓ.1).card_cell_le.trans (F.two_pow_le_of_visible n ℓ)
    _ < 2 ^ (n + 1) * 2 ^ (2 * n) := by gcongr; exact (F.card_visible_le n).trans_lt Nat.lt_two_pow_self
    _ = 2 ^ (3 * n + 1) := by ring

/-- Each small table has at most `Θ⁸` cells. -/
theorem card_smallTables_le : #(F.joined n Θ).smallTables ≤ (n + 1) * Θ ^ 8 := by
  let small : Finset (F.visible n) := {ℓ | 2 ^ (F.shape ℓ.1).w < Θ}
  calc #(F.joined n Θ).smallTables ≤ #(small.sigma fun ℓ => (univ : Finset (F.shape ℓ).forest.Cell)) :=
        card_le_card fun c => by simp [smallTables, small]
    _ ≤ #small * Θ ^ 8 := (card_sigma ..).trans_le <| sum_le_card_nsmul _ _ _ fun ℓ mem =>
        (F.shape ℓ.1).card_cell_le.trans (by rw [pow_mul']; exact Nat.pow_le_pow_left ((mem_filter_univ ℓ).1 mem).le 8)
    _ ≤ (n + 1) * Θ ^ 8 := by grw [card_le_univ, card_visible_le]

/-- **A restriction of at most `B` cells, together with the small tables, takes polynomially many bits.** -/
theorem count_restrictions (B : ℕ) : Nat.card ((F.joined n Θ).Advice B) ≤ 2 ^ (7 * (n + 1) ^ 2 * (B + Θ ^ 8)) :=
  calc _ ≤ (Fintype.card (F.joined n Θ).Cell + 1) ^ B * ((2 ^ (2 * n)) ^ 2) ^ (B + #(F.joined n Θ).smallTables) :=
        card_advice_le (F.joined n Θ) (by positivity)
          (fun c => ((F.shape c.1).card_value_le c.2).trans (F.two_pow_le_of_visible n c.1)) B
    _ ≤ (2 ^ (3 * n + 1)) ^ B * ((2 ^ (2 * n)) ^ 2) ^ (B + (n + 1) * Θ ^ 8) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (F.card_cell_lt n Θ) B)
          (Nat.pow_le_pow_right (by positivity) (Nat.add_le_add_left (F.card_smallTables_le n Θ) B))
    _ ≤ 2 ^ (7 * (n + 1) ^ 2 * (B + Θ ^ 8)) := by
        simp only [← pow_mul, ← pow_add]
        exact Nat.pow_le_pow_right two_pos (by ring_nf; omega)

end Forests
end WalkingOut.Oracle
