import SumsOfProducts.Degrees.Chains
import SumsOfProducts.Degrees.Lowering
import Shared.LinearAlgebra.Growth

/-!
# The parameters (Lemma 14.1)

Think of `ℓ` as `log n`. Numbers of players and costs are polynomials in `ℓ`, while degrees and the size of the field
are powers of `2 ^ ℓ`. The exponents are not the paper's. Three degrees are written out where they occur: `2 ^ (8 ℓ)` is
the paper's `D₀`, `2 ^ (2 ℓ)` is its `N`, and `2 ^ (4 ℓ)` bounds its `e`.

The paper follows the falling degrees with a potential. Here they fall in steps: all degrees are brought down to one
value before any goes on to the next.
-/

noncomputable section

namespace SumsOfProducts.Blocks

open Degrees Filter Shared

/-- The number `λ` of bits in an element of the field. -/
def fieldBits (ℓ : ℕ) : ℕ := 9 * ℓ

/-- The number `L` of rounds in Lemma 13.4. -/
def rounds (ℓ : ℕ) : ℕ := 5 * ℓ

/-- The number `q` of players in the team that lowers the degrees of one factor. -/
def teamSize (ℓ : ℕ) : ℕ := 8 * ℓ * (2 * rounds ℓ * ℓ)

/-- The bound `g` on the number of players of a factor, who are a team for each level and one more. -/
def groupSize (ℓ : ℕ) : ℕ := 1 + ℓ * teamSize ℓ

/-- The degree to which a team lowers a factor. -/
def lowDegree (ℓ : ℕ) : ℕ := 2 * rounds ℓ * halfDegree (rounds ℓ) (2 * rounds ℓ)

/-- The degree `E` in the masks that one member of a team adds. -/
def maskDegree (ℓ : ℕ) : ℕ := 2 ^ rounds ℓ * groupSize ℓ * rounds ℓ

/-- The cost of the turn of one member. -/
def turnCost (ℓ : ℕ) : ℕ := fieldBits ℓ + (fieldBits ℓ + (groupSize ℓ + 1))

/-- The cost `c₁` of one factor. -/
def factorCost (ℓ : ℕ) : ℕ := groupSize ℓ * fieldBits ℓ + teamSize ℓ * turnCost ℓ

/-- The factor `γ` by which the vectors get longer at each level. -/
def stretch (ℓ : ℕ) : ℕ := fieldBits ℓ * (1 + teamSize ℓ * (links (rounds ℓ) * ((links (rounds ℓ) + 1) * 2)))

theorem maxLength_le {L V : ℕ} (hV : 0 < V) : maxLength L V ≤ (links L + 1) * 2 * V := by
  rw [maxLength, mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

/-- What is needed of `ℓ` and the length `V` of the vectors. -/
structure Fits (ℓ V : ℕ) : Prop where
  pos : 0 < ℓ
  length_pos : 0 < V
  length_le : V ≤ 2 ^ ℓ
  group_lt : groupSize ℓ < 2 ^ ℓ
  /-- The degree of the terms that a member takes over. -/
  taken_le : groupSize ℓ * (rounds ℓ * maxLength (rounds ℓ) V + 1) ≤ 2 ^ (2 * ℓ)
  low_le : lowDegree ℓ ≤ 2 ^ (6 * ℓ)
  masks_le : links (rounds ℓ) * (teamSize ℓ * maskDegree ℓ) ≤ 2 ^ (6 * ℓ)

theorem eventually_lt_two_pow {f : ℕ → ℕ} (hf : PolyBounded f) : ∀ᶠ ℓ in atTop, f ℓ < 2 ^ ℓ := by
  obtain ⟨c, bound⟩ := polyBounded_iff_eventually.1 hf
  filter_upwards [bound, (tendsto_pow_const_div_const_pow_of_one_lt c one_lt_two).eventually_lt_const one_pos]
    with ℓ bound small
  rw [div_lt_one (by positivity)] at small
  exact bound.trans_lt (mod_cast small)

/-- **Lemma 14.1.** -/
theorem eventually_fits : ∀ᶠ ℓ in atTop, ∀ V, 0 < V → V ≤ 2 ^ ℓ → Fits ℓ V := by
  have small : ∀ᶠ ℓ in atTop, groupSize ℓ + groupSize ℓ * (rounds ℓ * ((links (rounds ℓ) + 1) * 2) + 1) +
      4 * rounds ℓ ^ 2 * (rounds ℓ + 2) + links (rounds ℓ) * teamSize ℓ * groupSize ℓ * rounds ℓ < 2 ^ ℓ :=
    eventually_lt_two_pow (by simp only [groupSize, teamSize, links, phaseLength, rounds]; fun_prop)
  filter_upwards [small, eventually_gt_atTop 0] with ℓ small pos V V_pos short
  have six {a : ℕ} (h : a ≤ 2 ^ ℓ) : a * 2 ^ rounds ℓ ≤ 2 ^ (6 * ℓ) :=
    (Nat.mul_le_mul_right _ h).trans_eq (by rw [rounds]; ring)
  refine ⟨pos, V_pos, short, by omega, ?_, ?_, ?_⟩
  · calc _ ≤ groupSize ℓ * (rounds ℓ * ((links (rounds ℓ) + 1) * 2 * V) + V) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ (maxLength_le V_pos)) V_pos)
      _ = groupSize ℓ * (rounds ℓ * ((links (rounds ℓ) + 1) * 2) + 1) * V := by ring
      _ ≤ 2 ^ ℓ * 2 ^ ℓ := Nat.mul_le_mul (by omega) short
      _ = 2 ^ (2 * ℓ) := by ring
  · exact le_of_eq_of_le (by rw [lowDegree, halfDegree]; ring) (six (a := 4 * rounds ℓ ^ 2 * (rounds ℓ + 2)) (by omega))
  · exact le_of_eq_of_le (by rw [maskDegree]; ring)
      (six (a := links (rounds ℓ) * teamSize ℓ * groupSize ℓ * rounds ℓ) (by omega))

/-- A team is large enough. `Enough j deg` stands for "`j` members can lower the degrees `deg` to `lowDegree ℓ`". Each
member halves the number of high degrees, so `ℓ` members lower all degrees by one step, and `2 L` steps halve them. -/
theorem team_suffices {P : Type} [DecidableEq P] {ℓ : ℕ} {G : Finset P} (pos : 0 < ℓ) (few : G.card < 2 ^ ℓ)
    (Enough : ℕ → (P → ℕ) → Prop) (anti : ∀ j deg deg', Enough j deg' → (∀ v ∈ G, deg v ≤ deg' v) → Enough j deg)
    (done : Enough 0 fun _ => lowDegree ℓ)
    (turn : ∀ j, ∀ x > 0, ∀ high ⊆ G,
      (∀ T ∈ minorities high, Enough j (degrees (rounds ℓ) (halfDegree (rounds ℓ) x) T)) →
      Enough (j + 1) (degrees (rounds ℓ) (halfDegree (rounds ℓ) x) high)) :
    Enough (teamSize ℓ) fun _ => 2 ^ (8 * ℓ) := by
  have hL : 0 < rounds ℓ := by unfold rounds; omega
  unfold lowDegree at done
  unfold teamSize
  generalize rounds ℓ = L at *
  have step (j x : ℕ) (hx : 0 < x) (h : Enough j fun _ => 2 * L * halfDegree L x) (r : ℕ) :
      ∀ high ⊆ G, high.card < 2 ^ r → Enough (j + r) (degrees L (halfDegree L x) high) := by
    induction r with
    | zero =>
      intro high _ none
      obtain rfl : high = ∅ := Finset.card_eq_zero.1 (by omega)
      exact anti _ _ _ h fun v _ => by simp [degrees]
    | succ r ih =>
      refine fun high hG count => turn (j + r) x hx high hG fun T hT => ?_
      obtain ⟨subset, half⟩ := mem_minorities.1 hT
      exact ih T (subset.trans hG) (by omega)
  have steps (j y : ℕ) (hy : 0 < y) (h : Enough j fun _ => 2 * L * halfDegree L (2 * L * y)) (t : ℕ) :
      Enough (j + t * ℓ) fun _ => 2 * L * halfDegree L ((2 * L + t) * y) := by
    induction t with
    | zero => simpa only [Nat.zero_mul, Nat.add_zero] using h
    | succ t ih =>
      rw [Nat.succ_mul t ℓ, ← add_assoc j]
      refine anti _ _ _ (step _ _ (by positivity) ih ℓ G (Finset.Subset.refl G) few) fun v hv => ?_
      rw [degrees, ite_eq_left hv]
      exact (Nat.le_add_right _ (halfDegree L (t * y))).trans_eq (by simp only [halfDegree]; ring)
  have halvings (a : ℕ) : Enough (a * (2 * L * ℓ)) fun _ => 2 * L * halfDegree L (2 * L * 2 ^ a) := by
    induction a with
    | zero => simpa only [Nat.zero_mul, pow_zero, mul_one] using done
    | succ a ih =>
      rw [Nat.succ_mul a, show 2 * L * 2 ^ (a + 1) = (2 * L + 2 * L) * 2 ^ a by ring]
      exact steps _ _ (Nat.two_pow_pos a) ih (2 * L)
  refine anti _ _ _ (halvings (8 * ℓ)) fun _ _ => ?_
  exact (Nat.le_mul_of_pos_left _ (show 0 < 4 * L ^ 2 * (L + 2) * 2 ^ L by positivity)).trans_eq
    (by rw [halfDegree]; ring)

end SumsOfProducts.Blocks
