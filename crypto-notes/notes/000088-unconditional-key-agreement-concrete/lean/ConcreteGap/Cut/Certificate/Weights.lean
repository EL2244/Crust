import ConcreteGap.Cut.Certificate.Blocks
import ConcreteGap.Cut.Certificate.Bounds
import ConcreteGap.Cut.Rule.Coarse

/-!
# The stored weights are lower bounds

A grid stands for a lattice, and its filters, weights and probabilities of types are at most those of the lattice.
-/

noncomputable section
namespace ConcreteGap.Certificate
open Messages Real Finset
open ENNReal (ofReal)
open scoped ENNReal

theorem shiftRight_le {a k : ℕ} {x : ℝ≥0∞} (le : a ≤ 2 ^ k * x) : (a >>> k : ℕ) ≤ x := by
  rw [Nat.shiftRight_eq_div_pow, ← ENNReal.mul_le_mul_iff_right (a := 2 ^ k) (by simp) (by simp)]
  exact le_trans (by exact_mod_cast Nat.mul_div_le a (2 ^ k)) le

/-- A sum over a ray of integers is part of the whole sum. -/
theorem tsum_ray_le (start : ℤ) (f : ℤ → ℝ≥0∞) : ∑' t : ℕ, f (start + t) ≤ ∑' k, f k :=
  ENNReal.tsum_comp_le_tsum_of_injective (f := fun t : ℕ => start + t) (fun s t same => by beta_reduce at same; omega) f

namespace Grid
variable (G : Grid)

/-- The lattice that the grid stands for. -/
def lattice : Lattice := { b₁ := G.b₁, b₂ := G.b₂, σ := G.σ, h := G.h, keep := G.keep, N := G.N }

/-- The parameters of the field are in range, the formats fit together, and both lattices are fine enough. -/
abbrev Valid : Prop :=
  (0 < G.b₂ ∧ 2 * G.b₂ < 1 ∧ 0 < G.b₁ ∧ G.b₁ < 1 + G.b₂ ∧ 0 < G.σ ∧ 2 * G.b₂ ≤ G.b₁) ∧
    (G.scale ≤ G.room + 1 ∧ G.tapScale ≤ G.room + 1 ∧ G.bits < G.room ∧ G.margin ≤ G.columns) ∧
    FineEnough G.keep G.h (1 / G.σ ^ 2 + G.precision)⁻¹ ∧ FineEnough G.keep G.step (G.vFilter / 2)

theorem cast_vEdge : (G.vEdge : ℝ) = G.lattice.vEdge := by unfold vEdge; push_cast; rfl
theorem cast_vDiff : (G.vDiff : ℝ) = G.lattice.vDiff := by unfold vDiff; push_cast [cast_vEdge]; rfl
theorem cast_vMean : (G.vMean : ℝ) = G.lattice.vMean := by unfold vMean; push_cast [cast_vDiff]; rfl
theorem cast_precision : (G.precision : ℝ) = G.lattice.precision := by
  unfold precision; push_cast [cast_vEdge, cast_vMean]; rfl
theorem cast_μ : (G.μ : ℝ) = G.lattice.μ := by unfold μ; push_cast; rfl
theorem cast_step : (G.step : ℝ) = G.lattice.step := by unfold step; push_cast [cast_μ]; rfl
theorem cast_vFilter : (G.vFilter : ℝ) = G.lattice.vFilter := by unfold vFilter; push_cast [cast_vMean]; rfl
theorem cast_δ : (G.δ : ℝ) = G.lattice.δ := by unfold δ; push_cast [cast_vDiff]; rfl
theorem cast_point (i : ℤ) : (G.point i : ℝ) = G.lattice.point i := by unfold point; push_cast; rfl

namespace Valid
variable {G} (valid : G.Valid)
include valid

theorem scale_fits : G.scale ≤ G.room + 1 := valid.2.1.1
theorem tapScale_fits : G.tapScale ≤ G.room + 1 := valid.2.1.2.1
theorem wide : G.bits < G.room := valid.2.1.2.2.1
theorem margin_le : G.margin ≤ G.columns := valid.2.1.2.2.2

/-- A valid grid stands for a lattice that is fine enough. -/
theorem fine : G.lattice.BothFine := by
  obtain ⟨⟨b₂, half, b₁, below, σ, -⟩, -, fine, coarse⟩ := valid
  have half : 2 * (G.b₂ : ℝ) < 1 := by exact_mod_cast half
  refine ⟨⟨⟨Rat.cast_pos.2 b₂, show (G.b₂ : ℝ) < _ by linarith, Rat.cast_pos.2 b₁,
    show (G.b₁ : ℝ) < 1 + G.b₂ by exact_mod_cast below, Rat.cast_pos.2 σ⟩, Rat.cast_pos.2 fine.1,
    Rat.cast_nonneg.2 fine.2.2.1, ?_⟩, ?_⟩
  · have := fine.resolves
    push_cast [cast_precision] at this
    exact this
  · have := coarse.resolves
    push_cast [cast_step, cast_vFilter] at this
    exact this

theorem filter_le (i k : ℤ) : G.filter i k ≤ 2 ^ G.tapScale * G.lattice.filter i k := by
  have step := valid.fine.step_pos
  have peak := peak_le (v := G.vFilter) (G.cast_vFilter ▸ valid.fine.vFilter_pos)
  refine (scaledExp_le _ (le_exponent _) (by rw [Rat.cast_mul, cast_step]; exact mul_le_mul_of_nonneg_left peak step.le)
    (d := G.lattice.step * (√(2 * π * G.vFilter))⁻¹) (by positivity)).trans_eq ?_
  rw [Lattice.filter, ← ENNReal.ofReal_mul step.le, bell_eq, neg_div]
  push_cast [cast_point, cast_step, cast_vFilter]
  exact congrArg (_ * ofReal ·) (by ring)

/-- In the exponent of a weight, the two positive terms are rounded up and the negative one down. -/
theorem le_weight_exponent (i row : ℕ) :
    letI unit := G.h ^ 2 / (4 * G.vDiff)
    letI z₀ := G.point (row - G.rows)
    (((G.point i ^ 2 - G.b₁ * G.point i * z₀ + G.b₂ * z₀ ^ 2) / (4 * G.vDiff) : ℚ) : ℝ) * 2 ^ 54 ≤
      (exponent (G.b₁ / 2 * unit) * (i + G.rows - row + (row - (i + G.rows))) ^ 2 +
        exponent ((1 - G.b₁ / 2) / 4 * unit) * (2 * i + 1) ^ 2 -
        ((G.b₁ / 2 - G.b₂) * z₀ ^ 2 / (4 * G.vDiff) * 2 ^ 54).floor.toNat : ℕ) := by
  have diff : 0 < G.vDiff := (Rat.cast_pos (K := ℝ)).1 (G.cast_vDiff ▸ valid.fine.vDiff_pos)
  have b : 2 * G.b₂ ≤ G.b₁ := valid.1.2.2.2.2.2
  have distance (a b : ℕ) : ((a - b + (b - a) : ℕ) : ℚ) ^ 2 = (a - b) ^ 2 := by
    obtain le | le := le_total a b <;> rw [Nat.sub_eq_zero_of_le le] <;> push_cast [Nat.cast_sub le] <;> ring
  refine le_of_eq_of_le (congrArg (fun x : ℚ => (x : ℝ) * 2 ^ 54) ?_)
    (le_exponents _ _ _ _ (div_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (by linarith)))
  rw [Nat.cast_pow, distance, point, point]
  push_cast
  ring

theorem weight_le (i row : ℕ) : G.weight i row ≤ 2 ^ G.scale * G.lattice.weight i (row - G.rows) := by
  have h : (0 : ℝ) < G.h := valid.fine.h_pos
  have peak := peak_le (v := 2 * G.b₂ * G.vDiff)
    (by push_cast [cast_vDiff]; exact mul_pos (mul_pos two_pos valid.fine.b₂_pos) valid.fine.vDiff_pos)
  simp only [weight, Nat.add_eq, Nat.sub_eq, Nat.mul_eq, Nat.pow_eq]
  refine (scaledExp_le _ (valid.le_weight_exponent i row) (by rw [Rat.cast_mul]; exact mul_le_mul_of_nonneg_left peak h.le)
    (d := G.h * (√(2 * π * (2 * G.b₂ * G.vDiff : ℚ)))⁻¹) (by positivity)).trans_eq ?_
  push_cast [cast_point, cast_vDiff]
  rw [show 2 * π * (2 * G.b₂ * G.lattice.vDiff) = 4 * π * G.b₂ * G.lattice.vDiff by ring, mul_assoc (G.h : ℝ),
    inv_mul_eq_div]
  rfl

theorem vertexWeight_le (i : ℤ) : G.vertexWeight i ≤ 2 ^ G.tapScale * G.lattice.vertexWeight i := by
  have μ := valid.fine.μ_pos
  refine (scaledExp_le _ (le_exponent _) le_rfl (by push_cast [cast_μ]; positivity)).trans_eq ?_
  push_cast [cast_point, cast_μ, cast_δ]
  rfl

theorem chances_le (i : ℤ) (d : ℕ) :
    (nth 0 G.chances d : ℕ) ≤ 2 ^ 64 * typeChance G.h G.σ (i - G.typeReach + d) (G.lattice.point i) := by
  have h : (0 : ℝ) < G.h := valid.fine.h_pos
  have σ : (0 : ℝ) < G.σ := valid.fine.σ_pos
  rw [chances, nth_tabulate]
  split
  · refine cast_le_ofReal (le_max_of_le_left ((chanceBetween_le ?_).trans_eq ?_))
    · push_cast
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) h.le) σ.le
    · rw [← cast_point, point]
      congr 3 <;> push_cast <;> ring
  · exact Nat.cast_zero.trans_le bot_le

end Valid
end Grid

namespace Weights

/-- The grid is valid, and the stored tables are its tables. -/
structure Checked (G : Weights) : Prop where
  valid : G.Valid
  chances : Tabulates G.storedChances fun _ => G.chances
  toFine : Tabulates G.storedToFine G.toFine
  toCoarse : Tabulates G.storedToCoarse G.toCoarse

/-- The table bounds the weights of the neighbors from below, if the share `share i` of the fine point `i` is counted. -/
def BoundsNeighbors (G : Weights) (table : Table) (share : ℕ → ℝ≥0∞) : Prop := ∀ row c : ℕ,
  nth 0 (nth [] table row) c < 2 ^ (G.bits + G.room) ∧ (nth 0 (nth [] table row) c : ℕ) ≤
    2 ^ G.tapScale * (2 ^ G.scale * ∑' i : ℕ, G.lattice.filter i (c - G.margin) * (G.lattice.weight i (row - G.rows) * share i))

/-- What holds for every value of `f`, and for a missing row, holds for every row of the table. -/
theorem _root_.ConcreteGap.Certificate.Tabulates.elim {table : Table} {f : ℕ → List ℕ} (stored : Tabulates table f) (i : ℕ)
    (P : List ℕ → Prop) (value : P (f i)) (missing : P []) : P (nth [] table i) := by
  rcases stored i with same | same <;> rwa [same]

namespace Checked
variable {G : Weights} (checked : G.Checked)
include checked

theorem toFine_areTaps (j : ℕ) :
    G.AreTaps (nth [] G.storedToFine j) fun t => G.lattice.filter j ((G.firstColumn j + t : ℕ) - G.margin) :=
  checked.toFine.elim j (G.AreTaps · _) (Format.areTaps_safe fun _ => checked.valid.filter_le _ _) .nil

theorem toCoarse_areTaps (c : ℕ) :
    G.AreTaps (nth [] G.storedToCoarse c) fun t => G.lattice.filter (G.firstRow c + t : ℕ) (c - G.margin) :=
  checked.toCoarse.elim c (G.AreTaps · _) (Format.areTaps_safe fun _ => checked.valid.filter_le _ _) .nil

theorem chance_le (i : ℤ) (d : ℕ) :
    (nth 0 (nth [] G.storedChances 0) d : ℕ) ≤ 2 ^ 64 * typeChance G.h G.σ (i - G.typeReach + d) (G.lattice.point i) :=
  checked.chances.elim 0 (fun l => ((nth 0 l d : ℕ) : ℝ≥0∞) ≤ _) (checked.valid.chances_le i d) (by simp)

theorem pinnedChance_le (i : ℕ) : G.pinnedChance i ≤ 2 ^ 64 * G.lattice.pinned i := by
  refine le_trans ?_ (mul_le_mul' le_rfl (tsum_ray_le (i - G.typeReach + (G.N + G.typeReach - i : ℕ)) _))
  rw [pinnedChance, total_eq, Nat.cast_sum, ← ENNReal.tsum_mul_left]
  refine (ENNReal.sum_le_tsum _).trans (ENNReal.tsum_le_tsum fun t => ?_)
  beta_reduce
  rw [nth_drop, ite_eq_left (show (G.lattice.N : ℤ) ≤ _ by change (G.N : ℤ) ≤ _; omega), mul_one, add_assoc]
  exact checked.chance_le i _

/-- Lower bounds for the shares give lower bounds for the weights of the neighbors. -/
theorem boundsNeighbors {table : Table} {share : ℕ → ℕ} {real : ℕ → ℝ≥0∞} (stored : Tabulates table (G.neighborWeights share))
    (le : ∀ i, share i ≤ 2 ^ 64 * real i) : G.BoundsNeighbors table real := by
  intro row c
  obtain value | missing := stored row
  case inr => simp [missing]
  simp only [value, neighborWeights, nth_tabulate]
  split
  case isFalse => simp
  generalize defined : tabulate (α := ℕ) (_ * 3 / 2) _ = fine
  have each (i : ℕ) : nth 0 fine i < 2 ^ G.bits ∧
      (nth 0 fine i : ℕ) ≤ 2 ^ G.scale * (G.lattice.weight i (row - G.rows) * real i) := by
    rw [← defined, nth_tabulate]
    split
    · refine ⟨Nat.mod_lt _ (Nat.two_pow_pos _), (Nat.cast_le.2 (Nat.mod_le _ _)).trans (shiftRight_le ?_)⟩
      rw [Nat.mul_eq, Nat.cast_mul]
      exact (mul_le_mul' (le i) (checked.valid.weight_le _ _)).trans_eq (by ring)
    · simp
  have taps := checked.toCoarse_areTaps c
  simp only [dot_eq, nth_drop, Nat.cast_sum, Nat.cast_mul]
  constructor
  · refine (sum_le_sum fun t _ => Nat.mul_le_mul_left _ (Nat.le_sub_one_of_lt (each _).1)).trans_lt ?_
    rw [← sum_mul, add_comm G.bits, pow_add]
    exact Nat.mul_lt_mul_of_le_of_lt taps.small (Nat.sub_lt (Nat.two_pow_pos _) one_pos) (Nat.two_pow_pos _)
  · exact (taps.sum_le _ fun t => (each _).2).trans <| mul_le_mul' le_rfl <| mul_le_mul' le_rfl <|
      ENNReal.tsum_comp_le_tsum_of_injective (add_right_injective _)
        fun i : ℕ => G.lattice.filter i (c - G.margin) * (G.lattice.weight i (row - G.rows) * real i)

/-- The block of the types is a safe multiplier, and a lower bound for their law. -/
theorem types_spec (i : ℤ) (place : ℤ → ℤ) : Modest G.width G.room (G.types i place) ∧
    Below G.width (G.types i place) (fun τ k => k = place τ) fun g =>
      2 ^ G.tapScale * (G.lattice.vertexWeight i * ((G.lattice.types (G.lattice.point i)).restrict (Free G.N)).sum g) := by
  simp only [types, add_sub_right_comm i]
  generalize defined : G.safe _ = taps
  have are : G.AreTaps taps fun d => if Free G.N (i - G.typeReach + d) ∧ 0 ≤ place (i - G.typeReach + d) then
      G.lattice.vertexWeight i * typeChance G.h G.σ (i - G.typeReach + d) (G.lattice.point i) else 0 := by
    rw [← defined]
    refine Format.areTaps_safe fun d => ?_
    simp only [Free, and_assoc]
    split
    · refine shiftRight_le ?_
      rw [Nat.cast_mul]
      exact (mul_le_mul' (checked.chance_le i d) (checked.valid.vertexWeight_le i)).trans_eq (by ring)
    · simp
  generalize defined : tabulate _ (fun d : ℕ => 1 <<< (G.width * (place (i - G.typeReach + d)).toNat)) = units
  have unit (d k : ℕ) : slot G.width (nth 0 units d) k ≤ if (place (i - G.typeReach + d)).toNat = k then 1 else 0 := by
    rw [← defined, nth_tabulate, ← slot_single G.one_lt_base]
    split <;> simp
  obtain ⟨-, slots⟩ := Light.linear (b := 1) (z := nth 0 units) (w := G.width)
    (fun d k => (unit d k).trans_lt (by split <;> decide)) are.small (by unfold Format.width; omega)
  rw [dot_eq]
  refine ⟨fun n => le_trans ?_ are.small, fun f g le => ?_⟩
  · simp only [slots]
    rw [sum_comm]
    refine sum_le_sum fun d _ => ?_
    rw [← mul_sum]
    refine (Nat.mul_le_mul_left _ ((sum_le_sum fun k _ => unit d k).trans ?_)).trans_eq (mul_one _)
    rw [sum_ite_eq]
    split <;> decide
  · rw [digits_linear slots]
    refine (are.sum_le 1 (v := fun d => f (place (i - G.typeReach + d)).toNat) fun d => ?_).trans (mul_le_mul' le_rfl ?_)
    · rw [← Nat.cast_one, ← digits_single G.one_lt_base]
      exact ENNReal.tsum_le_tsum fun k => mul_le_mul' (Nat.cast_le.2 (slot_single G.one_lt_base _ k ▸ unit d k)) le_rfl
    · rw [one_mul, Weighting.sum_restrict, Weighting.sum_of, ← ENNReal.tsum_mul_left]
      refine le_trans (ENNReal.tsum_le_tsum fun d => ?_) (tsum_ray_le (i - G.typeReach) _)
      split
      · next used =>
        rw [ite_eq_left used.1, mul_assoc]
        exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (le _ _ (Int.toNat_of_nonneg used.2)))
      · simp

end Checked
end Weights
end ConcreteGap.Certificate
