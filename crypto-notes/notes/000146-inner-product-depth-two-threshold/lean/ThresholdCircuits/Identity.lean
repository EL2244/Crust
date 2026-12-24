import ThresholdCircuits.Statements
import ThresholdCircuits.Identity.Rank
import ThresholdCircuits.Identity.Strings
import ThresholdCircuits.Identity.WireMatrix

/-!
# An identity for two crossing wires

The strings on the two wires are encoded by integer partitions of sizes `m₁` and `m₂`. Put `m = 2 (m₁ + m₂)`. The
crossing is a sum of tensors `Ψ₀, …, Ψₘ`, where `Ψⱼ` has rank about `p(j)` across `ad | bc` and about `p(m - j)` across
`ab | cd`. Since `log p(j)` is about `κ √j`, the squares of the two logarithms always add up to about
`κ² m = 2 (n₁² + n₂²)`.

The proof has the three steps of the paper: the value at `y = 1`, one rank, and a symmetry that gives the other rank.
Where the paper takes minors of an infinite matrix, we take coefficients of a product (`Identity/Product.lean`). The
estimate for `p(j)`, which the paper cites, is proved in `Identity/Partitions/`.
-/

noncomputable section

namespace ThresholdCircuits

namespace Identity

open Finset
open scoped Kronecker Matrix

variable (m₁ m₂ : ℕ)

/-- The monomial of four partitions, one at each point. -/
def encode (a : m₁.Partition) (b : m₂.Partition) (c : m₁.Partition) (d : m₂.Partition) : Monomial (m₁ + m₂) :=
  rows _ 0 a + columns _ 2 c + (rows _ 1 b + columns _ 3 d)

theorem degree_encode (a b c d) : (encode m₁ m₂ a b c d).degree = 2 * (m₁ + m₂) := by
  simp only [encode, map_add, degree_monomialOf, card_diagram (Nat.le_add_right m₁ m₂),
    card_diagram (Nat.le_add_left m₂ m₁)]
  omega

/-- The coefficient of `y ^ j` times this monomial in the generating polynomial. -/
def Φ (j : ℕ) (a : m₁.Partition) (b : m₂.Partition) (c : m₁.Partition) (d : m₂.Partition) : ℤ :=
  ((generating _ true id).coeff (encode m₁ m₂ a b c d)).coeff j

/-- The tensor `Φⱼ` after a change of basis at `a` and another at `b`. -/
def Ψ (j : ℕ) (a : m₁.Partition) (b : m₂.Partition) (c : m₁.Partition) (d : m₂.Partition) : ℤ :=
  ∑ u, (wireMatrix (m₁ + m₂) m₁ 0 2)⁻¹ a u * ∑ v, (wireMatrix (m₁ + m₂) m₂ 1 3)⁻¹ b v * Φ m₁ m₂ j u v c d

/-- **Step 1.** The `Ψⱼ` add up to the crossing. -/
theorem value_at_one (a b c d) :
    ∑ j ∈ range (2 * (m₁ + m₂) + 1), Ψ m₁ m₂ j a b c d = if a = c ∧ b = d then 1 else 0 := by
  have wires (u v) : ∑ j ∈ range (2 * (m₁ + m₂) + 1), Φ m₁ m₂ j u v c d =
      wireMatrix (m₁ + m₂) m₁ 0 2 u c * wireMatrix (m₁ + m₂) m₂ 1 3 v d := by
    rw [← degree_encode m₁ m₂ u v c d]
    exact (sum_coeff _).trans (coeff_mul_disjoint (A := fun v => v = 0 ∨ v = 2)
      (wireBetween_mem (by decide)) (wireBetween_mem (by decide)) (pair_mem (by decide)) (pair_mem (by decide)))
  calc _ = ((wireMatrix (m₁ + m₂) m₁ 0 2)⁻¹ * wireMatrix (m₁ + m₂) m₁ 0 2) a c *
        ((wireMatrix (m₁ + m₂) m₂ 1 3)⁻¹ * wireMatrix (m₁ + m₂) m₂ 1 3) b d := by
        simp only [Ψ, sum_comm (s := range _), ← mul_sum, wires]
        rw [Matrix.mul_apply, Matrix.mul_apply, sum_mul_sum]
        exact sum_congr rfl fun _ _ => (mul_sum ..).trans (sum_congr rfl fun _ _ => by ring)
    _ = _ := by
        rw [Matrix.nonsing_inv_mul _ (isUnit_wireMatrix (by omega) (by decide)),
          Matrix.nonsing_inv_mul _ (isUnit_wireMatrix (by omega) (by decide))]
        by_cases h : a = c <;> simp [Matrix.one_apply, h]

variable {m₁ m₂} {j : ℕ}

/-- **Step 2.** The rank of `Ψⱼ` across `ad | bc`. -/
theorem rank_across_ad (hj : j ≤ 2 * (m₁ + m₂)) :
    (Matrix.of fun ad cb : m₁.Partition × m₂.Partition => Ψ m₁ m₂ j ad.1 cb.2 cb.1 ad.2).rank ≤ (j + 1) ^ 2 * p j := by
  have bound := rank_generating hj true id (fun v => v = 0 ∨ v = 3) (by decide)
    (fun ad : m₁.Partition × m₂.Partition => rows _ 0 ad.1 + columns _ 3 ad.2)
    (fun cb : m₁.Partition × m₂.Partition => columns _ 2 cb.1 + rows _ 1 cb.2)
    (fun _ => pair_mem (by decide)) fun _ => pair_mem (by decide)
  have sides (a b c d) : rows _ 0 a + columns _ 3 d + (columns _ 2 c + rows _ 1 b) = encode m₁ m₂ a b c d := by
    unfold encode; abel
  simp only [sides] at bound
  let M := Matrix.of fun ad cb : m₁.Partition × m₂.Partition => Φ m₁ m₂ j ad.1 cb.2 cb.1 ad.2
  let atA := (wireMatrix (m₁ + m₂) m₁ 0 2)⁻¹ ⊗ₖ (1 : Matrix m₂.Partition m₂.Partition ℤ)
  let atB := (1 : Matrix m₁.Partition m₁.Partition ℤ) ⊗ₖ (wireMatrix (m₁ + m₂) m₂ 1 3)⁻¹
  calc _ = (atA * (M * atBᵀ)).rank := congrArg Matrix.rank <| by
        ext; simp [Ψ, M, atA, atB, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type, mul_comm (Φ ..)]
    _ ≤ M.rank := (Matrix.rank_mul_le_right ..).trans (Matrix.rank_mul_le_left ..)
    _ ≤ _ := bound

/-- **Step 3.** By the symmetry, the rank of `Ψⱼ` across `ab | cd` has the same bound with `m - j` in place of `j`. -/
theorem rank_across_ab (hj : j ≤ 2 * (m₁ + m₂)) :
    (Matrix.of fun ab cd : m₁.Partition × m₂.Partition => Ψ m₁ m₂ j ab.1 ab.2 cd.1 cd.2).rank ≤
      (2 * (m₁ + m₂) - j + 1) ^ 2 * p (2 * (m₁ + m₂) - j) := by
  have bound := rank_generating (Nat.sub_le (2 * (m₁ + m₂)) j) false mirror (fun v => v = 0 ∨ v = 1) (by decide)
    (fun ab : m₁.Partition × m₂.Partition => rows _ 0 ab.1 + rows _ 1 ab.2)
    (fun cd : m₁.Partition × m₂.Partition => columns _ 2 cd.1 + columns _ 3 cd.2)
    (fun _ => pair_mem (by decide)) fun _ => pair_mem (by decide)
  have symmetry (a b c d) : ((generating (m₁ + m₂) false mirror).coeff
      (rows _ 0 a + rows _ 1 b + (columns _ 2 c + columns _ 3 d))).coeff (2 * (m₁ + m₂) - j) = Φ m₁ m₂ j a b c d := by
    rw [Φ, coeff_mirror, degree_encode, ite_eq_left hj, encode, add_add_add_comm]
  simp only [symmetry] at bound
  let M := Matrix.of fun ab cd : m₁.Partition × m₂.Partition => Φ m₁ m₂ j ab.1 ab.2 cd.1 cd.2
  let atAB := (wireMatrix (m₁ + m₂) m₁ 0 2)⁻¹ ⊗ₖ (wireMatrix (m₁ + m₂) m₂ 1 3)⁻¹
  calc _ = (atAB * M).rank := congrArg Matrix.rank <| by
        ext; simp [Ψ, M, atAB, Matrix.mul_apply, Fintype.sum_prod_type, mul_sum, mul_assoc]
    _ ≤ M.rank := Matrix.rank_mul_le_right ..
    _ ≤ _ := bound

theorem strings_embed {n m : ℕ} (h : 2 ^ n ≤ p m) : Nonempty (Bits n ↪ m.Partition) :=
  Function.Embedding.nonempty_of_card_le (by simpa [p] using h)

end Identity

open Identity in
/-- **The crossing identity.** -/
theorem crossing_identity : CrossingIdentity := by
  obtain ⟨B, sizes⟩ := exists_size
  obtain ⟨C, exponents⟩ := exists_exponent (4 * B)
  refine ⟨4 * B + 2 * C + 1, fun N n₁ n₂ hN hn₁ hn₂ => ?_⟩
  -- Encode the strings by partitions.
  obtain ⟨m₁, enough₁, size₁, root₁⟩ := sizes N n₁ hN hn₁
  obtain ⟨m₂, enough₂, size₂, root₂⟩ := sizes N n₂ hN hn₂
  obtain ⟨f⟩ := strings_embed enough₁
  obtain ⟨g⟩ := strings_embed enough₂
  have size : 2 * (m₁ + m₂) ≤ 4 * B * N ^ 2 := by linarith
  refine ⟨2 * (m₁ + m₂) + 1, by linarith [Nat.one_le_pow 2 N hN, Nat.zero_le (C * N ^ 2)],
    fun j a b c d => Ψ m₁ m₂ j (f a) (g b) (f c) (g d), fun a b c d => ?_, fun j => ?_⟩
  · rw [Fin.sum_univ_eq_sum_range fun j => Ψ m₁ m₂ j (f a) (g b) (f c) (g d), value_at_one]
    simp only [f.injective.eq_iff, g.injective.eq_iff]
  -- Round the two ranks up to powers of two.
  have hj := Nat.le_of_lt_succ j.2
  obtain ⟨r, fits, hr⟩ := exponents N (2 * (m₁ + m₂) - j) hN (by omega)
  obtain ⟨r', fits', hr'⟩ := exponents N j hN (by omega)
  have across := (Matrix.rank_submatrix_le _ (Prod.map f g) (Prod.map f g)).trans ((rank_across_ab hj).trans fits)
  have down := (Matrix.rank_submatrix_le _ (Prod.map f g) (Prod.map f g)).trans ((rank_across_ad hj).trans fits')
  refine ⟨r, r', across, down, ?_⟩
  have log0 := zero_le_one.trans (one_le_logb hN)
  have := squares_add (by positivity) (by positivity) (Nat.sub_add_cancel hj) root₁ root₂ hr hr'
  push_cast
  linarith

end ThresholdCircuits
