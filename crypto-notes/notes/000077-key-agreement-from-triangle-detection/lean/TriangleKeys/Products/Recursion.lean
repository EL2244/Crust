import TriangleKeys.Appendix.Exponent
import TriangleKeys.Products.Cutting
import TriangleKeys.Products.Kronecker

/-!
# Recursion on one bilinear identity (Section 7)

If `w > ω(a, b, c)`, then every model computes a product of shape `(a, b, c)` at cost `n ^ w`. The recursion is unrolled:
`k` levels of it apply a Kronecker power to each of the two matrices, multiply the results entry by entry, and apply a third
Kronecker power.
-/

noncomputable section
namespace TriangleKeys
open Finset Shared
set_option synthInstance.maxSize 1024

/-- An identity that multiplies an `I × J` matrix by a `J × L` matrix with one multiplication for each `r : R`. It lists the
coefficients of the two factors of each multiplication, and those of the multiplications in each entry of the result. -/
structure BilinearIdentity (I J L R : Type) [DecidableEq I] [DecidableEq J] [DecidableEq L] [Fintype R] where
  left : R → I × J → F2
  right : R → J × L → F2
  result : L × I → R → F2
  identity : ∀ x y z, ∑ r, left r x * right r y * result z r = if x.2 = y.1 ∧ y.2 = z.1 ∧ z.2 = x.1 then 1 else 0

namespace BilinearIdentity

theorem nonempty {α β γ ρ : ℕ} (rank : matMulRank F2 (2 ^ α) (2 ^ β) (2 ^ γ) ≤ 2 ^ ρ) :
    Nonempty (BilinearIdentity (Str α) (Str β) (Str γ) (Str ρ)) := by
  obtain ⟨u, v, w, identity⟩ := tensorRank_le_iff.1 rank
  have e {ℓ : ℕ} : Str ℓ ≃ Fin (2 ^ ℓ) := Fintype.equivFinOfCardEq (by simp)
  refine ⟨fun r x => u (e r) (e x.1, e x.2), fun r y => v (e r) (e y.1, e y.2), fun z r => w (e r) (e z.1, e z.2),
    fun x y z => ?_⟩
  rw [e.sum_comp fun r => u r _ * v r _ * w r _, ← identity]
  simp only [matMulTensor, Equiv.apply_eq_iff_eq]

variable {I J L R : Type} [DecidableEq I] [DecidableEq J] [DecidableEq L] [Fintype R] (φ : BilinearIdentity I J L R) {k : ℕ}

/-- The identity, letter by letter. -/
theorem identity_words (x : Fin k → I × J) (y : Fin k → J × L) (z : Fin k → L × I) :
    ∑ r : Fin k → R, (∏ j, φ.left (r j) (x j)) * (∏ j, φ.right (r j) (y j)) * ∏ j, φ.result (z j) (r j) =
      if ∀ j, (x j).2 = (y j).1 ∧ (y j).2 = (z j).1 ∧ (z j).2 = (x j).1 then 1 else 0 := by
  simp only [← prod_mul_distrib]
  rw [← Fintype.prod_sum fun j r => φ.left r (x j) * φ.right r (y j) * φ.result (z j) r]
  simp only [φ.identity, Fintype.prod_boole]
  congr

/-- A matrix whose rows and columns are words, as a table that is indexed by words of pairs. -/
def entries {I J : Type} (X : (Fin k → I) → (Fin k → J) → F2) (x : Fin k → I × J) : F2 :=
  X (fun j => (x j).1) fun j => (x j).2

/-- `k` levels of recursion compute the product. -/
theorem product_eq [Fintype I] [Fintype J] [Fintype L] (X : (Fin k → I) → (Fin k → J) → F2)
    (Y : (Fin k → J) → (Fin k → L) → F2) (i : Fin k → I) (l : Fin k → L) : product (X, Y) i l = kroneckerPower φ.result
      (fun r => kroneckerPower φ.left (entries X) r * kroneckerPower φ.right (entries Y) r) fun j => (l j, i j) := calc
  _ = ∑ p : (Fin k → I × J) × (Fin k → J × L), entries X p.1 * entries Y p.2 *
      if ∀ j, (p.1 j).2 = (p.2 j).1 ∧ (p.2 j).2 = l j ∧ i j = (p.1 j).1 then 1 else 0 := by
    refine Fintype.sum_of_injective (fun s => (fun j => (i j, s j), fun j => (s j, l j)))
      (fun _ _ eq => funext fun j => congrArg (fun p => (p.1 j).2) eq) _ _ (fun p outside => ?_) (by simp [entries])
    refine mul_eq_zero_of_right _ (ite_eq_right fun fits => outside ⟨fun j => (p.1 j).2, ?_⟩)
    exact Prod.ext (funext fun j => Prod.ext (fits j).2.2 rfl) (funext fun j => Prod.ext (fits j).1 (fits j).2.1.symm)
  _ = _ := by
    simp only [← φ.identity_words _ _ fun j => (l j, i j), kroneckerPower, sum_mul_sum, ← Fintype.sum_prod_type']
    simp only [mul_sum]
    exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)

/-- The cost of the recursion is that of its `2 ^ (ρ k)` multiplications. -/
theorem hasProduct {α β γ ρ : ℕ} (φ : BilinearIdentity (Str α) (Str β) (Str γ) (Str ρ)) (m : Model) {k : ℕ → ℕ} {d : ℝ}
    (levels : Width k d) (sizes : α + β ≤ ρ ∧ β + γ ≤ ρ ∧ γ + α ≤ ρ) :
    HasProduct m (ρ * d) (fun n => Fin (k n) → Str α) (fun n => Fin (k n) → Str β) fun n => Fin (k n) → Str γ := by
  have words (α : ℕ) := Index.strings α levels
  have pairs (α β : ℕ) : Index (fun n => Fin (k n) → Str α × Str β) (α * d + β * d) :=
    (Index.words _ levels).mono (by simp [length_pair, add_mul])
  have fits {α β : ℕ} (le : α + β ≤ ρ) : α * d + β * d ≤ ρ * d :=
    (add_mul ..).ge.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast le) levels.nonneg)
  have := sizes.imp fits (And.imp fits fits)
  have left := (computes_kroneckerPower (m := m) (ρ := ρ) levels φ.left (by simp) (by simp [length_pair, sizes])).call
    (a := ρ * d) fun n (p : _ × ((Fin (k n) → Str β) → (Fin (k n) → Str γ) → F2)) => entries p.1
  have right := (computes_kroneckerPower (m := m) (ρ := ρ) levels φ.right (by simp) (by simp [length_pair, sizes])).call
    (a := ρ * d) fun n (p : ((Fin (k n) → Str α) → (Fin (k n) → Str β) → F2) × _) => entries p.2
  have multiplications := (left.pair right).step fun _ _ factors r => factors.1 r * factors.2 r
  have result := (computes_kroneckerPower levels φ.result (by simp [length_pair, sizes]) (by simp)).comp multiplications
  exact (result.step fun n _ z (i : Fin (k n) → Str α) (l : Fin (k n) → Str γ) => z fun j => (l j, i j)).congr
    fun _ p => funext₂ (φ.product_eq p.1 p.2)

end BilinearIdentity

/-- **Section 7.** A bilinear algorithm is an algorithm in every model, including the explicit ones. -/
theorem Multiplies.of_bilinear {m : Model} {a b c w : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (lt : bilinearExponent a b c < w) : Multiplies m a b c w := by
  obtain ⟨g, α, β, γ, ρ, pos, rows, summands, columns, cheap, rank⟩ := exists_identity ha.le hb.le hc.le lt
  obtain ⟨φ⟩ := BilinearIdentity.nonempty rank
  have fits {α β γ : ℕ} (rank : matMulRank F2 (2 ^ α) (2 ^ β) (2 ^ γ) ≤ 2 ^ ρ) : α + β ≤ ρ :=
    (Nat.pow_le_pow_iff_right one_lt_two).1 ((pow_add ..).trans_le ((mul_le_matMulRank _ _ _ γ.two_pow_pos).trans rank))
  -- The identity is one for `n = 2 ^ g`, so the recursion has `(log n) / g` levels.
  have levels : Width (bitsFor (g : ℚ)⁻¹) (g : ℝ)⁻¹ := by simpa using width_bitsFor (q := (g : ℚ)⁻¹) (by positivity)
  have side (α : ℕ) : Side (fun n => Fin (bitsFor (g : ℚ)⁻¹ n) → Str α) (α / g) := by
    refine ⟨(Index.strings α levels).mono (div_eq_mul_inv ..).ge, fun _ => Nat.card_pos, fun n => ?_⟩
    rw [Full.card, length_array, pow_mul, div_eq_inv_mul, Real.rpow_mul_natCast n.cast_nonneg]
    simpa using pow_le_pow_left₀ (by positivity) (rpow_le_two_pow_bitsFor (g : ℚ)⁻¹ n) α
  have product := φ.hasProduct m levels ⟨fits rank, fits ((matMulRank_rotate ..).trans_le rank),
    fits ((matMulRank_rotate ..).ge.trans rank)⟩
  rw [← le_div_iff₀ (Nat.cast_pos.2 pos)] at rows summands columns
  exact ((product.multiplies (side α) (side β) (side γ)).shrink ⟨ha.le, hb.le, hc.le⟩ ⟨rows, summands, columns⟩).mono
    ((mul_inv_le_iff₀ (Nat.cast_pos.2 pos)).2 cheap)

end TriangleKeys
