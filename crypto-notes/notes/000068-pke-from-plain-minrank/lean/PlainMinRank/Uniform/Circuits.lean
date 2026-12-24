import PlainMinRank.Uniform.Rounding
import PlainMinRank.Attackers.Budget
import PlainMinRank.Attackers.Primitives

/-! # From tests back to circuits, and from powers of `q` to powers of `t` -/

namespace PlainMinRank.Uniform
open Filter Complexity Cryptography

variable {𝒞 : Circuits} {f : Filter Budget} [Lossy f] {B C X Δ : ℕ} {e : ℝ}

/-- With `q` about `t ^ (1 / B)`, sizes up to `q ^ X` cover those up to `t ^ C`, and the margin `t ^ e` covers the overhead. -/
theorem TwoSidedIsHard.allShapesAreHard [Regime (𝒞.regime B f)] (h : TwoSidedIsHard (𝒞.regime B f) X Δ) (hB : 0 < B) (he : 0 < e)
    (hΔ : 4 ≤ Δ) (range : (B + 1) * C + Δ + 1 ≤ X) (margin : (3 * Δ : ℕ) ≤ B * e) :
    ∀ᶠ x in f, 𝒞.AllShapesAreHard C e x.t x.S x.ε := by
  have support := Circuits.eventually_regime.1 (h.supportLearning_all_sizes (T := (B + 1) * C) (E := 3 * Δ) (by omega))
  have twoSided := Circuits.eventually_regime.1 (h.all_sizes (T := (B + 1) * C) (E := 3 * Δ) (by omega))
  filter_upwards [Lossy.enlarge (4 * C + 1) (support.and twoSided), Lossy.le_unit_pow f hB, Lossy.large (f := f) 2,
    Lossy.pos (f := f)] with ⟨t, S, ε⟩ ⟨support, twoSided⟩ root two pos
  dsimp only at *
  have sizes {n} (hn : n ≤ t ^ C) : n ≤ unit B t ^ ((B + 1) * C) := hn.trans (pow_mul (unit B t) _ C ▸ Nat.pow_le_pow_left root C)
  have below : ((unit B t ^ (3 * Δ) : ℕ) : ℝ) ≤ (t : ℝ) ^ e :=
    calc _ = (unit B t : ℝ) ^ ((3 * Δ : ℕ) : ℝ) := by rw [Real.rpow_natCast, Nat.cast_pow]
      _ ≤ (unit B t : ℝ) ^ (B * e) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast unit_pos B t) margin
      _ = ((unit B t : ℝ) ^ B) ^ e := by rw [Real.rpow_mul (Nat.cast_nonneg _), Real.rpow_natCast]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast unit_pow_le B (by omega)) he.le
  have one : 1 ≤ t ^ C := Nat.pow_pos (by omega)
  have larger : S ≤ t ^ (4 * C + 1) * S := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
  have short {a b c d} (ha : a ≤ t ^ C) (hb : b ≤ t ^ C) (hc : c ≤ t ^ C) (hd : d ≤ t ^ C) :
      2 * (a * (b * (c * d))) ≤ t ^ (4 * C + 1) * S :=
    calc _ ≤ t * (t ^ C * (t ^ C * (t ^ C * t ^ C))) := by gcongr
      _ = t ^ (4 * C + 1) := by ring
      _ ≤ _ := Nat.le_mul_of_pos_right _ pos.1
  have hq := Nat.pow_pos (n := 3 * Δ) (unit_pos B t)
  generalize unit B t ^ (3 * Δ) = Q at *
  constructor
  · intro m b K r v hm hb hK hv rank half enough
    have rank : Q ≤ r := by exact_mod_cast below.trans rank
    have hr : (0 : ℝ) < r := by exact_mod_cast hq.trans_le rank
    have words : (Q : ℝ) * m * v ≤ K * r := le_trans (by gcongr; exact le_max_left _ _) enough
    have columns : (Q : ℝ) * m * (b / r) ≤ K * r := le_trans (by gcongr; exact le_max_right _ _) enough
    rw [← mul_div_assoc, div_le_iff₀ hr] at columns
    refine (support m b K r v (sizes hm) (sizes hb) (sizes hv) rank (by omega) (by exact_mod_cast words)
      (by exact_mod_cast columns)).indist larger ?_
    simp only [len_prod, len_fun, len_matrix, len_F2, Fintype.card_fin]
    linarith [short one hK hm hb, short one hv hm hb]
  · intro p m b K r hp hm hb hK rank half tall enough
    have rank : Q ≤ r := by exact_mod_cast below.trans rank
    have hr : (0 : ℝ) < r := by exact_mod_cast hq.trans_le rank
    have rows : (Q : ℝ) * 1 ≤ p := le_trans (by gcongr; exact le_max_left _ _) tall
    have members : (Q : ℝ) * (b / r) ≤ p := le_trans (by gcongr; exact le_max_right _ _) tall
    have many : (Q : ℝ) * m ≤ K * r := le_trans (by gcongr) enough
    rw [← mul_div_assoc, div_le_iff₀ hr] at members
    refine (twoSided p m b K r (sizes hp) (sizes hm) (sizes hb) rank (by omega) (by simpa using rows) (by exact_mod_cast members)
      (by exact_mod_cast many)).indist larger ?_
    simp only [len_prod, len_fun, len_matrix, len_F2, Fintype.card_fin]
    linarith [short hK hb hp hm, short one hb hp hm]

end PlainMinRank.Uniform
