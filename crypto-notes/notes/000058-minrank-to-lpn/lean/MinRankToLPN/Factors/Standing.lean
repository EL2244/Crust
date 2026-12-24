import MinRankToLPN.Factors.Extension

/-!
# The standing assumptions (Section 8.2)

There are four scales, each far above the one before: the margin `q` of support learning, the inverse density `d` of the forms and of the
thin spaces, the number `n` of products in Proposition 7.5, and a bound `t` on all sizes. Here we choose the sizes of keys and lists.
-/

noncomputable section
namespace MinRankToLPN.Factors
open Complexity PlainMinRank Module
open Fintype (card)

/-- The three standing assumptions, and the order of the scales. -/
structure Standing (q d n t : ℕ) (𝒟 : Tests) (ε : ℝ) : Prop where
  large : 6 ≤ q
  margin_le : q ≤ n
  density_le : d ≤ n
  rank_le : 4 * n ^ 5 ≤ t
  /-- (Tensor-decomposition) -/
  splits : Splits d n (t * t) 𝒟 ε
  /-- (Support-learning) -/
  support : ∀ m b K r v : ℕ, m ≤ t * t → b ≤ t * t → K ≤ t * t → v ≤ t * t → q ≤ r → 2 * r ≤ m →
    q * m * v ≤ K * r → q * m * b ≤ K * r ^ 2 → 𝒟.Near ε (supportLearning m b K r v) (unif _)
  /-- (Rare-events) -/
  rare : (t * t : ℕ) * (1 / 2 ^ q) ≤ ε

namespace Standing
variable {K X A S B Y : Type} [Field K] [Algebra F2 K] [Finite K] [Fintype X] [Fintype A] [Fintype S] [Fintype B] [Fintype Y]
  {q d n t u f k δ m : ℕ} {𝒟 : Tests} {ε : ℝ} (h : Standing q d n t 𝒟 ε)
include h

theorem nonneg : 0 ≤ ε := le_trans (by positivity) h.rare

theorem pow_le {i : ℕ} (hi : i ≤ 5) : 4 * n ^ i ≤ t :=
  (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by have := h.large; have := h.margin_le; omega) hi)).trans h.rank_le

theorem double_le : t + t ≤ t * t := by nlinarith [h.pow_le (Nat.zero_le 5), pow_zero n]

theorem unlikely {N a b : ℕ} (few : N ≤ t * t) (gap : a + q ≤ b) : N * (2 ^ a / 2 ^ b) ≤ ε := by
  refine le_trans (mul_le_mul (Nat.cast_le.2 few) ?_ (by positivity) (by positivity)) h.rare
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
  exact pow_le_pow_right₀ one_le_two gap

/-- A key exists if support learning with this many public `matrices` has room for `v` secrets and a column for each form. -/
theorem hasKey {Q : Type} [Fintype Q] {r v : ℕ} (matrices : ℕ) (hX : card X ≤ t) (hY : card Y ≤ t) (rows : card X = δ * r)
    (two : 2 ≤ δ) (rank : q ≤ r) (room : matrices + v ≤ card Y) (secrets : q * δ * v ≤ matrices)
    (columns : q * δ * card Q ≤ matrices * r) : HasKey X Y Q r v 𝒟 ε := by
  have := h.double_le
  have more : matrices ≤ card Y - v := by omega
  have half : 2 * r ≤ card X := rows ▸ Nat.mul_le_mul_right r two
  refine Factors.hasKey X Y Q (K := card Y - v) (by omega) (h.support _ _ _ _ _ (by omega) ?_ (by omega) (by omega) rank half ?_ ?_)
  · exact (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by have := h.large; omega) (by omega))).trans
      (columns.trans (Nat.mul_le_mul (by omega) (by omega)))
  · exact le_trans (by rw [rows]; exact le_of_eq (by ring)) (Nat.mul_le_mul_right r (secrets.trans more))
  · calc q * card X * card Q = q * δ * card Q * r := by rw [rows]; ring
      _ ≤ (card Y - v) * r * r := Nat.mul_le_mul_right r (columns.trans (Nat.mul_le_mul_right r more))
      _ = _ := by ring

/-- A pad with uniform forms, from Proposition 7.5 on two copies of the mode `X`. -/
theorem hasKeyedPad (hK : finrank F2 K ≤ t) (hX : card X ≤ t) (hS : card S ≤ t * t) (hB : card B ≤ t) (hY : card Y ≤ t)
    (nX : n ≤ card X) (hA : n * card A ≤ card X) (nY : n ≤ card Y) (hu : 2 * card X ≤ d * u) (hf : 2 * card X * card Y ≤ d * f)
    (hk : card Y ≤ d * k) : HasKeyedPad K X A S B Y (Fin n) u f k (n * card B) 𝒟 (ε + ε) := by
  have := h.double_le
  have := h.margin_le
  have := h.large
  have size : card (X ⊕ X) = 2 * card X := by rw [Fintype.card_sum, two_mul]
  have rare := h.unlikely (N := 1) (a := card X) (b := card (X ⊕ X)) (by omega) (by omega)
  rw [Nat.cast_one, one_mul] at rare
  exact (h.splits K (X ⊕ X) A S B Y (by omega) (by omega) hS (by omega) (by omega) (by omega) (by omega) nY u f k
    (size ▸ hu) (size ▸ hf) hk).keyed rare

/-- Lists with `4 d n³` members each, however many lists there are. Their thin space has the density `2 / δ`. -/
theorem hasLists (hK : finrank F2 K ≤ t) (hS : card S ≤ t * t) (hB : card B ≤ t) (hY : card Y ≤ t) (nY : n ≤ card Y)
    (size : card Y = δ * m) (two : 2 ≤ δ) (rank : q ≤ m) (sparse : 6 * (q * δ * δ) ≤ d) :
    HasLists K S B Y (Fin (d * (2 * n ^ 2)) × Fin (2 * n)) (m + m) (n * card B) 𝒟 (ε + (ε + (ε + ε))) := by
  have := h.large
  have := h.margin_le
  have δ_le : δ ≤ q * δ * δ := Nat.le_mul_of_pos_left δ (Nat.mul_pos (by omega) (by omega))
  have small : d * (2 * n ^ 2) ≤ t := by
    have := Nat.mul_le_mul_right (2 * n ^ 2) h.density_le
    have := h.pow_le (i := 3) (by omega)
    nlinarith
  have n_le : n ≤ 2 * n ^ 2 := by nlinarith
  have square : n * (2 * n) = 2 * n ^ 2 := by ring
  generalize 2 * n ^ 2 = x at *
  have x_le : x ≤ d * x := Nat.le_mul_of_pos_left x (by omega)
  have : Nonempty (Fin (d * x)) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin (2 * n)) := ⟨⟨0, by omega⟩⟩
  refine HasKeyedPad.hasLists (R := Fin n) (u := 2 * x) (f := 2 * x * card Y)
    (h.hasKeyedPad hK ?_ hS hB hY ?_ ?_ nY ?_ ?_ (size ▸ Nat.mul_le_mul_right m (by omega)))
    (h.hasKey (3 * (q * δ * δ) * x) hY ?_ size two rank ?_ ?_ ?_) (h.unlikely hS ?_)
  all_goals try simp only [Fintype.card_fin]
  all_goals try omega
  · exact le_of_eq (by ring)
  · exact le_of_eq (by ring)
  · nlinarith [Nat.mul_le_mul_right x sparse, Nat.mul_le_mul_right x (two.trans δ_le)]
  · calc q * δ * (1 + 2 * x) ≤ q * δ * (3 * x * δ) := Nat.mul_le_mul_left _ (by nlinarith)
      _ = _ := by ring
  · calc q * δ * (2 * x * card Y) = 2 * (q * δ * δ) * x * m := by rw [size]; ring
      _ ≤ _ := by gcongr; omega

/-- A pad with uniform forms and left factors, and at most `4 n⁵` products. -/
theorem hasExtension (hK : finrank F2 K ≤ t) (hX : card X ≤ t) (hS : card S ≤ t) (hB : card B ≤ t) (hY : card Y ≤ t)
    (nX : n ≤ card X) (hA : n * card A ≤ card X) (nY : n ≤ card Y) (hu : 2 * card X ≤ d * u) (hf : 2 * card X * card Y ≤ d * f)
    (size : card Y = δ * m) (two : 2 ≤ δ) (rank : q ≤ m) (sparse : 6 * (q * δ * δ) ≤ d) :
    ∃ (R : Type) (_ : Fintype R), card R ≤ 4 * n ^ 5 ∧ HasExtension K X A S B Y R u f (3 * m) (2 * (n * card B)) 𝒟 (6 * ε) := by
  have δ_le : δ ≤ q * δ * δ := Nat.le_mul_of_pos_left δ (Nat.mul_pos (by have := h.large; omega) (by omega))
  have pad := (h.hasKeyedPad (k := m) hK hX (hS.trans (Nat.le_mul_self t)) hB hY nX hA nY hu hf
    (size ▸ Nat.mul_le_mul_right m (by omega))).hasExtension (h.hasLists (S := S × Fin n) hK
      (by simpa using Nat.mul_le_mul hS (nY.trans hY)) hB hY nY size two rank sparse)
  rw [show m + (m + m) = 3 * m by ring, ← two_mul (n * card B), show ε + (ε + (ε + ε)) + (ε + ε) = 6 * ε by ring] at pad
  refine ⟨_, _, ?_, pad⟩
  simp only [Fintype.card_prod, Fintype.card_fin]
  calc _ ≤ n * (n * (2 * n ^ 2) * (2 * n)) := by gcongr; exact h.density_le
    _ = _ := by ring

end Standing

end MinRankToLPN.Factors
