import BlockCiphers.SumsOfProducts.NormalForm.ShiftIdentity
import Foundations.Math.Roots

/-! The numbers of cell values, labels and hash functions in the row lemma are chosen as powers of one number `t`
(`RowScale`, `exists_rowScale`). This bounds the numbers of pieces and questions and their sizes. The shift identity
is restated with its small sets indexed by `Fin P` (`exists_shift_fin`). -/

open scoped Classical

noncomputable section

namespace Pke.NormalForm

open Finset

/-- The shift identity, with the small sets indexed by `Fin P`. -/
theorem exists_shift_fin {a : ℕ} (ha : 0 < a) : ∃ κ P : ℕ, 0 < κ ∧ ∃ set : Fin P → Finset (Fin κ),
    (∀ p, #(set p) ≤ κ / a) ∧ ∃ G : (Fin P → F2) → (Fin κ → F2) → F2, (∀ z, DegLE (G z) (κ / a)) ∧
      ∀ σ α z, G (fun p => z p + σ * monom (set p) α) α + G z α = σ * ∏ i, α i := by
  obtain ⟨κ, hκ, G, hdeg, hG⟩ := exists_shift ha ha
  let e := Fintype.equivFin (SmallSet κ a)
  refine ⟨κ, _, hκ, fun p => (e.symm p).1, fun p => ?_, fun z => G fun p => z (e p), fun z => hdeg _,
    fun σ α z => ?_⟩
  · exact (Nat.le_div_iff_mul_le ha).2 (by simpa [mul_comm] using (e.symm p).2)
  · simpa using hG σ α fun p => z (e p)

/-- Sizes in the row lemma, given as powers of `t`: a cell takes `t ^ e` values, and there are `t ^ ν`
labels and `t` hash functions. -/
structure RowScale (ρ c κ r P e ν t u : ℕ) : Prop where
  two_le : 2 ≤ t
  le : t ≤ u
  rows : u ^ ρ ≤ (t ^ e) ^ κ
  cells : (t ^ e) ^ r ≤ t ^ ν
  le_labels : t ≤ t ^ ν
  labels : t ^ ν ≤ u
  labels_pow : (t ^ ν) ^ c ≤ u
  mul_le : P * t ≤ u
  views : t ^ (κ + 4 * P) ≤ u ^ 2

theorem exists_rowScale (ρ c P : ℕ) {κ : ℕ} (hκ : 0 < κ) : ∃ k e ν : ℕ, 0 < k ∧ ∀ t u, 2 ≤ t → t ^ k ≤ u →
    u ≤ t ^ (2 * k) → RowScale ρ c κ (κ / (2 * ρ * (c + 1) + 1)) P e ν t u := by
  set ν := κ * (2 * P + 1) with hν
  set k := ν * (c + 1) with hk
  set e := 2 * ρ * (c + 1) * (2 * P + 1) with he
  set r := κ / (2 * ρ * (c + 1) + 1) with hr
  have hν₁ : κ + 2 * P ≤ ν := by nlinarith
  have hνk : ν ≤ k := Nat.le_mul_of_pos_right _ c.succ_pos
  have her : e * r ≤ ν := by
    have h : (2 * ρ * (c + 1) + 1) * r ≤ κ := Nat.mul_div_le _ _
    calc e * r = 2 * ρ * (c + 1) * r * (2 * P + 1) := by rw [he]; ring
      _ ≤ ν := Nat.mul_le_mul_right _ (le_trans (Nat.mul_le_mul_right r (Nat.le_succ _)) h)
  refine ⟨k, e, ν, by omega, fun t u ht hlo hhi => ?_⟩
  have ht₀ : 0 < t := by omega
  have hle {a : ℕ} (ha : a ≤ k) : t ^ a ≤ u := (Nat.pow_le_pow_right ht₀ ha).trans hlo
  refine ⟨ht, by simpa using hle (a := 1) (by omega), ?_, ?_, Nat.le_self_pow (by omega) t, hle hνk, ?_, ?_, ?_⟩
  · rw [← pow_mul]
    exact (pow_le_pow_mul hhi ρ).trans_eq (congrArg _ (by rw [he, hk, hν]; ring))
  · rw [← pow_mul]
    exact Nat.pow_le_pow_right ht₀ her
  · rw [← pow_mul]
    exact hle (Nat.mul_le_mul_left ν c.le_succ)
  · exact (Nat.mul_le_mul_right t (Nat.lt_pow_self (by omega)).le).trans (hle (a := P + 1) (by omega))
  · exact (Nat.pow_le_pow_right ht₀ (by omega)).trans ((pow_mul t k 2).trans_le (Nat.pow_le_pow_left hlo 2))

namespace RowScale

variable {ρ c κ r P e ν t u : ℕ} (h : RowScale ρ c κ r P e ν t u)
include h

theorem pos : 0 < t := Nat.two_pos.trans_le h.two_le

theorem one_le : 1 ≤ u := h.pos.trans_le h.le

/-- A bound on how many pieces a table has. -/
theorem pieces_le {x : ℕ} (hx : x ≤ u) : x * (2 ^ κ * (t ^ e) ^ r * (2 ^ P * (t * (2 * t)) ^ P)) ≤ u ^ 4 :=
  have := h.two_le
  calc _ ≤ u * (t ^ κ * u * (t ^ P * (t * (t * t)) ^ P)) := by gcongr; exact h.cells.trans h.labels
    _ = u ^ 2 * t ^ (κ + 4 * P) := by ring
    _ ≤ u ^ 2 * u ^ 2 := Nat.mul_le_mul_left _ h.views
    _ = u ^ 4 := by ring

theorem fanIn_le (m : ℕ) : P * (m * t) ≤ m * u := (mul_left_comm _ _ _).trans_le (Nat.mul_le_mul_left m h.mul_le)

/-- A bound on how many questions are asked. -/
theorem questions_le {x y : ℕ} (hxy : x * y ≤ u) (m : ℕ) : x * (y * (P * t ^ ν)) * (m * t) ≤ m * u ^ 4 :=
  calc _ = m * (x * y * t ^ ν * (P * t) * 1) := by ring
    _ ≤ m * (u * u * u * u) := by gcongr; exacts [h.labels, h.mul_le, h.one_le]
    _ = m * u ^ 4 := by ring

theorem question_size_le (A : ℕ) : t ^ A ≤ u ^ (A + (1 + (ρ + (P + (1 + A) * P)))) :=
  (Nat.pow_le_pow_left h.le _).trans (Nat.pow_le_pow_right h.one_le (Nat.le_add_right _ _))

theorem piece_size_le {x : ℕ} (hx : x ≤ u ^ ρ) (A : ℕ) : x * (t ^ A) ^ P ≤ u ^ (A + (1 + (ρ + (P + (1 + A) * P)))) :=
  calc _ ≤ u ^ ρ * (u ^ A) ^ P := by gcongr; exact h.le
    _ = u ^ (ρ + A * P) := by ring
    _ ≤ _ := Nat.pow_le_pow_right h.one_le (by rw [add_mul]; omega)

theorem row_size_le {x y : ℕ} (hx : x ≤ u) (hy : y ≤ u ^ ρ) (A : ℕ) :
    x * (y * (2 ^ P * (t * t ^ A) ^ P)) ≤ u ^ (A + (1 + (ρ + (P + (1 + A) * P)))) :=
  calc _ ≤ u * (u ^ ρ * (u ^ P * (u * u ^ A) ^ P)) := by gcongr; exacts [h.two_le.trans h.le, h.le, h.le]
    _ = u ^ (1 + (ρ + (P + (1 + A) * P))) := by ring
    _ ≤ _ := Nat.pow_le_pow_right h.one_le (Nat.le_add_left _ _)

end RowScale

/-- Bounds at scale `t` for at most `u ^ A` tables having at most `u ^ ρ` rows. -/
theorem rows_input_le {t u k x y A ρ : ℕ} (ht : 0 < t) (hu : u ≤ t ^ (2 * k)) (hx : x ≤ u ^ A) (hy : y ≤ u ^ ρ) :
    u ^ A ≤ t ^ (2 * k * (A + ρ)) ∧ x * y ≤ t ^ (2 * k * (A + ρ)) :=
  ⟨(pow_le_pow_mul hu A).trans (Nat.pow_le_pow_right ht (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))),
    (Nat.mul_le_mul hx hy).trans ((pow_add _ _ _).symm.trans_le (pow_le_pow_mul hu _))⟩

end Pke.NormalForm
