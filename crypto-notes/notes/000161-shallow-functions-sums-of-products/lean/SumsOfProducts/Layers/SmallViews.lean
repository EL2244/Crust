import SumsOfProducts.Layers.AllDigits

/-! # The size of the views, and what is kept from one layer to the next -/

noncomputable section

namespace SumsOfProducts

open Module

/-- The views of at most `n / u ^ (1 / e)` parities, where `n` is the number of input bits. -/
def smallViews (X : Type) [Fintype X] (e u : ℕ) : Set (View X) := {U | finrank 𝔽₂ U ^ e * u ≤ Fintype.card X ^ e}

variable {X : Type} [Fintype X] {e e' u K k W l Q E z hi : ℕ}

theorem mem_smallViews {U : View X} : U ∈ smallViews X e u ↔ finrank 𝔽₂ U ^ e * u ≤ Fintype.card X ^ e := Iff.rfl

theorem smallViews_mono (h : e ≤ e') : smallViews X e u ⊆ smallViews X e' u := fun U small => by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
  rw [mem_smallViews, pow_add, pow_add, mul_assoc]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left U.finrank_le_card k) small

theorem smallViews_rescale (h : K ≤ u ^ k) : smallViews X e u ⊆ smallViews X (e * k) K := fun U small =>
  calc finrank 𝔽₂ U ^ (e * k) * K ≤ finrank 𝔽₂ U ^ (e * k) * u ^ k := Nat.mul_le_mul_left _ h
    _ = (finrank 𝔽₂ U ^ e * u) ^ k := by rw [mul_pow, pow_mul]
    _ ≤ Fintype.card X ^ (e * k) := by rw [pow_mul]; exact Nat.pow_le_pow_left small k

/-- A view of a tensor family is small if the family has few charts and its spaces fill little of each axis. -/
theorem tensorViews_subset_smallViews (hE : 0 < E) (thin : (2 * E) ^ 8 ≤ W) (hz : 4 * z ≤ l) (long : u ≤ (W ^ l) ^ hi)
    (fewCharts : Q ^ (8 * hi) ≤ u) (large : 2 ^ (8 * hi) ≤ u) : tensorViews X W l Q E z ⊆ smallViews X (8 * hi) u := by
  rintro _ ⟨F, N, bounded, v, rfl⟩
  have W_pos : 0 < W := lt_of_lt_of_le (by positivity) thin
  have u_pos : 0 < u := lt_of_lt_of_le (by positivity) large
  have dim := bounded.finrank_view W_pos hE v
  rw [mem_smallViews]
  generalize finrank 𝔽₂ (F.view v) = d at dim ⊢
  generalize Fintype.card X = n at dim ⊢
  have saving : d ^ 8 * (W ^ l) ^ 3 ≤ (2 * n * Q) ^ 8 := Nat.le_of_mul_le_mul_right (c := (W ^ l) ^ 5)
    (calc d ^ 8 * (W ^ l) ^ 3 * (W ^ l) ^ 5 = (W ^ l * d) ^ 8 := by ring
      _ ≤ (2 * n * Q * 2 ^ l * W ^ z * E ^ l) ^ 8 := Nat.pow_le_pow_left dim 8
      _ = (2 * n * Q) ^ 8 * (((2 * E) ^ 8) ^ l * W ^ (z * 8)) := by
        rw [pow_right_comm (2 * E), mul_pow 2 E, pow_mul]; ring
      _ ≤ (2 * n * Q) ^ 8 * (W ^ l * W ^ (l * 4)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left thin l) (Nat.pow_le_pow_right W_pos (by omega)))
      _ = (2 * n * Q) ^ 8 * (W ^ l) ^ 5 := by rw [pow_mul]; ring) (by positivity)
  refine Nat.le_of_mul_le_mul_right (c := u * u) ?_ (by positivity)
  calc d ^ (8 * hi) * u * (u * u) = d ^ (8 * hi) * u ^ 3 := by ring
    _ ≤ d ^ (8 * hi) * ((W ^ l) ^ hi) ^ 3 := by gcongr
    _ = (d ^ 8 * (W ^ l) ^ 3) ^ hi := by rw [mul_pow, pow_mul, pow_right_comm (W ^ l)]
    _ ≤ ((2 * n * Q) ^ 8) ^ hi := Nat.pow_le_pow_left saving hi
    _ = n ^ (8 * hi) * (2 ^ (8 * hi) * Q ^ (8 * hi)) := by rw [← pow_mul, mul_pow, mul_pow]; ring
    _ ≤ n ^ (8 * hi) * (u * u) := Nat.mul_le_mul_left _ (Nat.mul_le_mul large fewCharts)

/-- What the induction over the layers keeps true of the family of the current players. Its tolerance and its number of
charts are small, and the number `W ^ l` of points in its grid lies between `u ^ (1 / hi)` and `u ^ (1 / lo)`. The paper
writes `Λ*` for `lo` and `c` for `hi`. -/
structure TensorFamily.Fits (F : TensorFamily X W l) (u Λ E b lo hi η : ℕ) : Prop where
  bounded : F.Bounded (Fintype.card F.Chart) (W ^ Λ) E (l / b)
  fewCharts : Fintype.card F.Chart ^ η ≤ u
  short : (W ^ lo) ^ l ≤ u
  long : u ≤ (W ^ l) ^ hi

theorem TensorFamily.Bounded.fits {F : TensorFamily X W l} {Λ b lo η : ℕ} (h : F.Bounded Q (W ^ Λ) E (l / b))
    (fewCharts : Q ^ η ≤ u) (short : (W ^ lo) ^ l ≤ u) (long : u ≤ (W ^ l) ^ hi) : F.Fits u Λ E b lo hi η :=
  ⟨{ h with charts := le_rfl }, (Nat.pow_le_pow_left h.charts η).trans fewCharts, short, long⟩

/-- The spaces on an axis grow by the factor `w` with each digit, and stay thin if the side length is a high power of
`w`. -/
theorem thin_of_le {w a : ℕ} (hw : 2 ≤ w) (ha : 8 * (k + 1) ≤ a) : (2 * w ^ k) ^ 8 ≤ w ^ a :=
  calc (2 * w ^ k) ^ 8 ≤ (w * w ^ k) ^ 8 := by gcongr
    _ = w ^ ((k + 1) * 8) := by rw [← pow_succ', pow_mul]
    _ ≤ w ^ a := Nat.pow_le_pow_right (by omega) (by omega)

theorem pow_le_of_pow_le (u_pos : 0 < u) (le : e ≤ e') (h : Q ^ e' ≤ u) : Q ^ e ≤ u := by
  obtain rfl | pos := Q.eq_zero_or_pos
  · exact (Nat.pow_le_pow_left zero_le_one e).trans ((one_pow e).trans_le u_pos)
  · exact (Nat.pow_le_pow_right pos le).trans h

end SumsOfProducts
