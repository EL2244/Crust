import TriangleKeys.Products.Shapes

/-!
# Products of any shape from products of one shape

A smaller product is padded with zeros, and a larger one is cut into pieces.
-/

noncomputable section
namespace TriangleKeys
open Filter Finset
set_option synthInstance.maxSize 1024

variable {m : Model} {I J L I' J' L' : ℕ → Type} {a b c a' b' c' w w' : ℝ}
  [∀ n, Written (I n)] [∀ n, Fintype (I n)] [∀ n, Written (I' n)] [∀ n, Fintype (I' n)]
  [∀ n, Written (J n)] [∀ n, Fintype (J n)] [∀ n, Written (J' n)] [∀ n, Fintype (J' n)]
  [∀ n, Written (L n)] [∀ n, Fintype (L n)] [∀ n, Written (L' n)] [∀ n, Fintype (L' n)]

/-! ## Padding and blocks -/

section
variable [hI : Index I a] [hJ : Index J b] [hL : Index L c] [hI' : Index I' a'] [hJ' : Index J' b'] [hL' : Index L' c']
  (sizes : a + b ≤ w ∧ b + c ≤ w ∧ a + c ≤ w)
include hI hJ hL hI' hJ' hL' sizes

/-- The element of a larger type that has the same rank. -/
private def embed {I I' : Type} [Finite I] [Written I] [Finite I'] [Written I'] (le : Nat.card I ≤ Nat.card I') (i : I) :=
  enumerate I' ⟨rank i, (rank_lt i).trans_le le⟩

theorem HasProduct.pad (h : HasProduct m w I' J' L') (rows : ∀ n, Nat.card (I n) ≤ Nat.card (I' n))
    (summands : ∀ n, Nat.card (J n) ≤ Nat.card (J' n)) (columns : ∀ n, Nat.card (L n) ≤ Nat.card (L' n)) :
    HasProduct m w I J L := by
  have large := Computes.call (a := w) h fun n (p : (I n → J n → F2) × (J n → L n → F2)) =>
    (fun i j => padded (padded p.1 (rank i)) (rank j), fun j l => padded (padded p.2 (rank j)) (rank l))
  refine (large.step fun n _ result i l => result (embed (rows n) i) (embed (columns n) l)).congr fun n p => ?_
  funext i l
  refine Fintype.sum_of_injective (embed (summands n)) (fun j j' eq => ?_) _ _ (fun j outside => ?_) (by simp [embed])
  · exact rank_injective (by simpa [embed] using eq)
  · have beyond : ¬rank j < Nat.card (J n) := fun lt => outside ⟨enumerate _ ⟨_, lt⟩, rank_injective (by simp [embed])⟩
    exact mul_eq_zero_of_left (dite_eq_right beyond) _

/-- Multiplying block by block. -/
theorem HasProduct.blocks (h : HasProduct m w I J L) :
    HasProduct m (w + a' + b' + c') (fun n => I' n × I n) (fun n => J' n × J n) fun n => L' n × L n := by
  have pieces := Computes.each (a := w + a' + b' + c') h
    fun n (p : (I' n × I n → J' n × J n → F2) × (J' n × J n → L' n × L n → F2)) (k : I' n × J' n × L' n) =>
      (fun i j => p.1 (k.1, i) (k.2.1, j), fun j l => p.2 (k.2.1, j) (k.2.2, l))
  exact (pieces.step fun n _ result (i : I' n × I n) (l : L' n × L n) => ∑ k, result (i.1, k, l.1) i.2 l.2).congr
    fun _ _ => funext₂ fun _ _ => Fintype.sum_prod_type _

end

/-! ## One product serves for all shapes -/

/-- `I n` is a side of length `n ^ a`: it has at least so many elements, and at most `Õ(n ^ a)`. -/
structure Side (I : ℕ → Type) [∀ n, Written (I n)] [∀ n, Fintype (I n)] (a : ℝ) : Prop where
  index : Index I a
  pos : ∀ n, 0 < Nat.card (I n)
  long : ∀ n : ℕ, (n : ℝ) ^ a ≤ Nat.card (I n)

/-- The paper's length `n ^ q`, which is a power of two. -/
theorem Side.power {q : ℚ} (hq : 0 ≤ q) : Side (fun n => Fin (2 ^ bitsFor q n)) q :=
  ⟨.fin (h := (width_bitsFor hq).count), by simp, by simpa using rpow_le_two_pow_bitsFor q⟩

/-- The number of pieces into which a longer side is cut. -/
theorem Side.exists_pieces (h : Side I a) (whole : Index I' a') (le : a ≤ a') :
    ∃ K, Param K (a' - a) ∧ ∀ n, Nat.card (I' n) ≤ Nat.card (Fin (K n) × I n) := by
  have quotient : Param (fun n => Nat.card (I' n) / Nat.card (I n)) (a' - a) := by
    refine ⟨whole.card.time.divNat h.index.card.time, sub_nonneg.2 le, ?_⟩
    refine ((whole.card.growth.mul (.power (-a)) fun _ => Nat.cast_nonneg _).mono (by linarith)).of_eventually_le ?_
    filter_upwards [eventually_gt_atTop 0] with n pos
    rw [Real.rpow_neg n.cast_nonneg, ← div_eq_mul_inv]
    exact Nat.cast_div_le.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (h.long n))
  refine ⟨_, (Param.add (hM := quotient) (hN := .const 1)).mono (max_le le_rfl quotient.nonneg), fun n => ?_⟩
  rw [Nat.card_prod, Nat.card_fin, mul_comm]
  exact (Nat.lt_mul_div_succ _ (h.pos n)).le

/-- A matrix with these two sides takes up at least `n ^ (a + b)` bits. -/
theorem Side.add_le {T : ℕ → ℕ} (rows : Side I a) (columns : Side J b) (h : Param T w)
    (le : ∀ n, length (I n → J n → F2) ≤ T n) : a + b ≤ w := by
  refine le_of_forall_gt_imp_ge_of_dense fun w' lt => ?_
  obtain ⟨n, small, one⟩ := ((h.growth.eventually_le lt).and (eventually_gt_atTop 1)).exists
  have entries : Nat.card (I n) * Nat.card (J n) ≤ T n := by simpa only [length_table, length_bit, mul_one] using le n
  rw [← Real.rpow_le_rpow_left_iff (Nat.one_lt_cast.2 one), Real.rpow_add (by positivity)]
  exact (mul_le_mul (rows.long n) (columns.long n) (by positivity) (Nat.cast_nonneg _)).trans
    (small.trans' (by exact_mod_cast entries))

/-- Any product of shape `(a', b', c')` is cut into pieces with the sides `I`, `J` and `L`. -/
theorem HasProduct.cut (h : HasProduct m w I J L) (hI : Side I a) (hJ : Side J b) (hL : Side L c) (ha : a ≤ a')
    (hb : b ≤ b') (hc : c ≤ c') : Multiplies m a' b' c' (w + (a' - a) + (b' - b) + (c' - c)) := by
  have left := hI.add_le hJ h.samples.input.param fun _ => Nat.le_add_right ..
  have right := hJ.add_le hL h.samples.input.param fun _ => Nat.le_add_left ..
  have result := hI.add_le hL h.samples.output.param fun _ => le_rfl
  have := hI.index
  have := hJ.index
  have := hL.index
  refine ⟨by exponents, by exponents, fun {I' J' L'} _ _ _ _ _ _ rows summands columns => ?_⟩
  obtain ⟨P, _, first⟩ := hI.exists_pieces rows ha
  obtain ⟨Q, _, second⟩ := hJ.exists_pieces summands hb
  obtain ⟨R, _, third⟩ := hL.exists_pieces columns hc
  exact (h.blocks (I' := fun n => Fin (P n)) (J' := fun n => Fin (Q n)) (L' := fun n => Fin (R n)) ⟨left, right, result⟩).pad
    (hI := rows) (hJ := summands) (hL := columns) (by exponents) first second third

theorem HasProduct.multiplies (h : HasProduct m w I J L) (hI : Side I a) (hJ : Side J b) (hL : Side L c) :
    Multiplies m a b c w :=
  (h.cut hI hJ hL le_rfl le_rfl le_rfl).mono (by linarith)

/-- Lengthening a side multiplies the cost by the number of pieces. -/
theorem Multiplies.cut (h : Multiplies m a b c w) (rows : a ≤ a') (summands : b ≤ b') (columns : c ≤ c')
    (lt : w + (a' - a) + (b' - b) + (c' - c) < w') : Multiplies m a' b' c' w' := by
  -- An algorithm must know the sides of the pieces, so their exponents are rounded down to rational numbers.
  have round {x : ℝ} (hx : 0 ≤ x) :
      ∃ q : ℚ, 0 ≤ q ∧ q ≤ x ∧ x - (w' - (w + (a' - a) + (b' - b) + (c' - c))) / 3 < q := by
    obtain ⟨q, above, below⟩ := exists_rat_btwn (sub_lt_self x (div_pos (sub_pos.2 lt) three_pos))
    rcases le_total q 0 with nonpos | nonneg
    · exact ⟨0, le_rfl, by simpa using hx, above.trans_le (Rat.cast_le.2 nonpos)⟩
    · exact ⟨q, nonneg, below.le, above⟩
  obtain ⟨p, hp, ha, _⟩ := round h.nonneg.1
  obtain ⟨q, hq, hb, _⟩ := round h.nonneg.2.1
  obtain ⟨r, hr, hc, _⟩ := round h.nonneg.2.2
  have piece := h.hasProduct ((Side.power hp).index.mono ha) ((Side.power hq).index.mono hb) ((Side.power hr).index.mono hc)
  exact (piece.cut (.power hp) (.power hq) (.power hr) (ha.trans rows) (hb.trans summands) (hc.trans columns)).mono
    (by linarith)

end TriangleKeys
