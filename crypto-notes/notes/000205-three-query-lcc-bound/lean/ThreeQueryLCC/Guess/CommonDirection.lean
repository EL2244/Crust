import ThreeQueryLCC.Guess.Guess
import ThreeQueryLCC.Guess.TraceTest
import ThreeQueryLCC.Quadratic.Average

/-!
# One common direction (Proposition 10.1)

Lemma 9.2, applied to the trace test, gives one `y` such that `M x * H y` is large for many `x`. One of the columns of
`H y` is then a direction in which many `M x` are large. This is all that the rest of the proof takes from quantum
information.

The paper assumes that `M x` has trace norm at most one, and factors it by the singular value decomposition. We take the
factors as given, since they are at hand wherever the proposition is used.
-/

namespace ThreeQueryLCC

open Matrix Finset Real Guess
open Fintype (card)

variable {X m k : Type} [Fintype m] [Fintype k] {η : ℝ}

/-- If the matrices `M x` are all large on a short list of vectors `h j`, then many are large on one of them. -/
private theorem exists_large_column {M : X → Matrix m m ℝ} {h : k → m → ℝ} {S : Finset X} (hS : S.Nonempty) (hη : 0 < η)
    (hM : ∀ x v, l2Norm (M x *ᵥ v) ≤ l2Norm v) (short : ∑ j, l2Norm (h j) ^ 2 ≤ 1 / 2)
    (large : ∀ x ∈ S, η ^ 2 ≤ ∑ j, l2Norm (M x *ᵥ h j) ^ 2) :
    ∃ (w : m → ℝ) (T : Finset X), l2Norm w = 1 ∧ (∀ x ∈ T, η ≤ l2Norm (M x *ᵥ w)) ∧ #S * η ^ 2 ≤ #T := by
  classical
  let Large (x : X) (j : k) := η * l2Norm (h j) < l2Norm (M x *ᵥ h j)
  have : Nonempty k := not_isEmpty_iff.1 fun _ => (pow_pos hη 2).not_ge (by simpa using large _ hS.choose_spec)
  obtain ⟨j, -, most⟩ := exists_max_image univ (fun j => #{x ∈ S | Large x j}) univ_nonempty
  have markov (x) (hx : x ∈ S) : η ^ 2 / 2 ≤ ∑ j, if Large x j then l2Norm (h j) ^ 2 else 0 := by
    have : ∑ j, l2Norm (M x *ᵥ h j) ^ 2 ≤
        ∑ j, ((if Large x j then l2Norm (h j) ^ 2 else 0) + η ^ 2 * l2Norm (h j) ^ 2) := by
      refine sum_le_sum fun j _ => ?_
      split_ifs with hj
      · exact (pow_le_pow_left₀ (l2Norm_nonneg _) (hM x _) 2).trans (le_add_of_nonneg_right (by positivity))
      · rw [zero_add, ← mul_pow]
        exact pow_le_pow_left₀ (l2Norm_nonneg _) (not_lt.1 hj) 2
    rw [sum_add_distrib, ← mul_sum] at this
    linarith [large x hx, mul_le_mul_of_nonneg_left short (sq_nonneg η)]
  have many : #S * (η ^ 2 / 2) ≤ #{x ∈ S | Large x j} * (1 / 2) := calc
    _ ≤ ∑ x ∈ S, ∑ j, if Large x j then l2Norm (h j) ^ 2 else 0 := by simpa using sum_le_sum markov
    _ ≤ ∑ j', #{x ∈ S | Large x j} * l2Norm (h j') ^ 2 := sum_comm.trans_le <| sum_le_sum fun j' _ => by
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (most j' (mem_univ _))) (sq_nonneg _)
    _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left short (Nat.cast_nonneg _)
  have pos : 0 < l2Norm (h j) := l2Norm_pos.2 fun zero => by
    have : (0 : ℝ) < #S := Nat.cast_pos.2 hS.card_pos
    exact (many.trans_eq (by simp [Large, zero])).not_gt (show 0 < #S * (η ^ 2 / 2) by positivity)
  refine ⟨(l2Norm (h j))⁻¹ • h j, {x ∈ S | Large x j}, ?_, fun x hx => ?_, by linarith⟩
  · rw [l2Norm_real_smul, abs_of_pos (inv_pos.2 pos), inv_mul_cancel₀ pos.ne']
  · rw [mulVec_smul, l2Norm_real_smul, abs_of_pos (inv_pos.2 pos), le_inv_mul_iff₀ pos, mul_comm]
    exact (mem_filter.1 hx).2.le

private theorem l2Norm_mulVec_le_self {H : Matrix m k ℝ} (h : H.frobeniusNorm ≤ 1) (v : k → ℝ) :
    l2Norm (H *ᵥ v) ≤ l2Norm v :=
  (l2Norm_mulVec_le_frobeniusNorm H v).trans (mul_le_of_le_one_left (l2Norm_nonneg v) h)

/-- The loss in Lemma 9.2, in terms of the size of the matrices. -/
private theorem loss_le [Nonempty m] {L : ℝ} (hη : 0 < η) (hη1 : 1 ≤ (η ^ 2)⁻¹) (hL : 0 ≤ L) (hk : card k ≤ card m) :
    2 / η ^ 4 * exp (log (card (Slot m k)) / η ^ 2 * (log (card (Slot m k)) + 2 * (η ^ 2)⁻¹ * L)) ≤
      exp (12 / η ^ 4 * (log (2 * card m) * (log (2 * card m) + L))) := by
  have hm : (1 : ℝ) ≤ card m := Nat.one_le_cast.2 Fintype.card_pos
  have hk : (card k : ℝ) ≤ card m := Nat.cast_le.2 hk
  have slots : log (card (Slot m k)) ≤ 2 * log (2 * card m) := by
    refine (log_le_log (Nat.cast_pos.2 Fintype.card_pos) ?_).trans_eq (by simpa using log_pow (2 * card m) 2 :
      log ((2 * card m) ^ 2) = _)
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_unit]
    push_cast
    nlinarith
  have lower : 1 / 2 ≤ log (2 * card m) := by
    linarith [one_sub_inv_le_log_of_pos two_pos, log_le_log two_pos (by linarith : (2 : ℝ) ≤ 2 * card m)]
  have slots0 := log_natCast_nonneg (card (Slot m k))
  generalize log (2 * card m) = ℓ at *
  generalize log (card (Slot m k)) = d at *
  have hℓ : 0 ≤ ℓ := by linarith
  calc _ ≤ exp (8 * (ℓ * (ℓ + L)) / η ^ 4) * exp (2 * ℓ / η ^ 2 * ((η ^ 2)⁻¹ * (2 * ℓ) + 2 * (η ^ 2)⁻¹ * L)) := by
        gcongr
        · exact le_trans (by gcongr; nlinarith) ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))
        · exact slots.trans (le_mul_of_one_le_left (by positivity) hη1)
    _ = _ := by
        rw [← exp_add]
        congr 1
        field_simp
        ring

/-- Proposition 10.1, when all the traces have the same sign `σ`. -/
private theorem exists_common_direction_of_sign [Fintype X] [Nonempty X] {H : X → Matrix m k ℝ} {H' : X → Matrix k m ℝ}
    {L σ : ℝ} (hσ : σ ^ 2 = 1) (hη : 0 < η) (hk : card k ≤ card m) (quadratic : IsQuadratic (fun x => H x * H' x) L 1)
    (hH : ∀ x, (H x).frobeniusNorm ≤ 1) (hH' : ∀ x, (H' x).frobeniusNorm ≤ 1)
    (large : ∀ x, 1600 * η ≤ σ * (H x * H' x * (H x * H' x)).trace) :
    ∃ (w : m → ℝ) (T : Finset X), l2Norm w = 1 ∧ (∀ x ∈ T, η ≤ l2Norm ((H x * H' x) *ᵥ w)) ∧
      2 * card X ≤ exp (12 / η ^ 4 * (log (2 * card m) * (log (2 * card m) + L))) * #T := by
  classical
  obtain ⟨τ, hτ⟩ := exists_trace_test H H' hσ
  have unit (x) := encode_unit (hH x) (hH' x)
  have value (x) : 100 * η ≤
      encode (H x) (H' x) ⬝ᵥ of (halfLoop k ((σ / 4) • (H x * H' x))) *ᵥ encode (H x) (H' x) := by
    rw [trace_test_value, Matrix.smul_mul, trace_smul, smul_eq_mul]
    linarith [large x]
  have hη1 : η ≤ 1 := by linarith [(value _).trans (hτ.value_le unit (Classical.arbitrary X))]
  have copies : 1 ≤ (η ^ 2)⁻¹ := (one_le_inv₀ (by positivity)).2 (pow_le_one₀ hη.le hη1)
  have quiet := ((quadratic.smul (σ / 4)).mono le_rfl (ω' := 1) (by linarith)).average_real zero_le_one copies
  rw [one_div, inv_inv] at quiet
  obtain ⟨y, S, good, many⟩ := exists_guess hτ unit hη hη1 (isQuadratic_halfLoop quiet (sq_nonneg η)) value
  have hS : S.Nonempty := nonempty_iff_ne_empty.2 fun empty =>
    (mul_pos (Nat.cast_pos.2 Fintype.card_pos) (pow_pos hη 2)).not_ge (many.trans_eq (by simp [empty]))
  obtain ⟨w, T, hw, hT, most⟩ := exists_large_column (M := fun x => H x * H' x)
    (h := column (encode (H y) (H' y))) hS hη
    (fun x v => mulVec_mulVec v (H x) (H' x) ▸ (l2Norm_mulVec_le_self (hH x) _).trans (l2Norm_mulVec_le_self (hH' x) v))
    (by
      have small := pow_le_one₀ (n := 2) (H y).frobeniusNorm_nonneg (hH y)
      simp only [frobeniusNorm_sq_eq_sum_cols, l2Norm_sq_real, column, encode, div_pow, ← sum_div] at small ⊢
      linarith)
    fun x hx => (good x hx).trans <| (halfLoop_norm _ _).trans_le <| sum_le_sum fun j _ => by
      rw [dotProduct_self_eq_l2Norm_sq, smul_mulVec, l2Norm_real_smul, mul_pow, sq_abs]
      exact mul_le_of_le_one_left (sq_nonneg _) (by linarith)
  have : Nonempty m := not_isEmpty_iff.1 fun _ => by simp [l2Norm_def] at hw
  refine ⟨w, T, hw, hT,
    le_trans ?_ (mul_le_mul_of_nonneg_right (loss_le hη copies quadratic.nonneg hk) (Nat.cast_nonneg _))⟩
  rw [mul_assoc, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_right many (sq_nonneg η), mul_le_mul_of_nonneg_left most
    (exp_pos (log (card (Slot m k)) / η ^ 2 * (log (card (Slot m k)) + 2 * (η ^ 2)⁻¹ * L))).le]

/-- **Proposition 10.1.** Let `M x = H x * H' x` be a quadratic family in which every `M x ^ 2` has a large trace. Then
there is one direction in which `M x` is large for many `x`. -/
theorem exists_common_direction : ∃ K : ℝ, 1 ≤ K ∧
    ∀ {X m k : Type} [Fintype m] [Fintype k] {H : X → Matrix m k ℝ} {H' : X → Matrix k m ℝ} {b L : ℝ} [Fintype X]
      [Nonempty X], 0 < b → card k ≤ card m → IsQuadratic (fun x => H x * H' x) L 1 →
      (∀ x, (H x).frobeniusNorm ≤ 1) → (∀ x, (H' x).frobeniusNorm ≤ 1) →
      (∀ x, b ≤ |(H x * H' x * (H x * H' x)).trace|) →
      ∃ (w : m → ℝ) (S : Finset X), l2Norm w = 1 ∧ (∀ x ∈ S, b / K ≤ l2Norm ((H x * H' x) *ᵥ w)) ∧
        card X ≤ exp (K / b ^ 4 * (log (2 * card m) * (log (2 * card m) + L))) * S.card := by
  classical
  refine ⟨12 * 1600 ^ 4, by norm_num, fun {X m k} _ _ {H H' b L} _ _ hb hk quadratic hH hH' large => ?_⟩
  let t (x : X) := (H x * H' x * (H x * H' x)).trace
  obtain ⟨σ, hσ, half⟩ : ∃ σ : ℝ, σ ^ 2 = 1 ∧ card X ≤ 2 * card {x // b ≤ σ * t x} := by
    have : card X ≤ #{x | b ≤ 1 * t x} + #{x | b ≤ -1 * t x} :=
      (card_le_card fun x _ => by simpa using le_abs.1 (large x)).trans (card_union_le _ _)
    simp only [Fintype.card_subtype]
    obtain h | h := le_total #{x | b ≤ 1 * t x} #{x | b ≤ -1 * t x}
    exacts [⟨-1, by norm_num, by omega⟩, ⟨1, by norm_num, by omega⟩]
  have : Nonempty {x // b ≤ σ * t x} := Fintype.card_pos_iff.1 (by have := Fintype.card_pos (α := X); omega)
  obtain ⟨w, T, hw, hT, many⟩ := exists_common_direction_of_sign (X := {x // b ≤ σ * t x}) (η := b / 1600) hσ
    (by positivity) hk (quadratic.comp Subtype.val) (hH ·) (hH' ·) fun x => le_trans (by linarith) x.2
  refine ⟨w, T.map ⟨_, Subtype.val_injective⟩, hw, fun x hx => ?_, ?_⟩
  · obtain ⟨x, hx', rfl⟩ := mem_map.1 hx
    exact le_trans (div_le_div_of_nonneg_left hb.le (by norm_num) (by norm_num)) (hT x hx')
  · rw [card_map, ← div_div_eq_mul_div, ← div_pow]
    exact le_trans (by exact_mod_cast half) many

end ThreeQueryLCC
