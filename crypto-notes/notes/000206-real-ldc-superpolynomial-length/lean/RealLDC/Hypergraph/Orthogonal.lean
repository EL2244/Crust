import RealLDC.Components
import RealLDC.Shrinking
import RealLDC.Walk

/-!
# Incomparable sets are nearly orthogonal (Section 9, Step 1 and the start of Step 2)

A correlation between the components of `I` and `J` would let the walk find a common direction in a block of `I ∪ J`, and
the shrinking has left none.
-/

noncomputable section

namespace RealLDC

open Finset Matrix
open scoped BigOperators ComplexOrder MatrixOrder

/-! ## The allowed dimensions -/

/-- Equation (7.3). Up to a factor `q D`, a set of `s` queries may have this many directions. -/
def allowed (b : ℝ) (ℓ s : ℕ) : ℝ := b ^ ((2 * ℓ + 1) ^ (s - 1) - 1)

variable {b : ℝ} {ℓ s : ℕ}

theorem allowed_pos (hb : 1 ≤ b) (s : ℕ) : 0 < allowed b ℓ s := pow_pos (by linarith) _

theorem allowed_one : allowed b ℓ 1 = 1 := by simp [allowed]

theorem allowed_mono (hb : 1 ≤ b) : Monotone (allowed b ℓ) := fun _ _ h =>
  pow_le_pow_right₀ hb (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) (by omega)) 1)

theorem mul_allowed : b * allowed b ℓ s = b ^ (2 * ℓ + 1) ^ (s - 1) := by
  rw [allowed, ← pow_succ', Nat.sub_add_cancel (Nat.pow_pos (by omega))]

/-- Each level may be larger than the last by the factor that a walk of `2ℓ` steps loses. -/
theorem allowed_div_le (hb : 1 ≤ b) (hs : 1 ≤ s) {t : ℕ} (ht : s < t) :
    allowed b ℓ s / allowed b ℓ t ≤ ((b * allowed b ℓ s)⁻¹ ^ 2) ^ ℓ := by
  have succ : allowed b ℓ (s + 1) = allowed b ℓ s * (b * allowed b ℓ s) ^ (2 * ℓ) := by
    refine mul_left_cancel₀ (show b ≠ 0 by linarith) ?_
    rw [← mul_assoc, ← pow_succ', mul_allowed, mul_allowed, ← pow_mul, ← pow_succ, Nat.sub_add_cancel hs, Nat.add_sub_cancel]
  refine (div_le_div_of_nonneg_left (allowed_pos hb s).le (allowed_pos hb (s + 1)) (allowed_mono hb ht)).trans_eq ?_
  rw [succ, div_mul_cancel_left₀ (allowed_pos hb s).ne', ← pow_mul, inv_pow]

/-! ## A component, after the directions above it have been shrunk -/

variable {𝔽 : Type} [RCLike 𝔽] {k q : ℕ} {I J K : Finset (Fin q)}

section
variable {S : Finset (Fin q) → Mat 𝔽 k}

/-- The component of `I`, in the geometry that remains after the directions of `K` and the sets above it have been shrunk.
These are the paper's `F` and `G`. -/
def shrunk (S : Finset (Fin q) → Mat 𝔽 k) (K I : Finset (Fin q)) : Mat 𝔽 k := (T S K).sqrt * Y S I * (T S K).sqrt

theorem overlap_comm (S : Finset (Fin q) → Mat 𝔽 k) (I J) : overlap S I J = overlap S J I := by
  refine if_congr or_comm rfl ?_
  rw [union_comm, Matrix.mul_assoc, tr_mul_comm, ← Matrix.mul_assoc]

theorem sqrt_conj_le {A C : Mat 𝔽 k} (hC : C.PosDef) {c : ℝ} (h : A ≤ c • C⁻¹) : C.sqrt * A * C.sqrt ≤ c • 1 := by
  have cancel : C.sqrt * (C⁻¹ * C.sqrt) = 1 := by
    rw [mul_eq_one_comm, Matrix.mul_assoc, hC.posSemidef.sqrt_mul_self, nonsing_inv_mul _ hC.isUnit_det]
  refine ((posSemidef_sqrt C).isHermitian.conj_le_conj h).trans_eq ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, cancel]

variable (hS : ∀ I, (S I).PosSemidef)
include hS

theorem posSemidef_shrunk (K I) : (shrunk S K I).PosSemidef := by
  simpa [shrunk] using (posSemidef_Y hS I).mul_mul_conjTranspose_same (T S K).sqrt

theorem shrunk_le_one (h : I ⊂ K) : shrunk S K I ≤ 1 := by
  simpa [shrunk] using sqrt_conj_le (c := 1) (posDef_T hS K) (by simpa using Y_le_inv_T hS h)

theorem tr_shrunk_le (h : I ⊂ K) : tr (shrunk S K I) ≤ tr (B S I * Y S I) := by
  rw [shrunk, Matrix.mul_assoc, tr_mul_comm, Matrix.mul_assoc, (posDef_T hS K).posSemidef.sqrt_mul_self, tr_mul_comm (B S I)]
  exact tr_mul_le_tr_mul (posSemidef_Y hS I) (T_le_B hS h)

theorem tr_shrunk_mul : tr (shrunk S K I * shrunk S K J) = tr (Y S I * T S K * Y S J * T S K) := by
  conv_rhs => rw [← (posDef_T hS K).posSemidef.sqrt_mul_self, ← Matrix.mul_assoc, tr_mul_comm]
  simp only [shrunk, Matrix.mul_assoc]

end

/-! ## The walk bounds the overlaps -/

variable {E : Type} [Fintype E] {P : Finset (Fin q) → Setoid E} {S : E → Finset (Fin q) → Mat 𝔽 k} {κ d : ℝ}

/-- The bound from which the paper deduces (9.2), where `d = q D`. -/
theorem IsShrinking.expect_overlap_sq_le (h : IsShrinking P (allowed b ℓ) d S) (mono : Monotone P)
    (expands : ∀ I J, 2 ≤ #(I ∪ J) → Expands κ (P I) (P J) (P (I ∪ J))) (long : LongEnough κ (Fintype.card E) ℓ)
    (hb : 1 ≤ b) (hd : 0 ≤ d) (I J) : (𝔼 σ, overlap (S σ) I J) ^ 2 ≤ 2 * (d / b) ^ 2 := by
  wlog le : #J ≤ #I generalizing I J
  · simpa only [overlap_comm _ I J] using this J I (by omega)
  by_cases comparable : I ⊆ J ∨ J ⊆ I
  · simp [overlap, comparable, sq_nonneg]
  have hI : I ⊂ I ∪ J := ⟨subset_union_left, fun e => comparable (.inr (subset_union_right.trans e))⟩
  have hJ : J ⊂ I ∪ J := ⟨subset_union_right, fun e => comparable (.inl (subset_union_left.trans e))⟩
  have one : 1 ≤ #I := card_pos.2 (nonempty_iff_ne_empty.2 fun e => comparable (.inl (e ▸ empty_subset J)))
  have two : 2 ≤ #(I ∪ J) := lt_of_le_of_lt one (card_lt_card hI)
  have hA := allowed_pos (ℓ := ℓ) hb #I
  have b0 : 0 < b := by linarith
  have const {L} (hL : L ⊂ I ∪ J) : ConstOnBlocks (P L) fun σ => shrunk (S σ) (I ∪ J) L := fun σ τ e => by
    simp only [shrunk, h.const_Y mono L e, h.const_T mono _ (mono hL.1 e)]
  have dimension {L} (hL : L ⊂ I ∪ J) (le : #L ≤ #I) : 𝔼 σ, tr (shrunk (S σ) (I ∪ J) L) ≤ d * allowed b ℓ #I :=
    ((expect_le_expect fun σ _ => tr_shrunk_le (h.posSemidef σ) hL).trans (h.dimension L)).trans
      (mul_le_mul_of_nonneg_left (allowed_mono hb le) hd)
  have share (σ) : avg (P (I ∪ J)) (fun τ => shrunk (S τ) (I ∪ J) I) σ ≤ ((b * allowed b ℓ #I)⁻¹ ^ 2) ^ ℓ • 1 := by
    have spread := (sqrt_conj_le (posDef_T (h.posSemidef σ) _) (h.spread I _ two hI σ)).trans
      (smul_le_smul_of_nonneg_right (allowed_div_le hb one (card_lt_card hI)) zero_le_one)
    rw [mul_avg_mul] at spread
    exact (avg_congr fun τ e => by simp only [shrunk, h.const_T mono _ e]).trans_le spread
  have psd (L σ) := posSemidef_shrunk (h.posSemidef σ) (I ∪ J) L
  calc _ = corr (fun σ => shrunk (S σ) (I ∪ J) I) (fun σ => shrunk (S σ) (I ∪ J) J) ^ 2 := by
        simp only [corr, overlap, ite_eq_right comparable, tr_shrunk_mul (h.posSemidef _)]
    _ ≤ _ := (expands I J two).corr_sq_le long (psd I) (fun σ => shrunk_le_one (h.posSemidef σ) hI) (const hI)
        (psd J) (fun σ => shrunk_le_one (h.posSemidef σ) hJ) (const hJ) (by positivity) share
    _ ≤ 2 * (b * allowed b ℓ #I)⁻¹ ^ 2 * (d * allowed b ℓ #I) * (d * allowed b ℓ #I) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (dimension hI le_rfl) (by positivity)) (dimension hJ le)
          (expect_nonneg fun σ _ => tr_nonneg (psd J σ)) (by positivity)
    _ = _ := by field_simp

/-- If `b ≥ 64 · 4^q · d`, all the components of nine edges in ten are nearly orthogonal, in the sense of (8.1). -/
theorem IsShrinking.pr_nearly_orthogonal [Nonempty E] (h : IsShrinking P (allowed b ℓ) d S) (mono : Monotone P)
    (expands : ∀ I J, 2 ≤ #(I ∪ J) → Expands κ (P I) (P J) (P (I ∪ J))) (long : LongEnough κ (Fintype.card E) ℓ)
    (hb : 1 ≤ b) (hd : 0 ≤ d) (large : 64 * 4 ^ q * d ≤ b) :
    9 / 10 ≤ ℙ σ : E, ∑ I, ∑ J, overlap (S σ) I J ≤ 1 / 4 := by
  have b0 : 0 < b := by linarith
  have pair (I J) : 𝔼 σ, overlap (S σ) I J ≤ 3 / 2 * (d / b) :=
    le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
      ((h.expect_overlap_sq_le mono expands long hb hd I J).trans (by linarith [sq_nonneg (d / b)]))
  have mean : 𝔼 σ, ∑ I, ∑ J, overlap (S σ) I J ≤ 4 ^ q * (3 / 2 * (d / b)) := by
    simp only [expect_sum_comm]
    refine (sum_le_sum fun I _ => sum_le_sum fun J _ => pair I J).trans_eq ?_
    rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
    simp [mul_assoc]
  have small : 64 * 4 ^ q * (d / b) ≤ 1 := by rwa [← mul_div_assoc, div_le_one b0]
  have markov := (unif E).pr_gt_le (φ := fun σ => ∑ I, ∑ J, overlap (S σ) I J) (c := 1 / 4)
    (fun σ => sum_nonneg fun I _ => sum_nonneg fun J _ => overlap_nonneg (h.posSemidef σ) I J) (by norm_num)
  simp only [← not_le, Law.pr_not, ex_unif_eq_expect] at markov
  linarith

end RealLDC
