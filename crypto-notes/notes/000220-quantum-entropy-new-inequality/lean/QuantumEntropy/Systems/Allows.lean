import QuantumEntropy.Systems.Norms

/-!
# Operators that allow few values (Lemma 4.2)

If F is a classical test, then ‖tr_X F F†‖ is the largest number of values of X that pass it together with any one value of the
other systems. The consequences of a bound on this number are the same for quantum operators, and involve no dimension.
-/

noncomputable section
namespace QuantumEntropy
open Shared.Quantum Matrix Finset
open scoped Kronecker ComplexOrder MatrixOrder
set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] [DecidableEq α] {d : α → Type} [∀ a, Fintype (d a)] [∀ a, DecidableEq (d a)] [∀ a, Nonempty (d a)]
variable {J X Y Z T : Finset α} {F G : Op (Config d)} {φ : Ket (Config d)} {k l : ℝ}

/-- ‖tr_X F F†‖ ≤ 2ᵏ: given the other systems, `F` allows at most 2ᵏ values of `X`. -/
def Allows (F : Op (Config d)) (X : Finset α) (k : ℝ) : Prop := traceOut X (F * Fᴴ) ≤ (2 ^ k : ℝ) • 1

theorem Allows.mono (h : Allows F X k) (le : k ≤ l) : Allows F X l :=
  le_trans h (smul_le_smul_of_nonneg_right (two_rpow_le le) zero_le_one)

theorem allows_one : Allows (1 : Op (Config d)) ∅ 0 := by simp [Allows, traceOut_empty]

theorem Allows.mul (hF : Allows F X k) (hG : Allows G Y l) (outside : ActsOn F Yᶜ) (apart : Disjoint X Y) :
    Allows (F * G) (X ∪ Y) (l + k) :=
  calc traceOut (X ∪ Y) (F * G * (F * G)ᴴ) = traceOut X (F * traceOut Y (G * Gᴴ) * Fᴴ) := by
        rw [traceOut_union apart, ← outside.traceOut_conj]
        simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ ≤ traceOut X (F * ((2 ^ l : ℝ) • 1) * Fᴴ) := traceOut_mono (mul_mul_conjTranspose_le hG F)
    _ = (2 ^ l : ℝ) • traceOut X (F * Fᴴ) := by rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, traceOut_smul]
    _ ≤ (2 ^ l : ℝ) • (2 ^ k : ℝ) • 1 := smul_le_smul_of_nonneg_left hF (two_rpow_pos l).le
    _ = (2 ^ (l + k) : ℝ) • 1 := by rw [smul_smul, two_rpow_mul]

/-! ## In coordinates -/

section
variable {A B R I : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R] [Fintype I]
  {x : Config d → A} {y : Config d → B} {r : Config d → R}

/-- Each column of `U` is a vector of two systems, and so a map from the second to the first. These maps, stacked. -/
def stack (U : Matrix (A × B) I ℂ) : Matrix (A × I) B ℂ := of fun p b => U (p.1, b) p.2

theorem frobeniusNorm_stack (U : Matrix (A × B) I ℂ) : (stack U).frobeniusNorm = U.frobeniusNorm := by
  simp only [frobeniusNorm_def, Fintype.sum_prod_type, stack, of_apply]
  exact congrArg _ (sum_congr rfl fun _ _ => sum_comm)

theorem Allows.opNorm_stack_le (hx : Reads x X) (hy : Reads y Y) (hr : Reads r (X ∪ Y)ᶜ) (apart : Disjoint X Y) {U : Op (A × B)}
    (allows : Allows (lift (fun z => (x z, y z)) r U) X k) : (stack U).opNorm ^ 2 ≤ 2 ^ k := by
  rw [← opNorm_transpose, ← (isCut Y hy (hx.pair hr)).lift_gram_le_iff (two_rpow_pos k).le]
  refine le_of_eq_of_le ?_ allows
  rw [conjTranspose_lift, (isCut (X ∪ Y) (hx.pair hy) hr).lift_mul,
    show (stack U)ᵀ * (stack U)ᵀᴴ = traceLeft (U * Uᴴ) from Matrix.ext fun _ _ => Fintype.sum_prod_type _]
  generalize U * Uᴴ = N
  refine Eq.trans ?_ ((isCut X hx (hy.pair hr)).traceOut_eq
    (of fun p q => N (p.1, p.2.1) (q.1, q.2.1) * (1 : Op R) p.2.2 q.2.2)).symm
  ext z z'
  by_cases e : r z = r z' <;> simp [lift_apply, traceLeft_apply, Matrix.one_apply, e]

theorem Allows.frobeniusNorm_le (h : IsCut J x r) {U : Op A} (allows : Allows (lift x r U) J k) :
    U.frobeniusNorm ^ 2 ≤ 2 ^ k := by
  rw [Allows, conjTranspose_lift, h.lift_mul, lift, h.traceOut_eq, traceLeft_kronecker] at allows
  rw [frobeniusNorm_sq_eq_re_trace, trace_mul_comm]
  simpa [lift_apply] using re_diag_le_of_le allows fun _ => Classical.arbitrary _

end

/-! ## The effect on a vector -/

/-- An operator on `J` that allows 2ᵏ values leaves at most `k` bits of max-entropy there. -/
theorem Allows.maxEntropyLE (allows : Allows F J k) (hF : ActsOn F J) (short : ‖φ‖₂ ≤ 1) : MaxEntropyLE (F *ᵥ φ) J k := by
  have h := isCut_restrict d J
  obtain ⟨M, rfl⟩ := h.exists_matrix φ
  obtain ⟨U, rfl⟩ := hF
  rw [h.norm_ofMatrix] at short
  rw [MaxEntropyLE, h.lift_mulVec, h.sumSchmidt_eq]
  exact (pow_le_pow_left₀ (traceNorm_nonneg _) ((traceNorm_mul_le_frobeniusNorm U M).trans
    (mul_le_of_le_one_right (frobeniusNorm_nonneg U) short)) 2).trans (allows.frobeniusNorm_le h)

/-- **Lemma 4.2**, as a bound on norms. After an operator that allows 2ᵏ values of `X`, joining `X` to other systems `Z` lowers
their min-entropy by at most `k`. -/
theorem Allows.minEntropyGE (allows : Allows F X k) (hF : ActsOn F (X ∪ Y)) (apart : Disjoint X Y)
    (outside : Disjoint (X ∪ Y) Z) (flat : MinEntropyGE φ Z l) : MinEntropyGE (F *ᵥ φ) (X ∪ Z) (l - k) := by
  obtain ⟨A, _, _, x, hx⟩ := exists_reads d X
  obtain ⟨B, _, _, y, hy⟩ := exists_reads d Y
  obtain ⟨C, _, _, z, hz⟩ := exists_reads d Z
  obtain ⟨R, _, _, r, hr⟩ := exists_reads d (X ∪ Y ∪ Z)ᶜ
  have cut := isCut (X ∪ Y) (hx.pair hy) (hz.pair hr)
  have before := isCut Z hz ((hx.pair hy).pair hr)
  have after := isCut (X ∪ Z) (hx.pair hz) (hy.pair hr)
  obtain ⟨U, rfl⟩ := cut.actsOn_iff.1 hF
  obtain ⟨M, rfl⟩ := cut.exists_matrix φ
  let w : Matrix C ((A × B) × R) ℂ := of fun c p => M p.1 (c, p.2)
  have chain : maxSchmidt (ofMatrix (fun c => (x c, y c)) (fun c => (z c, r c)) (U * M)) (X ∪ Z) ≤
      w.opNorm * (stack U).opNorm := by
    refine le_of_eq_of_le (Eq.trans (congrArg (maxSchmidt · _) ?_) (after.maxSchmidt_eq _)) (opNorm_chain_le' (stack U) w)
    exact funext fun _ => sum_congr rfl fun _ _ => mul_comm _ _
  rw [cut.lift_mulVec]
  exact sq_le_two_rpow_of_le_mul maxSchmidt_nonneg chain ((before.minEntropyGE_iff w).1 flat)
    (allows.opNorm_stack_le hx hy cut.right apart) (by linarith)

end QuantumEntropy
