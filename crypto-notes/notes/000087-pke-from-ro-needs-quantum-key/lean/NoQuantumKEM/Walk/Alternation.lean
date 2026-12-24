import NoQuantumKEM.Walk.Move
import NoQuantumKEM.Walk.Spectral

/-!
# Alternating measurements repair the key

Lemma 7.4, for exact measurements of two projections `P` and `P'`. By Jordan's lemma the space splits into planes, in
each of which the projections are two lines at some angle `φ`. The measurements bounce the key among these lines and
their perpendiculars (Figure 2 of the paper), and each changes the outcome of the last with probability `sin² φ`.

We do not need the planes themselves. The operator `(P - P')²` acts on each as the number `sin² φ`, so a function of it
gives each plane a weight, and we can follow the weights in all the planes at once.
-/

noncomputable section
namespace NoQuantumKEM
open Matrix Finset Shared.Quantum
open scoped ComplexOrder

variable {W : Register} {P P' : Op W}

/-! ## Measuring a projection -/

/-- The projection that belongs to the outcome `b` of measuring `P`. -/
def side (P : Op W) (b : Bool) : Op W := bif b then P else 1 - P

/-- The exact measurement of `P`. -/
def measuring (P : Op W) : YesNo W := fun b ρ => side P b * ρ * side P b

theorem isProjection_side (hP : IsStarProjection P) : ∀ b, IsStarProjection (side P b) := Bool.rec hP.one_sub hP

theorem sum_side (P : Op W) : ∑ b, side P b = 1 := by simp [side]

theorem isInstrument_measuring (hP : IsStarProjection P) : IsInstrument (measuring P) := by
  have kraus :=
    isInstrument_kraus (K := side P) (by simp only [(isProjection_side hP _).conjTranspose_mul_self, sum_side])
  simp only [(isProjection_side hP _).conjTranspose_eq] at kraus
  exact kraus

/-! ## Weights on the lines -/

/-- The squared sine of the angle between two projections. -/
def sineSq (P P' : Op W) : Op W := (P - P') * (P - P')

theorem sineSq_comm (P P' : Op W) : sineSq P' P = sineSq P P' := by rw [sineSq, ← neg_sub, neg_mul_neg, sineSq]

/-- The state that puts the weight `g (sin² φ)` on one line in each plane: that of the outcome `b` of `P`. -/
def onLine (P P' : Op W) (b : Bool) (g : ℝ → ℝ) : Op W := cfc g (sineSq P P') * side P b

/-- If a measurement of `P` fails and `P'` is measured in between, the next succeeds with this probability. -/
def returnProb (s : ℝ) : ℝ := 2 * s * (1 - s)

variable (hP : IsStarProjection P) (hP' : IsStarProjection P')
include hP hP'

theorem isEffect_sineSq : IsEffect (sineSq P P') := by
  have sine := posSemidef_conjTranspose_mul_self (P - P')
  have cosine := posSemidef_conjTranspose_mul_self (P - (1 - P'))
  rw [conjTranspose_sub, hP.conjTranspose_eq] at sine cosine
  rw [hP'.conjTranspose_eq] at sine
  rw [hP'.one_sub.conjTranspose_eq, show (P - (1 - P')) * (P - (1 - P')) = 1 - sineSq P P' by
    simp only [sineSq, mul_sub, sub_mul, mul_one, one_mul, hP.mul_self, hP'.mul_self]; abel] at cosine
  exact ⟨sine, cosine⟩

theorem isHermitian_sineSq : (sineSq P P').IsHermitian := (isEffect_sineSq hP hP').posSemidef.isHermitian

theorem eigenvalues_sineSq_mem_Icc : ∀ i, (isHermitian_sineSq hP hP').eigenvalues i ∈ Set.Icc 0 1 :=
  (isEffect_iff_eigenvalues _).1 (isEffect_sineSq hP hP')

/-- Neither measurement takes the key out of its plane. -/
theorem side_mul_cfc (b : Bool) (g : ℝ → ℝ) : side P b * cfc g (sineSq P P') = cfc g (sineSq P P') * side P b := by
  refine ((isHermitian_sineSq hP hP').commute_cfc (?_ : sineSq P P' * side P b = side P b * sineSq P P') g).eq.symm
  cases b <;>
    simp only [side, sineSq, Bool.cond_true, Bool.cond_false, mul_sub, sub_mul, mul_one, one_mul, mul_assoc, hP.mul_self,
      hP'.mul_self, hP.mul_self_mul] <;> abel

theorem onLine_add (b : Bool) (f g : ℝ → ℝ) : onLine P P' b f + onLine P P' b g = onLine P P' b fun s => f s + g s := by
  rw [onLine, onLine, onLine, (isHermitian_sineSq hP hP').cfc_add, add_mul]

theorem posSemidef_onLine (b : Bool) {g : ℝ → ℝ} (nonneg : ∀ s ∈ Set.Icc 0 1, 0 ≤ g s) :
    (onLine P P' b g).PosSemidef := by
  have conjugated := ((isHermitian_sineSq hP hP').posSemidef_cfc fun i =>
    nonneg _ (eigenvalues_sineSq_mem_Icc hP hP' i)).mul_mul_conjTranspose_same (side P b)
  rwa [(isProjection_side hP b).conjTranspose_eq, side_mul_cfc hP hP', mul_assoc,
    (isProjection_side hP b).mul_self] at conjugated

/-- Each measurement has the same outcome as the previous one with probability `1 - sin² φ`. -/
theorem measuring_onLine (b b' : Bool) (g : ℝ → ℝ) :
    measuring P' b' (onLine P P' b g) = onLine P' P b' fun s => g s * if b = b' then 1 - s else s := by
  have hS := isHermitian_sineSq hP' hP
  have lines : side P' b' * (side P b * side P' b') =
      cfc (fun s : ℝ => if b = b' then 1 - s else s) (sineSq P' P) * side P' b' := by
    cases b <;> cases b' <;> simp only [reduceCtorEq, ite_true, ite_false, hS.cfc_sub, hS.cfc_one, hS.cfc_id] <;>
      simp only [side, sineSq, Bool.cond_true, Bool.cond_false, mul_sub, sub_mul, mul_one, one_mul, mul_assoc, hP.mul_self,
        hP'.mul_self] <;> abel
  rw [measuring, onLine, onLine, sineSq_comm, ← mul_assoc, side_mul_cfc hP' hP, hS.cfc_mul]
  simp only [mul_assoc, lines]

/-- Once a measurement of `P` has failed, the time until one succeeds is geometrically distributed. -/
theorem repair_onLine (R : ℕ) (g : ℝ → ℝ) :
    repair (measuring P) (measuring P') R (∑ b, measuring P' b (onLine P P' false g)) =
      onLine P P' true (fun s => g s * (1 - (1 - returnProb s) ^ R)) +
        ∑ b, measuring P' b (onLine P P' false fun s => g s * (1 - returnProb s) ^ R) := by
  induction R generalizing g with
  | zero =>
    simp only [repair, pow_zero, sub_self, mul_zero, mul_one, onLine, (isHermitian_sineSq hP hP').cfc_zero, zero_mul,
      zero_add]
  | succ R ih =>
    have again (b : Bool) : measuring P b (∑ b, measuring P' b (onLine P P' false g)) =
        onLine P P' b fun s => g s * bif b then returnProb s else 1 - returnProb s := by
      simp only [Fintype.sum_bool, ((isInstrument_measuring hP).hasKraus b).map_add, measuring_onLine hP hP',
        measuring_onLine hP' hP, onLine_add hP hP']
      exact congrArg _ (funext fun s => by cases b <;> simp [returnProb] <;> ring)
    rw [repair, again, again, ih, ← add_assoc, onLine_add hP hP']
    simp only [Bool.cond_true, Bool.cond_false, pow_succ', mul_assoc]
    exact congrArg (onLine P P' true · + _) (funext fun s => by ring)

/-! ## A rejected move -/

/-- The probability that a move is rejected and that `R + 1` attempts at repair all fail. -/
def lossProb (R : ℕ) (s : ℝ) : ℝ := s * (1 - s) * (1 - returnProb s) ^ R

omit hP hP' in
/-- The repair is slow if the two lines are very close, but then a rejection is correspondingly rare. -/
theorem lossProb_mem_Icc (R : ℕ) {s : ℝ} (hs : 0 ≤ s ∧ s ≤ 1) : lossProb R s ∈ Set.Icc (0 : ℝ) (1 / (2 * (R + 1))) := by
  have nonneg : 0 ≤ returnProb s := mul_nonneg (by linarith) (by linarith)
  have le_one : 0 ≤ 1 - returnProb s := by unfold returnProb; linarith [sq_nonneg (2 * s - 1)]
  rw [show lossProb R s = returnProb s * (1 - returnProb s) ^ R / 2 by unfold lossProb returnProb; ring]
  generalize returnProb s = p at nonneg le_one
  refine ⟨by positivity, (div_le_div_iff₀ two_pos (by positivity)).2 ?_⟩
  calc _ = 2 * ((p + R * p) * (1 - p) ^ R) := by ring
    _ ≤ 2 * ((1 + p) ^ R * (1 - p) ^ R) := by gcongr; linarith [one_add_mul_le_pow (by linarith : -2 ≤ p) R]
    _ ≤ 1 * 2 := by
      rw [← mul_pow]
      linarith [pow_le_one₀ (n := R) (by positivity : 0 ≤ (1 + p) * (1 - p)) (by linarith [sq_nonneg p])]

/-- Apart from failed repairs, a rejected key ends on the very line where it began. -/
theorem move_rejected (R : ℕ) :
    move (measuring P) (measuring P') (R + 1) false P - (P - P * P' * P) =
      ∑ b, measuring P' b (onLine P P' false (lossProb R)) - onLine P P' true (lossProb R) := by
  have first : measuring P' false P = onLine P' P false fun s => s := by
    simpa [onLine, side, (isHermitian_sineSq hP hP').cfc_one] using measuring_onLine hP hP' true false fun _ => 1
  have back : P - P * P' * P = onLine P P' true fun s => s := by
    simpa [onLine, (isHermitian_sineSq hP' hP).cfc_one, measuring, side, mul_sub, sub_mul, hP.mul_self] using
      measuring_onLine hP' hP false true fun _ => 1
  rw [move, first, back, repair, measuring_onLine hP' hP, measuring_onLine hP' hP, repair_onLine hP hP',
    sub_eq_sub_iff_add_eq_add, ← add_assoc, add_right_comm, add_comm, onLine_add hP hP', onLine_add hP hP']
  exact congrArg (_ + onLine P P' true ·) (funext fun s => by simp [lossProb]; ring)

/-- **Lemma 7.4.** Apply `Move` to the operator `P`. The accepted part is `P' P P'` by definition, and the rejected
part is nearly `P - P P' P`. -/
theorem traceDist_move_le {R : ℕ} (hR : 1 ≤ R) :
    traceDist (move (measuring P) (measuring P') R false P) (P - P * P' * P) ≤ P.trace.re / (2 * R) := by
  obtain ⟨R, rfl⟩ : ∃ R', R = R' + 1 := ⟨R - 1, by omega⟩
  have positive (b : Bool) := posSemidef_onLine hP hP' b fun _ hs => (lossProb_mem_Icc R hs).1
  have rare : (onLine P P' true (lossProb R)).trace.re ≤ 1 / (2 * (R + 1)) * P.trace.re :=
    expectation_cfc_le _ (fun i => (lossProb_mem_Icc R (eigenvalues_sineSq_mem_Icc hP hP' i)).2) hP.posSemidef
  -- No probability is lost, so what is left unrepaired has the same trace as what is missing.
  have total := (isInstrument_move (isInstrument_measuring hP) (isInstrument_measuring hP') (R + 1)).sum_trace P
  have accepted : (move (measuring P) (measuring P') (R + 1) true P).trace = (P * P' * P).trace := by
    change (P' * P * P').trace = _
    rw [trace_mul_cycle, hP'.mul_self, trace_mul_cycle P, hP.mul_self, trace_mul_comm]
  rw [Fintype.sum_bool, accepted] at total
  have same_trace := congrArg (·.trace.re) (move_rejected hP hP' R)
  simp only [trace_sub, eq_sub_of_add_eq' total, sub_self, Complex.zero_re, Complex.sub_re] at same_trace
  have distance :=
    traceNorm_sub_le (∑ b, measuring P' b (onLine P P' false (lossProb R))) (onLine P P' true (lossProb R))
  rw [((isInstrument_measuring hP').isChannel_sum.hasKraus.posSemidef (positive false)).traceNorm_eq,
    (positive true).traceNorm_eq, RCLike.re_to_complex, RCLike.re_to_complex] at distance
  rw [traceDist, move_rejected hP hP', Nat.cast_succ, ← one_div_mul_eq_div _ P.trace.re]
  linarith

end NoQuantumKEM
