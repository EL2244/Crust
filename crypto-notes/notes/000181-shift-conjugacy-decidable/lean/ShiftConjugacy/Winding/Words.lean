import ShiftConjugacy.Winding.Multiplication
/-!
# The residues of a word P acting on a matrix N

Cut off at a high degree, the Toeplitz matrix of P is invertible, so it is one step. After that step a nilpotent block
is left at the far end, among the highest levels, and this block depends on P alone. The short cycles of the step see
only the low degrees of N. So the residue modulo k depends on N only modulo t^(k+2), and not at all if P is congruent
to I.
-/
namespace ShiftConjugacy.Companion
open PowerSeries Matrix Finset Filter SignGyration
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {D E q k : ℕ} {N N' M P Q : SeriesMatrix ι}

/-- Multiply by P, and restore the constant term I by column operations. -/
def act (P N : SeriesMatrix ι) : SeriesMatrix ι := P * N * atZero P⁻¹

theorem Normal.one : Normal (1 : SeriesMatrix ι) := ⟨.one, atZero_one⟩

theorem Normal.act (h : Normal N) (hP : Word polys P) : Normal (act P N) :=
  ⟨(hP.matrixIn.mul h.polynomial).mul polys_atZero, by
    rw [Companion.act, atZero_mul, atZero_mul, h.const, mul_one, atZero_atZero, ← atZero_mul, hP.mul_inv, atZero_one]⟩

theorem mul_eq_act (hP : Word polys P) : P * N = act P N * atZero P := by
  rw [act, mul_assoc (P * N), ← atZero_mul, hP.inv_mul, atZero_one, mul_one]

theorem act_eq (hP : Word polys P) (h : P * N = N' * atZero P) : act P N = N' := by
  rw [act, h, mul_assoc, ← atZero_mul, hP.mul_inv, atZero_one, mul_one]

theorem act_mul : act (P * Q) N = act P (act Q N) := by simp only [act, Matrix.mul_inv_rev, atZero_mul, mul_assoc]

theorem act_one : act 1 N = N := by simp [act]

/-! ## The near end and the far end -/

/-- Sizes that are large enough for P and N. -/
structure Large (P N : SeriesMatrix ι) (D E : ℕ) : Prop where
  le : D ≤ E
  source : DegreeLT (D + 1) N
  target : DegreeLT (E + 1) (act P N)
  product : DegreeLT E (P * monomials D ι)
  equiv : IsEquivalence (companion E (act P N)) (companion D N) (toeplitz E D P)

/-- Multiplication by a word is an equivalence, because its inverse is polynomial too. -/
theorem eventually_large (hP : Word polys P) (hN : Normal N) : ∀ᶠ D in atTop, ∀ᶠ E in atTop, Large P N D E := by
  have hN' := hN.act hP
  have deg {P : SeriesMatrix ι} (hP : Word polys P) D :=
    eventually_degreeLT (hP.matrixIn.mul (polys_monomials (D := D)))
  obtain ⟨D₀, deg₀⟩ := (eventually_degreeLT hN'.polynomial).exists
  filter_upwards [eventually_degreeLT hN.polynomial, deg hP.inv D₀] with D degN back
  filter_upwards [eventually_ge_atTop D, eventually_ge_atTop D₀, deg hP D] with E le le₀ forth
  obtain ⟨F, le', back'⟩ := ((eventually_ge_atTop D).and (deg hP.inv E)).exists
  have degN := degN.mono D.le_succ
  obtain ⟨S, l, right⟩ := (hasResidue_lengthen (deg₀.mono D₀.le_succ) le₀).equiv
  obtain ⟨S', l', left⟩ := (hasResidue_lengthen degN le').equiv
  have inverse := companion_mul_toeplitz hN' hN (by rw [mul_eq_act hP.inv, ← act_mul, hP.inv_mul, act_one])
    (deg₀.mono D₀.le_succ) back
  refine ⟨le, degN, deg₀.mono (by omega), forth,
    isEquivalence_of_inverses (S' := S' * toeplitz F E P⁻¹) (l := l) (l' := l')
      (companion_mul_toeplitz hN hN' (mul_eq_act hP) degN forth) (intertwine_mul inverse right.BS) ?_ ?_⟩
  · rw [← Matrix.mul_assoc, toeplitz_comp _ (.inl back), hP.mul_inv, right.RS]
  · rw [Matrix.mul_assoc, toeplitz_comp _ (.inl forth), hP.inv_mul, left.SR]

/-- The class of the one step. -/
def nearEnd (E : ℕ) (P N : SeriesMatrix ι) : ∀ k, ZMod k :=
  stepClass (levels E ι) (levels E ι) (toeplitz E E P) (toeplitz E E P⁻¹ * companion E (act P N))

/-- The matrix that is reached by that step. -/
def afterStep (E : ℕ) (P N : SeriesMatrix ι) : Matrix (Fin E × ι) (Fin E × ι) ℤ :=
  toeplitz E E P⁻¹ * companion E (act P N) * toeplitz E E P

theorem toeplitz_mul_inv (hP : Word polys P) : toeplitz E E P * toeplitz E E P⁻¹ = 1 := by
  rw [toeplitz_comp _ (.inr le_rfl), hP.mul_inv, toeplitz_one_self]

/-- Only its edges to level 0 depend on N. -/
theorem afterStep_congr (p r : Fin E × ι) (high : 0 < r.1.1) : afterStep E P M p r = afterStep E P N p r := by
  simp only [afterStep, Matrix.mul_apply]
  refine sum_congr rfl fun s _ => ?_
  by_cases zero : s.1.1 = 0
  · rw [toeplitz_apply P, ite_eq_right (by omega), mul_zero, mul_zero]
  · simp only [companion_apply, ite_eq_right zero]

/-- Without its levels from D on, it is the companion matrix of N. -/
theorem Large.forget (h : Large P N D E) (hP : Word polys P) :
    IsEquivalence (afterStep E P N) (companion D N) (inclusion (widen h.le ι))ᵀ := by
  have back := HasResidue.step (levels E ι) (levels E ι) (A := afterStep E P N) (B := companion E (act P N))
    (mul_assoc ..).symm (by rw [mul_assoc, toeplitz_mul_inv hP, mul_one])
  rw [← toeplitz_one, ← hP.inv_mul, ← toeplitz_comp _ (.inr le_rfl)]
  exact back.equiv.trans h.equiv

/-- So the residues of P are those of the step, plus those of forgetting the high levels. -/
theorem Large.multiplies (h : Large P N D E) (hP : Word polys P) (hN : Normal N) {w : ∀ k, ZMod k}
    (far : HasResidue (levels E ι) (levels D ι) (afterStep E P N) (companion D N) (inclusion (widen h.le ι))ᵀ w) :
    Multiplies N (act P N) P (nearEnd E P N + w) := by
  have step := HasResidue.step (levels E ι) (levels E ι) (A := companion E (act P N)) (R := toeplitz E E P)
    (S := toeplitz E E P⁻¹ * companion E (act P N)) (by rw [← mul_assoc, toeplitz_mul_inv hP, one_mul]) rfl
  have both := step.trans far
  rw [← toeplitz_one, toeplitz_comp _ (.inr le_rfl), mul_one] at both
  exact .of_sizes hN (hN.act hP) hP.matrixIn (mul_eq_act hP) h.source h.target h.product both

/-- **The far end contributes the same residues, whatever matrix P acts on.** -/
theorem exists_farEnd (hP : Word polys P) (hN : Normal N) (hM : Normal M) :
    ∃ E w, Multiplies N (act P N) P (nearEnd E P N + w) ∧ Multiplies M (act P M) P (nearEnd E P M + w) := by
  obtain ⟨D, pos, largeN, largeM⟩ :=
    ((eventually_gt_atTop 0).and ((eventually_large hP hN).and (eventually_large hP hM))).exists
  obtain ⟨E, largeN, largeM⟩ := (largeN.and largeM).exists
  obtain ⟨w, far⟩ := exists_hasResidue (levels E ι) ((widen largeN.le ι).trans (levels E ι)) (largeN.forget hP)
  have last (p r) (high : r ∉ Set.range (widen largeN.le ι)) : levels E ι (widen largeN.le ι p) < levels E ι r := by
    rw [mem_range_widen] at high
    have := Nat.mul_le_mul_left (Fintype.card ι) (show p.1 + 1 ≤ r.1.1 by omega)
    change number ι p.2 + Fintype.card ι * p.1 < number ι r.2 + Fintype.card ι * r.1
    linarith [number_lt p.2, Nat.zero_le (number ι r.2)]
  refine ⟨E, w, largeN.multiplies hP hN far, largeM.multiplies hP hM (far.of_same_block last (largeM.forget hP).AR ?_)⟩
  exact fun p _ r high => afterStep_congr p r (by rw [mem_range_widen] at high; omega)

/-! ## The residues of a word -/

/-- The residues of the word P at the matrix N. They exist by `multiplies_turn`, and are unique. -/
def turn (P N : SeriesMatrix ι) : ∀ k, ZMod k := Classical.epsilon (Multiplies N (act P N) P)

theorem multiplies_turn (hP : Word polys P) (hN : Normal N) : Multiplies N (act P N) P (turn P N) :=
  let ⟨_, _, h, _⟩ := exists_farEnd hP hN hN; Classical.epsilon_spec ⟨_, h⟩

theorem turn_mul (hP : Word polys P) (hQ : Word polys Q) (hN : Normal N) :
    turn (P * Q) N = turn P (act Q N) + turn Q N :=
  (multiplies_turn (hP.mul hQ) hN).unique <| by
    rw [act_mul]; exact (multiplies_turn hQ hN).trans (multiplies_turn hP (hN.act hQ))

theorem turn_one (hN : Normal N) : turn 1 N = 0 := by simpa [act_one] using turn_mul .one .one hN

theorem turn_eq_of_nearEnd (hP : Word polys P) (hN : Normal N) (hM : Normal M)
    (h : ∀ E, nearEnd E P N k = nearEnd E P M k) : turn P N k = turn P M k := by
  obtain ⟨E, w, one, other⟩ := exists_farEnd hP hN hM
  rw [(multiplies_turn hP hN).unique one, (multiplies_turn hP hM).unique other, Pi.add_apply, Pi.add_apply, h]

/-- A Toeplitz matrix does not climb, and a companion matrix climbs by one level. -/
theorem climbsSlowly (E : ℕ) (P Q N : SeriesMatrix ι) :
    ClimbsSlowly (·.1.1) (toeplitz E E P) (toeplitz E E Q * companion E N) := by
  refine ⟨fun p r lt => by rw [toeplitz_apply, ite_eq_right (by omega)], fun p r lt => sum_eq_zero fun s _ => ?_⟩
  simp only [toeplitz_apply, companion_apply]
  split_ifs <;> first | omega | simp

/-- Congruence modulo t^q. -/
def Agree (q : ℕ) (N M : SeriesMatrix ι) : Prop := ∀ i j, X ^ q ∣ (N - M) i j

namespace Agree

section
omit [Fintype ι] [DecidableEq ι]

theorem refl (N : SeriesMatrix ι) : Agree q N N := by simp [Agree]

theorem symm (h : Agree q N M) : Agree q M N := fun i j => dvd_sub_comm.1 (h i j)

theorem trans (h : Agree q N M) (h' : Agree q M N') : Agree q N N' := fun i j => by simpa using dvd_add (h i j) (h' i j)

theorem coeff_eq (h : Agree q N M) {d : ℕ} (hd : d < q) (i j : ι) : coeff d (N i j) = coeff d (M i j) :=
  coeff_congr (h i j) hd

end

theorem mul (h : Agree q N M) (P Q : SeriesMatrix ι) : Agree q (P * N * Q) (P * M * Q) := fun i j => by
  rw [← sub_mul, ← mul_sub]
  exact dvd_sum fun _ _ => (dvd_sum fun _ _ => (h _ _).mul_left _).mul_right _

end Agree

/-- **The residue modulo k depends only on the short edges of N.** -/
theorem turn_congr (hP : Word polys P) (hN : Normal N) (hM : Normal M) (h : Agree (k + 2) N M) :
    turn P N k = turn P M k := by
  refine turn_eq_of_nearEnd hP hN hM fun E => stepClass_of_levels (climbsSlowly ..) (climbsSlowly ..) fun p r le => ?_
  refine ⟨rfl, sum_congr rfl fun s _ => ?_⟩
  simp only [toeplitz_apply, companion_apply]
  by_cases low : s.1.1 ≤ p.1
  · exact congrArg _ (ite_congr rfl (fun _ => by rw [act, act, (h.mul _ _).coeff_eq (by omega)]) fun _ => rfl)
  · rw [ite_eq_right low, zero_mul, zero_mul]

/-- **If P is congruent to I, it does not depend on N at all.** On the short cycles the step is the identity, and only
the far end is left. -/
theorem turn_of_congruent (hP : Word polys P) (h : Agree (k + 2) P 1) (hN : Normal N) : turn P N k = turn P 1 k := by
  suffices ∀ E N, nearEnd E P N k = 0 from turn_eq_of_nearEnd hP hN .one fun E => by rw [this, this]
  intro E N
  rw [nearEnd, stepClass_of_levels (climbsSlowly ..) (climbsSlowly E 1 P⁻¹ (act P N)) fun p r le => ⟨?_, rfl⟩,
    toeplitz_one_self, stepClass_one, Pi.zero_apply]
  rw [toeplitz_apply, toeplitz_apply, h.coeff_eq (by omega)]

end
end ShiftConjugacy.Companion
