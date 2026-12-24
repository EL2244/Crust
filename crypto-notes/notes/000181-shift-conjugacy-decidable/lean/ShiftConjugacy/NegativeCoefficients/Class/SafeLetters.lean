import ShiftConjugacy.NegativeCoefficients.Class.WellDefined
import ShiftConjugacy.NegativeCoefficients.SafeSteps
/-!
A safe letter on the satellites keeps χ. We move the edges at the hub to a place that serves both before and after the
letter acts, and then Proposition 6.1(a) applies.
-/
namespace ShiftConjugacy.Signed
open PowerSeries Matrix Finset Filter
noncomputable section
variable [Radius] {f : Series} {τ ι : Type} [Fintype ι] [DecidableEq ι] {P : Room f} {D : Hub ι}

/-- Lengths for the edges at the hub: short enough to absorb the negative terms, and long enough to be light. Take
γ r^(m i) just above ω i. -/
theorem exists_hub_lengths {B : ℝ} {ω : ι → ℝ} (hB : 1 ≤ B) (hω : ∀ i, 0 ≤ ω i) (hc : B ^ 2 * ∑ i, ω i < P.c) :
    ∃ m : ι → ℕ, (∀ i j, ω i * ω j ≤ P.γ * r ^ (m i + m j)) ∧ B ^ 2 * ∑ j, r ^ m j ≤ P.δ / 16 := by
  obtain ⟨η, hη, room⟩ := safe_room hc
  have pos (i) : 0 < ω i + η := by linarith [hω i]
  have nonneg : 0 ≤ ∑ i, (ω i + η) := sum_nonneg fun i _ => (pos i).le
  have safe : B ^ 2 * ∑ i, (ω i + η) ≤ P.c := le_trans (by gcongr; linarith) room.le
  have γr := mul_pos P.pos Radius.pos
  have le_γ (i) : ω i + η ≤ P.γ := calc
    _ ≤ ∑ i, (ω i + η) := single_le_sum (fun i _ => (pos i).le) (mem_univ i)
    _ ≤ P.c := (le_mul_of_one_le_left nonneg (one_le_pow₀ hB)).trans safe
    _ ≤ P.γ * r := mul_le_of_le_one_left γr.le (by linarith [P.δ_lt])
    _ ≤ P.γ := mul_le_of_le_one_right P.pos.le Radius.lt_one.le
  choose m lower upper using fun i =>
    exists_nat_pow_near_of_lt_one (div_pos (pos i) P.pos) ((div_le_one P.pos).2 (le_γ i)) Radius.pos Radius.lt_one
  have above (i) : ω i ≤ P.γ * r ^ m i := by linarith [(div_le_iff₀ P.pos).1 (upper i)]
  refine ⟨m, fun i j => ?_, le_of_mul_le_mul_right (le_trans ?_ safe) γr⟩
  · rw [pow_add, ← mul_assoc]
    exact mul_le_mul (above i) ((above j).trans (mul_le_of_le_one_left (r_pow_pos _).le P.lt_one.le)) (hω j)
      (P.bound_pos _).le
  · rw [mul_assoc, Finset.sum_mul]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (sq_nonneg B)
    exact le_trans (le_of_eq (by ring)) ((lt_div_iff₀ P.pos).1 (lower i)).le

/-- Light edges at the hub that contain the edges t^(m_l) both before and after the letter e_ij(z) acts. The letter will
take away the negative part of z t^(m_j), so we add that much beforehand. -/
theorem exists_lasting_edges (m : ι → ℕ) {i j : ι} (hij : i ≠ j) {z : Series} {B : ℝ} (hz : NormLE z B) :
    ∃ t : ι → Series, ∀ s, s = t ∨ s = 𝐞 i j z *ᵥ t →
      ∀ l, X ^ m l ≤ s l ∧ NormLE (s l) (r ^ m l + if l = i then B * r ^ m j else 0) := by
  have surplus (u : Series) (hu : ∀ k, 0 ≤ coeff k u ∧ coeff k u ≤ |coeff k z|) (l : ι) :
      X ^ m l ≤ X ^ m l + (if l = i then u * X ^ m j else 0) ∧
      NormLE (X ^ m l + if l = i then u * X ^ m j else 0) (r ^ m l + if l = i then B * r ^ m j else 0) := by
    have u0 : 0 ≤ u := nonneg_iff_coeff.2 fun k => (hu k).1
    have ub : NormLE u B := hz.of_norm_le fun k => by rw [norm_coeff u0, Int.norm_eq_abs]; exact_mod_cast (hu k).2
    split_ifs
    · exact ⟨le_add_of_nonneg_right (mul_nonneg u0 (X_pow_nonneg _)), (normLE_X_pow _).add (ub.mul (normLE_X_pow _))⟩
    · simpa using normLE_X_pow _
  obtain ⟨u, hu⟩ : ∃ u : Series, ∀ k, coeff k u = max (-coeff k z) 0 := ⟨PowerSeries.mk _, fun k => coeff_mk k _⟩
  refine ⟨fun l => X ^ m l + if l = i then u * X ^ m j else 0, ?_⟩
  rintro s (rfl | rfl) l
  · exact surplus u (fun k => by rw [hu, abs_eq_max_neg]; omega) l
  · rw [show (𝐞 i j z *ᵥ fun l => X ^ m l + if l = i then u * X ^ m j else 0) l =
      X ^ m l + if l = i then (u + z) * X ^ m j else 0 by rw [letter_mulVec, ite_eq_right hij.symm]; split_ifs <;> ring]
    exact surplus _ (fun k => by rw [map_add, hu, abs_eq_max_neg]; omega) l

/-- A safe letter keeps χ. Rows and columns are treated at once: one of `z` and `z'` will be 0. -/
theorem class_safe_step (mark : Matrix τ (Option ι) Series) {i j : ι} {z z' : Series} {B : ℝ} {ω : ι → ℝ}
    (hD : D.IsPolynomial) (hf : D.firstReturns = f) (hij : i ≠ j) (hz : z ∈ polys) (hz' : z' ∈ polys)
    (move : ∀ E : Hub ι, DifferByMove E.mat (E.act (𝐞 i j z) (𝐞 j i z')).mat (onSatellites (𝐞 j i z')))
    (hB : 1 ≤ B) (hω : ∀ i, 0 ≤ ω i) (hc : B ^ 2 * ∑ i, ω i < P.c) (size : NormLE z B) (size' : NormLE z' B)
    (near : NearlyNonneg B ω D.W) (near' : NearlyNonneg B ω (𝐞 i j z * D.W * 𝐞 j i z')) :
    signedClass P (D.act (𝐞 i j z) (𝐞 j i z')) (mark * onSatellites (𝐞 j i z')) = signedClass P D mark := by
  have left : Word polys (𝐞 i j z) := .letter hij hz
  have right : Word polys (𝐞 j i z') := .letter hij.symm hz'
  obtain ⟨m, fits, light⟩ := exists_hub_lengths hB hω hc
  -- The targets are `s` for the exits and `t` for the entrances.
  obtain ⟨s, hs⟩ := exists_lasting_edges m hij size'
  obtain ⟨t, ht⟩ := exists_lasting_edges m hij size
  have slack (l) := lt_add_of_pos_left (r ^ m l + if l = i then B * r ^ m j else 0) (r_pow_pos (m l))
  have small : B * ∑ l, (r ^ m l + (r ^ m l + if l = i then B * r ^ m j else 0)) ≤ P.δ / 4 := by
    have term : r ^ m j ≤ ∑ l, r ^ m l := single_le_sum (fun l _ => (r_pow_pos (m l)).le) (mem_univ j)
    have square : B ≤ B ^ 2 := le_self_pow₀ hB two_ne_zero
    simp only [sum_add_distrib, sum_ite_eq', Finset.mem_univ, ite_true]
    linarith [mul_le_mul_of_nonneg_left term (sq_nonneg B), P.δ_pos,
      mul_le_mul_of_nonneg_right square ((r_pow_pos _).le.trans term)]
  -- Near the targets the hub is in place, and it still is after the letter has acted.
  obtain ⟨x, y, hx, hy, exits, entrances⟩ := hubMoves_approach hD near.acyclic (fun i j => (near.inv i j).mem)
    (fun l => (hs s (.inl rfl) l).2.mem) fun l => (ht t (.inl rfl) l).2.mem
  obtain ⟨k, a, b, a', b'⟩ := ((exits.side P (hs _ (.inl rfl)) slack).and <|
    (entrances.side P (ht _ (.inl rfl)) slack).and <|
    ((exits.vecMul right.matrixIn.to𝒪).side P (hs _ (.inr (by rw [← mulVec_transpose, letter_transpose]))) slack).and <|
    (entrances.mulVec left.matrixIn.to𝒪).side P (ht _ (.inr rfl)) slack).exists
  have before : Placed P (P.δ / 4) _ m m (D.hubMove (x k) (y k)) :=
    ⟨hD.hubMove (hx k) (hy k), near.acyclic, (Hub.firstReturns_hubMove near.acyclic.unit _ _).trans hf,
      ⟨B, hB, small, near.inv⟩, a, b, fun i j => (near.positivePart i j).mono (fits i j)⟩
  have after : Placed P (P.δ / 4) _ m m ((D.hubMove (x k) (y k)).act (𝐞 i j z) (𝐞 j i z')) :=
    ⟨before.mem.act left right, near'.acyclic, (Hub.firstReturns_act left right).trans before.firstReturns,
      ⟨B, hB, small, near'.inv⟩, a', b', fun i j => (near'.positivePart i j).mono (fits i j)⟩
  rw [← class_hubMove P D mark (hx k) (hy k), before.class_eq, doublingClass_move before.full after.full (move _),
    ← after.class_eq, class_hubMove_act (hx k) (hy k) left right]

variable (mark : Matrix τ (Option ι) Series) {i j : ι} {z : Series}

/-- **A safe row operation on the satellites keeps χ.** -/
theorem class_safe_row (hD : D.IsPolynomial) (hf : D.firstReturns = f) (hij : i ≠ j) (hz : z ∈ polys)
    (safe : Safe P.c D.W (𝐞 i j z * D.W) z) : signedClass P (D.act (𝐞 i j z) 1) mark = signedClass P D mark := by
  obtain ⟨B, ω, hB, hω, hc, size, near, near'⟩ := safe
  simpa using class_safe_step mark hD hf hij hz (zero_mem _) (by rw [transvection_zero]; exact Hub.move_left hij hz)
    hB hω hc size (normLE_zero size.nonneg) near (by rwa [transvection_zero, mul_one])

/-- **So does a safe column operation**, which carries the marking along. -/
theorem class_safe_col (hD : D.IsPolynomial) (hf : D.firstReturns = f) (hij : i ≠ j) (hz : z ∈ polys)
    (safe : Safe P.c D.W (D.W * 𝐞 i j z) z) :
    signedClass P (D.act 1 (𝐞 i j z)) (mark * onSatellites (𝐞 i j z)) = signedClass P D mark := by
  obtain ⟨B, ω, hB, hω, hc, size, near, near'⟩ := safe
  simpa using class_safe_step mark hD hf hij.symm (zero_mem _) hz
    (by rw [transvection_zero]; exact Hub.move_right hij hz) hB hω hc (normLE_zero size.nonneg) size near
    (by rwa [transvection_zero, one_mul])

end
end ShiftConjugacy.Signed
