import PlainMinRank.Rules.FirstPart
import PlainMinRank.SingleMatrices.Swap

/-!
# Sorting the terms of the swap matrix into zones (Steps 2 and 3 of Lemma 21.4)

A *zone* is a set of index bits. That a matrix is the identity on a zone is used only in this form: it commutes with every matrix
that acts on the zone alone. So a zone is given here by the ring homomorphism that lets small matrices act on it.
-/

noncomputable section
namespace PlainMinRank
open Complexity Matrix Swap
open scoped Kronecker

variable {H A B R : Type} [Fintype H] [DecidableEq H] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype R]
  [DecidableEq R]

theorem rank_onFirstPart_le (e : H ≃ A × B) {a : Matrix A A F2} {r : ℕ} (h : a.rank ≤ r) :
    (onFirstPart e a).rank ≤ r * Fintype.card B := by
  obtain ⟨L, R, rfl⟩ := rank_le_iff_exists_mul.1 h
  rw [onFirstPart_eq]
  refine (rank_submatrix_le ((L * R) ⊗ₖ (1 : Matrix B B F2)) e e).trans ?_
  rw [← Matrix.mul_one 1, mul_kronecker_mul]
  exact (rank_mul_le_left _ _).trans ((rank_le_card_width _).trans (by simp))

/-- A matrix that is the identity on a zone commutes with whatever acts on that zone. -/
theorem commute_onFirstPart (e : H ≃ A × B) {N : Matrix (H × R) (H × R) F2} (Y : Matrix (B × R) (B × R) F2)
    (h : ∀ x y, N x y = (1 : Matrix A A F2) (e x.1).1 (e y.1).1 * Y ((e x.1).2, x.2) ((e y.1).2, y.2)) (a : Matrix A A F2) :
    Commute N (onFirstPart e a ⊗ₖ (1 : Matrix R R F2)) := by
  let e' := (e.prodCongr (.refl R)).trans (Equiv.prodAssoc A B R)
  have first : N = ((1 : Matrix A A F2) ⊗ₖ Y).submatrix e' e' := Matrix.ext h
  have second : onFirstPart e a ⊗ₖ (1 : Matrix R R F2) =
      (a ⊗ₖ ((1 : Matrix B B F2) ⊗ₖ (1 : Matrix R R F2))).submatrix e' e' := by
    rw [onFirstPart_eq]
    exact Matrix.ext fun _ _ => mul_assoc _ _ _
  change _ * _ = _ * _
  simp only [first, second, one_kronecker_one, submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

/-- Up to rank `r`, the matrix `T` is a sum of one term for each zone, which is the identity on that zone (Definition 21.3(a)). -/
def IsZoneSum {Zone : Type} [Fintype Zone] {w : ℕ} (act : Zone → Mat w w →+* Matrix H H F2) (r : ℕ)
    (T : Matrix (H × R) (H × R) F2) : Prop :=
  ∃ (Y : Zone → Matrix (H × R) (H × R) F2) (E : Matrix (H × R) (H × R) F2),
    (∀ Z a, Commute (Y Z) (act Z a ⊗ₖ (1 : Matrix R R F2))) ∧ E.rank ≤ r ∧ T = ∑ Z, Y Z + E

/-- A term of the swap matrix is the identity on any sites that it does not involve. -/
theorem exists_zone {ι : Type} [Fintype ι] [DecidableEq ι] {n w : ℕ} (e : H ≃ (ι → Fin n)) (Z : Finset ι)
    (size : n ^ Z.card = w) : ∃ act : Mat w w →+* Matrix H H F2, ∀ I, (∀ i ∈ Z, i ∉ I) → ∀ a,
      Commute ((term (Fin n) I).submatrix (fun (x : H × H) i => (e x.1 i, e x.2 i)) fun x i => (e x.1 i, e x.2 i))
        (act a ⊗ₖ (1 : Matrix H H F2)) := by
  have name : ({i // i ∈ Z} → Fin n) ≃ Fin w := Fintype.equivFinOfCardEq (by simpa using size)
  let split := e.trans ((Equiv.piEquivPiSubtypeProd (· ∈ Z) _).trans (name.prodCongr (.refl _)))
  refine ⟨(onFirstPart split).toRingHom, fun I apart =>
    commute_onFirstPart split (.of fun x y => ∏ i, if h : i ∈ Z then (if e x.2 i = e y.2 i then 1 else 0) else
      (if i ∈ I then 1 + exchange (Fin n) else 1) (x.1 ⟨i, h⟩, e x.2 i) (y.1 ⟨i, h⟩, e y.2 i)) fun x y => ?_⟩
  have agree : ∏ i, (if i ∈ Z → e x.1 i = e y.1 i then 1 else 0) =
      (1 : Mat w w) (name fun i => e x.1 i) (name fun i => e y.1 i) :=
    (F2.prod_eq_ite (c := (name fun i => e x.1 i) = name fun i => e y.1 i) Finset.univ
      (fun i => if i ∈ Z → e x.1 i = e y.1 i then 1 else 0) (name.injective.eq_iff.trans (by simp [funext_iff]))).symm
  refine Eq.trans (Finset.prod_congr rfl fun i _ => ?_) (Finset.prod_mul_distrib.trans (congrArg (· * _) agree))
  by_cases h : i ∈ Z
  · by_cases same : e x.1 i = e y.1 i <;> simp [h, apart i h, Matrix.one_apply, same]
  · simp only [h, false_imp_iff, ite_true, one_mul, dite_false]
    rfl

/-- **Lemmas 20.1 and 20.2 together,** for `G` groups of `2q` sites, each of `β` bits. -/
theorem exchange_isZoneSum {G q β r : ℕ} (hG : 0 < G) (hq : 0 < q) (size : Fintype.card H = (2 ^ β) ^ (G * (2 * q)))
    (rank : 2 * Real.exp (-(G * q / 4)) * Fintype.card (H × H) ≤ r) :
    ∃ (Zone : Type) (_ : Fintype Zone) (act : Zone → Mat ((2 ^ β) ^ q) ((2 ^ β) ^ q) →+* Matrix H H F2),
      Fintype.card Zone ≤ G * 2 ^ (2 * q) ∧ IsZoneSum act r (exchange H) := by
  have e : H ≃ (Fin G × Fin (2 * q) → Fin (2 ^ β)) := Fintype.equivOfCardEq (by simpa using size)
  let zip (x : H × H) (i) := (e x.1 i, e x.2 i)
  let Zone := Fin G × {s : Finset (Fin (2 * q)) // s.card = q}
  choose act commutes using fun Z : Zone => exists_zone (w := (2 ^ β) ^ q) e ({Z.1} ×ˢ Z.2.1) (by simp [Z.2.2])
  have (I : Finset (Fin G × Fin (2 * q))) : ∃ Z : Zone, ¬((G * q : ℕ) : ℝ) < I.card → ∀ j ∈ Z.2.1, (Z.1, j) ∉ I := by
    obtain ⟨g, s, card, missed⟩ := exists_missed (q := q) hG (if I.card ≤ G * q then I else ∅) (by split_ifs <;> simp [*])
    exact ⟨(g, ⟨s, card⟩), fun h => by rwa [ite_eq_left (Nat.cast_le.1 (not_lt.1 h))] at missed⟩
  choose zone missed using this
  let low := Finset.univ.filter fun I : Finset (Fin G × Fin (2 * q)) => ¬((G * q : ℕ) : ℝ) < I.card
  let high := Finset.univ.filter fun I : Finset (Fin G × Fin (2 * q)) => ((G * q : ℕ) : ℝ) < I.card
  refine ⟨Zone, inferInstance, act, ?_, fun Z => ∑ I ∈ low.filter (zone · = Z), (term (Fin (2 ^ β)) I).submatrix zip zip,
    (∑ I ∈ high, term (Fin (2 ^ β)) I).submatrix zip zip, fun Z a => ?_, ?_, ?_⟩
  · rw [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_le_mul_left G ((Fintype.card_subtype_le _).trans (by simp))
  · refine .sum_left _ _ _ fun I hI => ?_
    obtain ⟨few, rfl⟩ := Finset.mem_filter.1 hI
    refine commutes _ I (fun ⟨g, j⟩ hi => ?_) a
    obtain ⟨hg, hj⟩ := Finset.mem_product.1 hi
    obtain rfl : g = _ := Finset.mem_singleton.1 hg
    exact missed I (Finset.mem_filter.1 few).2 j hj
  · refine (rank_submatrix_le _ _ _).trans
      (Nat.cast_le.1 (((rank_high_terms_le (Nat.cast_nonneg (G * q))).trans_eq ?_).trans rank))
    have : (0 : ℝ) < G := Nat.cast_pos.2 hG
    have : (0 : ℝ) < q := Nat.cast_pos.2 hq
    congr 2
    · simp only [Fintype.card_prod, Fintype.card_fin]
      congr 2
      push_cast
      field_simp
      ring
    · simp [size, mul_pow]
  · rw [Finset.sum_fiberwise]
    ext x y
    simp only [Matrix.add_apply, Matrix.sum_apply, submatrix_apply]
    rw [add_comm, Finset.sum_filter_add_sum_filter_not, ← Matrix.sum_apply, sum_term]
    simp only [sitewise, of_apply, exchange_apply]
    refine F2.prod_eq_ite (c := x.swap = y) Finset.univ (fun i => if (zip x i).swap = zip y i then 1 else 0) ?_
    rw [Prod.ext_iff, ← e.injective.eq_iff, ← e.injective.eq_iff, funext_iff, funext_iff]
    simp [zip, forall_and]

/-- **Step 1 of Lemma 21.4.** With its index bits rearranged, `U ⊗ Γ` is the swap matrix between two matrices that are the
identity on the first index. So it splits into zones as the swap matrix does. -/
theorem IsZoneSum.kronecker {Zone : Type} [Fintype Zone] {w r : ℕ} {act : Zone → Mat w w →+* Matrix H H F2}
    (swap : IsZoneSum act r (exchange H)) (e : R ≃ H × B) (U : Matrix R R F2) (Γ : Matrix H H F2) :
    IsZoneSum act (r * Fintype.card B)
      ((U ⊗ₖ Γ).submatrix Prod.swap fun y : H × R => (e.symm (y.1, (e y.2).2), (e y.2).1)) := by
  obtain ⟨N, E, commutes, rank, eq⟩ := swap
  let lift := onFirstPart (((Equiv.refl H).prodCongr e).trans (Equiv.prodAssoc H H B).symm)
  have lift_apply (M x y) : lift M x y = M (x.1, (e x.2).1) (y.1, (e y.2).1) * (1 : Matrix B B F2) (e x.2).2 (e y.2).2 :=
    onFirstPart_apply _ M x y
  have lift_left (a : Matrix H H F2) : lift (a ⊗ₖ (1 : Matrix H H F2)) = a ⊗ₖ (1 : Matrix R R F2) := by
    rw [← submatrix_one_equiv e, ← one_kronecker_one]
    exact Matrix.ext fun _ _ => mul_assoc _ _ _
  have apart {R : Type} [Fintype R] [DecidableEq R] (b : Matrix R R F2) (a : Matrix H H F2) :
      Commute ((1 : Matrix H H F2) ⊗ₖ b) (a ⊗ₖ (1 : Matrix R R F2)) := by
    change _ * _ = _ * _
    simp only [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  let between (M : Matrix (H × H) (H × H) F2) := (1 : Matrix H H F2) ⊗ₖ U * lift (M * (1 : Matrix H H F2) ⊗ₖ Γ)
  refine ⟨fun Z => between (N Z), between E,
    fun Z a => (apart U _).mul_left (lift_left _ ▸ ((commutes Z a).mul_left (apart Γ _)).map lift),
    (rank_mul_le_right _ _).trans (rank_onFirstPart_le _ ((rank_mul_le_left _ _).trans rank)),
    Eq.trans (b := between (exchange H)) ?_ ?_⟩
  · have swapped (x y) : (exchange H * (1 : Matrix H H F2) ⊗ₖ Γ) x y = if x.2 = y.1 then Γ x.1 y.2 else 0 := by
      simp [exchange, PEquiv.toMatrix_toPEquiv_mul, Matrix.one_apply]
    ext x y
    unfold between
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single x.1 (fun _ _ ne => by simp [one_apply_ne ne.symm]) (by simp),
      ← e.symm.sum_comp, Fintype.sum_prod_type]
    simp [lift_apply, swapped, Matrix.one_apply]
  · simp only [between, eq, add_mul, Finset.sum_mul, map_add, map_sum, mul_add, Finset.mul_sum]

theorem IsZoneSum.sum_add {Zone ι : Type} [Fintype Zone] [Fintype ι] {w r r' s : ℕ} {act : Zone → Mat w w →+* Matrix H H F2}
    {T : ι → Matrix (H × R) (H × R) F2} {E : Matrix (H × R) (H × R) F2} (h : ∀ i, IsZoneSum act r (T i)) (rank : E.rank ≤ r')
    (total : Fintype.card ι * r + r' ≤ s) : IsZoneSum act s (∑ i, T i + E) := by
  choose Y E' commutes ranks eq using h
  refine ⟨fun Z => ∑ i, Y i Z, ∑ i, E' i + E, fun Z a => ?_, ((rank_add_le _ _).trans (add_le_add ?_ rank)).trans total, ?_⟩
  · exact .sum_left _ _ _ fun i _ => commutes i Z a
  · exact (rank_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => ranks i).trans (by simp))
  · rw [Finset.sum_comm, ← add_assoc, ← Finset.sum_add_distrib, funext eq]

end PlainMinRank
