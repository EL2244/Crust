import Shared.Quantum.Compressed.Oracle

/-! # How fast a database can acquire a property

Suppose that a fresh random value in one cell changes a property of the database with probability at most `p`. Then the
projector on that property commutes with the compression of the cell up to √(2p), and with a query up to √(8p). So a query adds
at most √(8p) to the amplitude of the property. (Chung, Fehr, Huang and Liao, 2021; Don, Fehr, Majenz and Schaffner, 2022.) -/

noncomputable section
namespace Shared.Quantum
open Matrix Finset Function
variable {X Y Out : Type} [DecidableEq X] [Fintype Y]

section Sensitivity
variable [Nonempty Y]

/-- The probability that writing a uniform value in cell `x` of `D`, rather than leaving the cell empty, changes the truth of `P`. -/
def cellSensitivity (P : Database X Y → Prop) (x : X) (D : Database X Y) : ℝ :=
  (unif Y).pr fun y => ¬(P (update D x (some y)) ↔ P (update D x none))

@[simp] theorem cellSensitivity_update (P : Database X Y → Prop) (x : X) (D : Database X Y) (c : Option Y) :
    cellSensitivity P x (update D x c) = cellSensitivity P x D := by simp only [cellSensitivity, update_idem]

theorem cellSensitivity_of_not {P : Database X Y → Prop} {x : X} {D : Database X Y} (h : ¬P (update D x none)) :
    cellSensitivity P x D = (unif Y).pr fun y => P (update D x (some y)) := by simp [cellSensitivity, h]

variable [DecidableEq Y]

theorem normSq_commutator_compression_le (B : Option Y → Prop) (ψ : Ket (Option Y)) :
    normSq (proj B *ᵥ compression Y *ᵥ ψ - compression Y *ᵥ proj B *ᵥ ψ) ≤
      2 * (unif Y).pr (fun y => ¬(B (some y) ↔ B none)) * normSq ψ := by
  classical
  have main (B : Option Y → Prop) (hB : ¬B none) : normSq (proj B *ᵥ compression Y *ᵥ ψ - compression Y *ᵥ proj B *ᵥ ψ) ≤
      2 * (unif Y).pr (fun y => B (some y)) * normSq ψ := by
    have weight : normSq (proj B *ᵥ (ket none - uniformCell Y)) = (unif Y).pr fun y => B (some y) := by
      rw [← outcomeProb_eq_normSq, pr_unif, ← outcomeProb_uniformKet]
      simp [outcomeProb, Fintype.sum_option, hB, ket_def]
    refine (normSq_commutator_one_sub_ketbra_le (isProjection_proj B) normSq_none_sub_uniformCell ψ).trans
      (mul_le_mul_of_nonneg_right ?_ (normSq_nonneg ψ))
    rw [weight]
    linarith [mul_self_nonneg ((unif Y).pr fun y => B (some y))]
  by_cases hB : B none
  · -- The complement has the same commutator, up to the sign.
    have := main (fun c => ¬B c) (not_not.2 hB)
    rw [eq_sub_of_add_eq' (proj_add_proj_not B), ← normSq_neg, neg_sub] at this
    simpa only [sub_mulVec, one_mulVec, mulVec_sub, sub_sub_sub_cancel_left, hB, iff_true] using this
  · simpa only [hB, iff_false, not_not] using main B hB

variable [Fintype X] {P : Database X Y → Prop} {p : ℝ}

theorem normSq_commutator_onCell_le {x : X} {ψ : Ket (Database X Y)} (h : ∀ D, ψ D ≠ 0 → cellSensitivity P x D ≤ p) :
    normSq (proj P *ᵥ onCell x (compression Y) *ᵥ ψ - onCell x (compression Y) *ᵥ proj P *ᵥ ψ) ≤ 2 * p * normSq ψ := by
  classical
  refine normSq_le_of_update x fun D => ?_
  have cell (χ : Ket (Database X Y)) (c : Option Y) :
      (proj P *ᵥ χ) (update D x c) = (proj (fun c => P (update D x c)) *ᵥ fun c => χ (update D x c)) c := by
    rw [proj_mulVec, proj_mulVec]
  simp only [Pi.sub_apply, cell, onCell_mulVec_update]
  refine (normSq_commutator_compression_le (fun c => P (update D x c)) fun c => ψ (update D x c)).trans ?_
  by_cases zero : ∀ c, ψ (update D x c) = 0
  · simp [normSq, zero]
  · obtain ⟨c, hc⟩ := not_forall.1 zero
    have := h _ hc
    rw [cellSensitivity_update] at this
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this zero_le_two) (normSq_nonneg _)

theorem norm₂_commutator_compressQueried_le {φ : Ket ((X × Y) × Database X Y)}
    (h : ∀ z, φ z ≠ 0 → cellSensitivity P z.1.1 z.2 ≤ p) :
    ‖proj (fun z : (X × Y) × Database X Y => P z.2) *ᵥ compressQueried X Y *ᵥ φ -
      compressQueried X Y *ᵥ proj (fun z : (X × Y) × Database X Y => P z.2) *ᵥ φ‖₂ ≤ √(2 * p) * ‖φ‖₂ := by
  classical
  apply norm₂_le_sqrt_mul
  rw [normSq_eq_sum_fst, normSq_eq_sum_fst φ, mul_sum]
  refine sum_le_sum fun q _ => ?_
  have row (χ : Ket ((X × Y) × Database X Y)) (D : Database X Y) :
      (proj (fun z : (X × Y) × Database X Y => P z.2) *ᵥ χ) (q, D) = (proj P *ᵥ fun D => χ (q, D)) D := by
    rw [proj_mulVec, proj_mulVec]
  simp only [Pi.sub_apply, row, compressQueried_mulVec]
  exact normSq_commutator_onCell_le fun D hD => h (q, D) hD

end Sensitivity

variable [DecidableEq Y] [Fintype X] [AddCommGroup Y] {P : Database X Y → Prop} {p : ℝ}

/-- A query commutes with the projector on `P` up to √(8p). -/
theorem norm₂_commutator_compressedQuery_le {φ : Ket ((X × Y) × Database X Y)}
    (h : ∀ z, φ z ≠ 0 → cellSensitivity P z.1.1 z.2 ≤ p) :
    ‖proj (fun z : (X × Y) × Database X Y => P z.2) *ᵥ compressedQuery X Y *ᵥ φ -
      compressedQuery X Y *ᵥ proj (fun z : (X × Y) × Database X Y => P z.2) *ᵥ φ‖₂ ≤ √(8 * p) * ‖φ‖₂ := by
  classical
  have first := norm₂_commutator_compressQueried_le h
  have second := norm₂_commutator_compressQueried_le (P := P) (p := p) (φ := readDatabase X Y *ᵥ compressQueried X Y *ᵥ φ)
    fun z hz => by
      rw [readDatabase_mulVec, compressQueried_mulVec] at hz
      obtain ⟨c, hc⟩ := exists_of_onCell_mulVec_ne_zero hz
      simpa only [cellSensitivity_update] using h _ hc
  have read (χ : Ket ((X × Y) × Database X Y)) : proj (fun z : (X × Y) × Database X Y => P z.2) *ᵥ readDatabase X Y *ᵥ χ =
      readDatabase X Y *ᵥ proj (fun z : (X × Y) × Database X Y => P z.2) *ᵥ χ := by
    ext z; rw [proj_mulVec, readDatabase_mulVec, readDatabase_mulVec, proj_mulVec]
  rw [isUnitary_readDatabase.norm₂_mulVec, isUnitary_compressQueried.norm₂_mulVec, read] at second
  rw [← isUnitary_readDatabase.norm₂_mulVec, ← isUnitary_compressQueried.norm₂_mulVec, mulVec_sub, mulVec_sub] at first
  have root : √(8 * p) = 2 * √(2 * p) := by
    rw [show 8 * p = 2 ^ 2 * (2 * p) by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
  simp only [compressedQuery, ← mulVec_mulVec]
  exact ((norm₂_triangle _ _ _).trans (add_le_add second first)).trans_eq (by rw [root]; ring)

/-- A query moves an amplitude of at most √(8p) into `P` from outside it. -/
theorem norm₂_transition_le {φ : Ket ((X × Y) × Database X Y)} (h : ∀ z, φ z ≠ 0 → ¬P z.2 ∧ cellSensitivity P z.1.1 z.2 ≤ p) :
    ‖proj (fun z : (X × Y) × Database X Y => P z.2) *ᵥ compressedQuery X Y *ᵥ φ‖₂ ≤ √(8 * p) * ‖φ‖₂ := by
  classical
  have outside : proj (fun z : (X × Y) × Database X Y => P z.2) *ᵥ φ = 0 := funext fun z => by
    rw [proj_mulVec]; exact ite_eq_right_iff.2 fun hP => not_not.1 fun hz => (h z hz).1 hP
  simpa only [outside, mulVec_zero, sub_zero] using norm₂_commutator_compressedQuery_le fun z hz => (h z hz).2

theorem of_proj_mulVec_ne_zero {ι : Type} [Fintype ι] [DecidableEq ι] {E : ι → Prop} {ψ : Ket ι} {i : ι}
    (h : (proj E *ᵥ ψ) i ≠ 0) : E i ∧ ψ i ≠ 0 := by
  classical
  rw [proj_mulVec] at h
  by_cases hE : E i
  · exact ⟨hE, by rwa [ite_eq_left hE] at h⟩
  · exact (h (ite_eq_right hE)).elim

namespace QueryAlgorithm
variable (A : QueryAlgorithm (X × Y) Out)

/-- **The amplitude of a property of the database.** If a fresh value gives the property `P` to a database of at most `t` entries
with probability at most `p t`, then after `q` queries the amplitude of `P` is at most Σ √(8 p t). -/
theorem sqrt_memoryProb_compressed_le {p : ℕ → ℝ} {q : ℕ} (empty : ¬P Database.empty)
    (h : ∀ t < q, ∀ D : Database X Y, D.size ≤ t → ¬P D → ∀ x, cellSensitivity P x D ≤ p t) :
    √(A.memoryProb (compressedOracle X Y) q P) ≤ ∑ t ∈ range q, √(8 * p t) := by
  classical
  have start : outcomeProb (ket Database.empty) P = 0 := by rw [outcomeProb_ket, ite_eq_right empty]
  refine (A.sqrt_memoryProb_le isValid_compressedOracle compressedOracle_staysIn (ε := fun t => √(8 * p t))
    (fun _ => Real.sqrt_nonneg _) fun t ht φ hφ => ?_).trans_eq (by rw [start, Real.sqrt_zero, zero_add])
  refine (norm₂_transition_le (p := p t) fun z hz => ?_).trans
    (mul_le_mul_of_nonneg_left (norm₂_proj_mulVec_le _ φ) (Real.sqrt_nonneg _))
  obtain ⟨hP, hz⟩ := of_proj_mulVec_ne_zero hz
  exact ⟨hP, h t ht _ (memoryIn_basisSpan.1 hφ z hz) hP _⟩

/-- One query, when `P` can be reached only from the databases in `R`. -/
theorem sqrt_memoryProb_compressed_succ_le {R : Database X Y → Prop} {t : ℕ}
    (near : ∀ D : Database X Y, D.size ≤ t → ¬P D → R D → ∀ x, cellSensitivity P x D ≤ p)
    (far : ∀ D : Database X Y, D.size ≤ t → ¬P D → ¬R D → ∀ x c, ¬P (update D x c)) :
    √(A.memoryProb (compressedOracle X Y) (t + 1) P) ≤
      √(A.memoryProb (compressedOracle X Y) t P) + √(8 * p) * √(A.memoryProb (compressedOracle X Y) t R) := by
  refine A.sqrt_memoryProb_succ_le isValid_compressedOracle compressedOracle_staysIn (Real.sqrt_nonneg _) fun φ hφ => ?_
  have part (R : Database X Y → Prop) (p : ℝ) (h : ∀ D : Database X Y, D.size ≤ t → ¬P D → R D → ∀ x, cellSensitivity P x D ≤ p) :=
    (norm₂_transition_le (P := P) (p := p) (φ := proj (fun z : (X × Y) × Database X Y => ¬P z.2) *ᵥ
        proj (fun z : (X × Y) × Database X Y => R z.2) *ᵥ φ) fun z hz => by
      obtain ⟨hP, hz⟩ := of_proj_mulVec_ne_zero hz
      obtain ⟨hR, hz⟩ := of_proj_mulVec_ne_zero hz
      exact ⟨hP, h _ (memoryIn_basisSpan.1 hφ z hz) hP hR _⟩).trans
    (mul_le_mul_of_nonneg_left (norm₂_proj_mulVec_le _ _) (Real.sqrt_nonneg _))
  have fromFar := part (fun D => ¬R D) 0 fun D hD hP hR x =>
    ((cellSensitivity_of_not (far D hD hP hR x _)).trans (Law.pr_eq_zero _ fun _ => far D hD hP hR x _)).le
  rw [mul_zero, Real.sqrt_zero, zero_mul] at fromFar
  conv_lhs => rw [← proj_mulVec_add_not (fun z : (X × Y) × Database X Y => R z.2) φ, mulVec_add, mulVec_add, mulVec_add]
  exact ((norm₂_add_le _ _).trans (add_le_add (part R p near) fromFar)).trans_eq (add_zero _)

/-- A count that one entry raises by at most one, and only with probability `p`, reaches `k` after `q` queries with an amplitude of
at most C(q, k) √(8p)^k. (Liu and Zhandry, 2019.) -/
theorem sqrt_memoryProb_le_choose (count : Database X Y → ℕ) (empty : count Database.empty = 0)
    (step : ∀ D x c, count (update D x c) ≤ count D + 1) {q : ℕ}
    (h : ∀ D : Database X Y, D.size < q → ∀ x, cellSensitivity (count D + 1 ≤ count ·) x D ≤ p) (k : ℕ) :
    √(A.memoryProb (compressedOracle X Y) q (k ≤ count ·)) ≤ q.choose k * √(8 * p) ^ k := by
  have base (q : ℕ) : √(A.memoryProb (compressedOracle X Y) q (0 ≤ count ·)) ≤ q.choose 0 * √(8 * p) ^ 0 :=
    (Real.sqrt_le_sqrt (A.memoryProb_le_one isValid_compressedOracle q _)).trans_eq (by simp)
  induction q generalizing k with
  | zero =>
    cases k with
    | zero => exact base 0
    | succ k => rw [memoryProb_zero, outcomeProb_ket]; simp [empty]
  | succ q ih =>
    cases k with
    | zero => exact base _
    | succ k =>
      have ih := ih fun D hD => h D (Nat.lt_succ_of_lt hD)
      refine (A.sqrt_memoryProb_compressed_succ_le (R := (k ≤ count ·)) (p := p) (fun D hD hP hR => ?_)
        fun D _ _ hR x c hP => hR (by have := step D x c; omega)).trans ?_
      · obtain rfl : count D = k := by omega
        exact h D (Nat.lt_succ_of_le hD)
      · refine (add_le_add (ih (k + 1)) (mul_le_mul_of_nonneg_left (ih k) (Real.sqrt_nonneg _))).trans_eq ?_
        rw [Nat.choose_succ_succ', Nat.cast_add]; ring

end QueryAlgorithm

end Shared.Quantum
