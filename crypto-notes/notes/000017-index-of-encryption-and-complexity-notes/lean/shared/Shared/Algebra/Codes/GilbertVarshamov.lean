import Shared.Algebra.Codes.Dual
import Shared.Algebra.Codes.Volume

/-! # Packing and covering: the Hamming and Gilbert–Varshamov bounds

A code of distance more than `r` to which nothing can be added covers the whole space with balls of radius `r`.
This holds among all codes and among linear ones. -/

open Finset Matrix

namespace Code

variable {ι A : Type*} [Fintype ι] [Fintype A] [DecidableEq A]

/-- If balls of radius `r` around the codewords cover the space, then their volumes add up to at least `q ^ n`. -/
theorem pow_le_card_mul_ballVolume {C : Set (ι → A)} {r : ℕ} (h : ∀ y, ∃ c ∈ C, hammingDist y c ≤ r) :
    Fintype.card A ^ Fintype.card ι ≤ Nat.card C * ballVolume (Fintype.card A) (Fintype.card ι) r := by
  classical
  have cover : (univ : Finset (ι → A)) ⊆ univ.biUnion fun c : C => {y | hammingDist y c.1 ≤ r} := fun y _ =>
    let ⟨c, hc, hy⟩ := h y; mem_biUnion.2 ⟨⟨c, hc⟩, mem_univ _, mem_filter.2 ⟨mem_univ _, hy⟩⟩
  have := (card_le_card cover).trans card_biUnion_le
  simpa only [card_ball, sum_const, card_univ, Fintype.card_fun, smul_eq_mul, Nat.card_eq_fintype_card] using this

/-- **Hamming's bound**: if the distance is more than `2 r`, then the balls of radius `r` around the codewords are disjoint. -/
theorem DistanceAtLeast.card_mul_ballVolume_le {C : Set (ι → A)} {d : ℝ} {r : ℕ} (h : DistanceAtLeast C d) (hd : 2 * r < d) :
    Nat.card C * ballVolume (Fintype.card A) (Fintype.card ι) r ≤ Fintype.card A ^ Fintype.card ι := by
  classical
  have := card_le_univ (univ.biUnion fun c : C => ({y | hammingDist y c.1 ≤ r} : Finset (ι → A)))
  rw [card_biUnion] at this
  · simpa only [card_ball, sum_const, card_univ, Fintype.card_fun, smul_eq_mul, Nat.card_eq_fintype_card] using this
  · refine fun c _ c' _ hne => disjoint_left.2 fun y hy hy' => hne (Subtype.ext (h.eq_of_close (y := y) c.2 c'.2 ?_))
    have h1 : (hammingDist y c.1 : ℝ) ≤ r := Nat.cast_le.2 (mem_filter.1 hy).2
    have h2 : (hammingDist y c'.1 : ℝ) ≤ r := Nat.cast_le.2 (mem_filter.1 hy').2
    linarith

variable (ι A) in
/-- **Gilbert's bound**: some code of distance more than `r` has at least `q ^ n / Vol(r)` words. -/
theorem gilbert (r : ℕ) : ∃ C : Set (ι → A), DistanceAtLeast C (r + 1) ∧
    Fintype.card A ^ Fintype.card ι ≤ Nat.card C * ballVolume (Fintype.card A) (Fintype.card ι) r := by
  classical
  obtain ⟨C, hC, hmax⟩ := exists_max_image {C : Finset (ι → A) | DistanceAtLeast (C : Set (ι → A)) (r + 1)} card
    ⟨∅, by simp [DistanceAtLeast]⟩
  have hC := (mem_filter.1 hC).2
  refine ⟨C, hC, pow_le_card_mul_ballVolume fun y => ?_⟩
  by_contra hfar
  have far (c) (hc : c ∈ C) : (r + 1 : ℝ) ≤ hammingDist y c := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.lt_of_not_le fun h => hfar ⟨c, hc, h⟩)
  have := hmax (insert y C) (mem_filter.2 ⟨mem_univ _, fun a ha b hb hab => by
    rcases mem_insert.1 ha with rfl | ha' <;> rcases mem_insert.1 hb with rfl | hb'
    exacts [absurd rfl hab, far b hb', hammingDist_comm b a ▸ far a ha', hC a ha' b hb' hab]⟩)
  rw [card_insert_of_notMem fun hy => hfar ⟨y, hy, by simp⟩] at this
  omega

end Code

namespace LinearCode

open Code (ballVolume)

variable {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]

/-- A word that is far from a linear code can be added to it without lowering the distance. -/
theorem DistanceAtLeast.sup_span {C : LinearCode F ι} {d : ℝ} (h : C.DistanceAtLeast d) {y : ι → F}
    (hy : ∀ c ∈ C, d ≤ hammingDist y c) : DistanceAtLeast (C ⊔ Submodule.span F {y}) d := by
  intro x hx h0
  obtain ⟨c, hc, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hz
  by_cases ha : a = 0
  · rw [ha, zero_smul, add_zero] at h0 ⊢
    exact h c hc h0
  · have := hy (-(a⁻¹ • c)) (C.neg_mem (C.smul_mem _ hc))
    rwa [hammingDist_eq_hammingNorm_sub, ← hammingNorm_smul_of_ne_zero ha, sub_neg_eq_add, smul_add, smul_smul,
      mul_inv_cancel₀ ha, one_smul, add_comm] at this

/-- A linear code of distance more than `r` lies in one that also has covering radius at most `r`. -/
theorem DistanceAtLeast.exists_covering {C : LinearCode F ι} {r : ℕ} (h : C.DistanceAtLeast (r + 1)) :
    ∃ D : LinearCode F ι, C ≤ D ∧ D.DistanceAtLeast (r + 1) ∧ ∀ y, ∃ c ∈ D, hammingDist y c ≤ r := by
  induction hm : Fintype.card ι - C.dim using Nat.strong_induction_on generalizing C with
  | _ m ih =>
    by_cases hcov : ∀ y, ∃ c ∈ C, hammingDist y c ≤ r
    · exact ⟨C, le_rfl, h, hcov⟩
    obtain ⟨y, hfar⟩ := not_forall.1 hcov
    have hlt : C < C ⊔ Submodule.span F {y} := lt_of_le_of_ne le_sup_left fun e =>
      hfar ⟨y, e ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self y), by simp⟩
    have h1 : C.dim < dim (C ⊔ Submodule.span F {y}) := Submodule.finrank_lt_finrank_of_lt hlt
    have h2 := dim_le_card (C ⊔ Submodule.span F {y})
    obtain ⟨D, hD, rest⟩ := ih (Fintype.card ι - dim (C ⊔ Submodule.span F {y})) (by omega) (h.sup_span (y := y) fun c hc => by
      exact_mod_cast Nat.succ_le_of_lt (Nat.lt_of_not_le fun h => hfar ⟨c, hc, h⟩)) rfl
    exact ⟨D, hlt.le.trans hD, rest⟩

variable [Fintype F] (F ι)

/-- **The Gilbert–Varshamov bound**: some linear code of distance more than `r` has at least `q ^ n / Vol(r)` words. -/
theorem gilbertVarshamov (r : ℕ) : ∃ C : LinearCode F ι, C.DistanceAtLeast (r + 1) ∧
    Fintype.card F ^ Fintype.card ι ≤ Fintype.card F ^ C.dim * ballVolume (Fintype.card F) (Fintype.card ι) r := by
  obtain ⟨C, -, hC, hcov⟩ := DistanceAtLeast.exists_covering (C := (⊥ : LinearCode F ι)) (r := r)
    fun c hc h0 => absurd ((Submodule.mem_bot F).1 hc) h0
  exact ⟨C, hC, natCard_eq C ▸ Code.pow_le_card_mul_ballVolume (C := (C : Set (ι → F))) hcov⟩

/-- The Gilbert–Varshamov bound with a given dimension `k`. It suffices that `Vol(r) < q ^ (n - k + 1)`. -/
theorem exists_dim_distanceAtLeast {k r : ℕ}
    (h : Fintype.card F ^ k * ballVolume (Fintype.card F) (Fintype.card ι) r < Fintype.card F ^ (Fintype.card ι + 1)) :
    ∃ C : LinearCode F ι, C.dim = k ∧ C.DistanceAtLeast (r + 1) := by
  obtain ⟨C, hC, hcard⟩ := gilbertVarshamov F ι r
  have hk : k ≤ C.dim := Nat.le_of_not_lt fun hlt => not_le.2 h <|
    calc _ ≤ _ := Nat.mul_le_mul_right (Fintype.card F) hcard
      _ = Fintype.card F ^ (C.dim + 1) * ballVolume (Fintype.card F) (Fintype.card ι) r := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right Fintype.card_pos hlt)
  obtain ⟨D, hD, hdim⟩ := C.exists_le_dim_eq hk
  exact ⟨D, hdim, hC.mono hD le_rfl⟩

/-- The Gilbert–Varshamov bound for generator matrices. -/
theorem exists_generator_weight {k r : ℕ}
    (h : Fintype.card F ^ k * ballVolume (Fintype.card F) (Fintype.card ι) r < Fintype.card F ^ (Fintype.card ι + 1)) :
    ∃ G : Matrix (Fin k) ι F, ∀ x, x ≠ 0 → r < hammingNorm (x ᵥ* G) := by
  obtain ⟨C, hk, hC⟩ := exists_dim_distanceAtLeast F ι h
  obtain ⟨G, rfl, inj⟩ := C.exists_generator hk
  exact ⟨G, fun x hx => Nat.lt_of_not_le fun hw =>
    hx (inj x (distanceAtLeast_succ_iff.1 hC _ (mem_ofGenerator.2 ⟨x, rfl⟩) hw))⟩

omit [DecidableEq F] [Fintype F] in
variable {F ι} in
/-- A code of codimension at most `m` has a parity-check matrix with `m` rows, which may be dependent. -/
theorem exists_parityCheck_of_le (C : LinearCode F ι) {m : ℕ} (hm : Fintype.card ι ≤ C.dim + m) :
    ∃ H : Matrix (Fin m) ι F, ofParityCheck H = C := by
  obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le C.dim_le_card
  obtain ⟨H, rfl, -⟩ := C.exists_parityCheck hl.symm
  refine ⟨of fun j => if h : j.1 < l then H ⟨j, h⟩ else 0, Submodule.ext fun x => ?_⟩
  have key (j : Fin m) : (of (fun j : Fin m => if h : j.1 < l then H ⟨j, h⟩ else 0) *ᵥ x) j =
      if h : j.1 < l then (H *ᵥ x) ⟨j, h⟩ else 0 := by
    by_cases h : j.1 < l <;> simp [mulVec, h]
  simp only [mem_ofParityCheck, funext_iff, key, Pi.zero_apply]
  exact ⟨fun h j => by simpa using h ⟨j, by have := j.2; omega⟩, fun h j => by simp [h]⟩

/-- The Gilbert–Varshamov bound for parity-check matrices: if `Vol(r) < q ^ (m + 1)`, then `m` checks detect any `r` errors. -/
theorem exists_parityCheck_weight {m r : ℕ} (h : ballVolume (Fintype.card F) (Fintype.card ι) r < Fintype.card F ^ (m + 1)) :
    ∃ H : Matrix (Fin m) ι F, ∀ e, H *ᵥ e = 0 → hammingNorm e ≤ r → e = 0 := by
  obtain ⟨C, hC, hcard⟩ := gilbertVarshamov F ι r
  have hlt := hcard.trans_lt (Nat.mul_lt_mul_of_pos_left h (pow_pos Fintype.card_pos _))
  rw [← pow_add, Nat.pow_lt_pow_iff_right Fintype.one_lt_card] at hlt
  obtain ⟨H, rfl⟩ := C.exists_parityCheck_of_le (m := m) (by omega)
  exact ⟨H, distanceAtLeast_succ_iff.1 hC⟩

end LinearCode
