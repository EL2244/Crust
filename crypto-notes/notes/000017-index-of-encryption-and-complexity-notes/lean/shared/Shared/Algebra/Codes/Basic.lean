import Shared.Algebra.Codes.Defs

/-! # First facts about codes

The forms of the minimum distance agree, decoding within half of it is unique, and Singleton's bound holds. -/

noncomputable section

open Finset Matrix

namespace Code

variable {ι A : Type*} [Fintype ι] [DecidableEq A] {C D : Set (ι → A)} {d d' : ℝ}

theorem DistanceAtLeast.mono (h : DistanceAtLeast C d) (hD : D ⊆ C) (hd : d' ≤ d) : DistanceAtLeast D d' :=
  fun x hx y hy hxy => hd.trans (h x (hD hx) y (hD hy) hxy)

theorem le_minDist_iff {d : ℕ} : (d : ℕ∞) ≤ minDist C ↔ DistanceAtLeast C d := by
  simp only [minDist, le_iInf_iff, DistanceAtLeast, Nat.cast_le]

theorem minDist_le {x y : ι → A} (hx : x ∈ C) (hy : y ∈ C) (h : x ≠ y) : minDist C ≤ hammingDist x y :=
  (iInf₂_le x hx).trans ((iInf₂_le y hy).trans (iInf_le _ h))

theorem le_distTo_iff {d : ℕ} {y : ι → A} : (d : ℕ∞) ≤ distTo C y ↔ ∀ c ∈ C, d ≤ hammingDist y c := by
  simp only [distTo, le_iInf_iff, Nat.cast_le]

theorem distTo_le_iff {d : ℕ} {y : ι → A} : distTo C y ≤ d ↔ ∃ c ∈ C, hammingDist y c ≤ d := by
  refine ⟨fun h => ?_, fun ⟨c, hc, h⟩ => (iInf₂_le c hc).trans (Nat.cast_le.2 h)⟩
  by_contra hn
  have : ((d + 1 : ℕ) : ℕ∞) ≤ distTo C y := le_distTo_iff.2 fun c hc => Nat.lt_of_not_le fun h => hn ⟨c, hc, h⟩
  exact Nat.not_succ_le_self d (Nat.cast_le.1 (this.trans h))

/-- Unique decoding: two codewords whose distances to one word add up to less than the minimum distance are equal. -/
theorem DistanceAtLeast.eq_of_close (h : DistanceAtLeast C d) {c c' y : ι → A} (hc : c ∈ C) (hc' : c' ∈ C)
    (hy : (hammingDist y c + hammingDist y c' : ℝ) < d) : c = c' := by
  by_contra hne
  have : (hammingDist c c' : ℝ) ≤ hammingDist y c + hammingDist y c' := by
    exact_mod_cast hammingDist_triangle_left c c' y
  linarith [h c hc c' hc' hne]

/-- Erasure decoding: a codeword is determined by its symbols outside any set smaller than the minimum distance. -/
theorem DistanceAtLeast.eq_of_agree (h : DistanceAtLeast C d) {c c' : ι → A} (hc : c ∈ C) (hc' : c' ∈ C) {S : Finset ι}
    (hS : (#S : ℝ) < d) (hagree : ∀ i, i ∉ S → c i = c' i) : c = c' := by
  by_contra hne
  have : (hammingDist c c' : ℝ) ≤ #S := Nat.cast_le.2 (hammingDist_le_card hagree)
  linarith [h c hc c' hc' hne]

/-- **Singleton's bound**: a code of length `n` and distance more than `r` has at most `q ^ (n - r)` words. -/
theorem DistanceAtLeast.card_le [Fintype A] {r : ℕ} (h : DistanceAtLeast C d) (hd : r < d) (hr : r ≤ Fintype.card ι) :
    Nat.card C ≤ Fintype.card A ^ (Fintype.card ι - r) := by
  classical
  obtain ⟨S, -, rfl⟩ := exists_subset_card_eq (s := (univ : Finset ι)) hr
  have inj : Function.Injective fun (c : C) (i : (Sᶜ : Finset ι)) => c.1 i := fun c c' e =>
    Subtype.ext (h.eq_of_agree c.2 c'.2 hd fun i hi => congrFun e ⟨i, mem_compl.2 hi⟩)
  refine (Nat.card_le_card_of_injective _ inj).trans_eq ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_coe, card_compl]

end Code

namespace LinearCode

variable {F ι κ : Type*} [Field F] {C D : LinearCode F ι} {d d' : ℝ}

/-! ## Membership -/

theorem row_mem_ofGenerator (G : Matrix κ ι F) (j : κ) : G j ∈ ofGenerator G := Submodule.subset_span ⟨j, rfl⟩

theorem ofGenerator_le {G : Matrix κ ι F} : ofGenerator G ≤ C ↔ ∀ j, G j ∈ C :=
  Submodule.span_le.trans Set.range_subset_iff

/-- The codewords are the encodings `x G` of the messages `x`. -/
theorem mem_ofGenerator [Fintype κ] {G : Matrix κ ι F} {c : ι → F} : c ∈ ofGenerator G ↔ ∃ x, x ᵥ* G = c := by
  simp only [ofGenerator, Submodule.mem_span_range_iff_exists_fun, vecMul_eq_sum]

theorem ofGenerator_eq_range [Fintype κ] (G : Matrix κ ι F) : ofGenerator G = LinearMap.range G.vecMulLinear :=
  Submodule.ext fun _ => mem_ofGenerator

@[simp] theorem mem_ofParityCheck [Fintype ι] {H : Matrix κ ι F} {x : ι → F} : x ∈ ofParityCheck H ↔ H *ᵥ x = 0 := Iff.rfl

theorem mem_dual [Fintype ι] {x : ι → F} : x ∈ C.dual ↔ ∀ c ∈ C, c ⬝ᵥ x = 0 := Iff.rfl

theorem mem_restrict {f : κ → ι} {y : κ → F} : y ∈ C.restrict f ↔ ∃ c ∈ C, c ∘ f = y := Iff.rfl

theorem mem_vanishingOn {S : Set ι} {c : ι → F} : c ∈ C.vanishingOn S ↔ c ∈ C ∧ ∀ i ∈ S, c i = 0 := Iff.rfl

theorem vanishingOn_le (C : LinearCode F ι) (S : Set ι) : C.vanishingOn S ≤ C := fun _ h => h.1

/-! ## Dimension -/

theorem dim_le_card [Fintype ι] (C : LinearCode F ι) : C.dim ≤ Fintype.card ι :=
  (Submodule.finrank_le C).trans_eq (Module.finrank_fintype_fun_eq_card F)

theorem dim_ofGenerator_le [Fintype κ] (G : Matrix κ ι F) : (ofGenerator G).dim ≤ Fintype.card κ :=
  finrank_range_le_card fun j => G j

theorem dim_ofGenerator [Fintype κ] {G : Matrix κ ι F} (h : ∀ x, x ᵥ* G = 0 → x = 0) :
    (ofGenerator G).dim = Fintype.card κ :=
  finrank_span_eq_card (Fintype.linearIndependent_iff.2 fun x hx => congrFun (h x ((vecMul_eq_sum x G).trans hx)))

/-- Each parity check lowers the dimension by at most one. -/
theorem card_le_dim_ofParityCheck_add [Fintype ι] [Fintype κ] (H : Matrix κ ι F) :
    Fintype.card ι ≤ (ofParityCheck H).dim + Fintype.card κ := by
  have h := LinearMap.finrank_range_add_finrank_ker H.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at h
  rw [← h, add_comm]
  exact Nat.add_le_add_left (dim_le_card (LinearMap.range H.mulVecLin)) _

/-- A linear code of dimension `k` has `q ^ k` words. -/
theorem natCard_eq [Fintype F] [Finite ι] (C : LinearCode F ι) : Nat.card C = Fintype.card F ^ C.dim := by
  rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card]

/-- The rate of a linear code is its rate as a set of words. -/
theorem rate_eq [Fintype F] [Fintype ι] (C : LinearCode F ι) : C.rate = Code.rate (C : Set (ι → F)) := by
  have h : 0 < Real.log (Fintype.card F) := Real.log_pos (by exact_mod_cast Fintype.one_lt_card)
  have hC : Nat.card (C : Set (ι → F)) = Fintype.card F ^ C.dim := natCard_eq C
  rw [Code.rate, hC, Nat.cast_pow, Real.log_pow, mul_div_mul_right _ _ h.ne', rate]

/-- What is seen at some positions and what vanishes there make up the whole dimension. -/
theorem dim_restrict_add_dim_vanishingOn [Finite ι] (C : LinearCode F ι) (f : κ → ι) :
    (C.restrict f).dim + (C.vanishingOn (Set.range f)).dim = C.dim := by
  let φ := (LinearMap.funLeft F F f).comp C.subtype
  have hr : LinearMap.range φ = C.restrict f := by rw [LinearMap.range_comp, Submodule.range_subtype]; rfl
  have e : LinearMap.ker φ ≃ₗ[F] C.vanishingOn (Set.range f) :=
    { toFun := fun c => ⟨c.1.1, c.1.2, fun _ ⟨j, e⟩ => e ▸ congrFun (LinearMap.mem_ker.1 c.2) j⟩
      invFun := fun c => ⟨⟨c.1, c.2.1⟩, LinearMap.mem_ker.2 (funext fun j => c.2.2 _ ⟨j, rfl⟩)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h := LinearMap.finrank_range_add_finrank_ker φ
  rwa [hr, e.finrank_eq] at h

/-- Vanishing at a position lowers the dimension by at most one. -/
theorem dim_le_dim_vanishingOn_add [Finite ι] (C : LinearCode F ι) (S : Finset ι) :
    C.dim ≤ (C.vanishingOn S).dim + #S := by
  have h := dim_restrict_add_dim_vanishingOn C (Subtype.val : S → ι)
  have hS : Set.range (Subtype.val : S → ι) = S := by ext i; simp
  have := dim_le_card (C.restrict (Subtype.val : S → ι))
  rw [hS] at h
  rw [Fintype.card_coe] at this
  omega

/-- A linear code has subcodes of every smaller dimension. -/
theorem exists_le_dim_eq [Finite ι] (C : LinearCode F ι) {k : ℕ} (hk : k ≤ C.dim) : ∃ D : LinearCode F ι, D ≤ C ∧ D.dim = k := by
  let b := Module.finBasis F C
  have li := (b.linearIndependent.comp _ (Fin.castLE_injective hk)).map' C.subtype (Submodule.ker_subtype C)
  refine ⟨_, Submodule.span_le.2 ?_, (finrank_span_eq_card li).trans (Fintype.card_fin k)⟩
  rintro _ ⟨j, rfl⟩
  exact (b _).2

/-! ## Distance -/

variable [Fintype ι] [DecidableEq F]

/-- The least weight of a nonzero codeword is the least distance between two codewords. -/
theorem distanceAtLeast_iff : C.DistanceAtLeast d ↔ Code.DistanceAtLeast (C : Set (ι → F)) d :=
  ⟨fun h x hx y hy hxy => hammingDist_eq_hammingNorm_sub x y ▸ h _ (C.sub_mem hx hy) (sub_ne_zero.2 hxy),
    fun h c hc h0 => h c hc 0 C.zero_mem h0⟩

theorem le_minDist_iff {d : ℕ} : (d : ℕ∞) ≤ C.minDist ↔ C.DistanceAtLeast d :=
  Code.le_minDist_iff.trans distanceAtLeast_iff.symm

theorem distanceAtLeast_natCast_iff {d : ℕ} : C.DistanceAtLeast d ↔ ∀ c ∈ C, c ≠ 0 → d ≤ hammingNorm c := by
  simp only [DistanceAtLeast, Nat.cast_le]

theorem distanceAtLeast_succ_iff {r : ℕ} : C.DistanceAtLeast (r + 1) ↔ ∀ c ∈ C, hammingNorm c ≤ r → c = 0 := by
  rw [← Nat.cast_succ, distanceAtLeast_natCast_iff]
  exact forall₂_congr fun c _ => by rw [not_imp_comm, Nat.not_le, Nat.lt_succ_iff]

theorem DistanceAtLeast.mono (h : C.DistanceAtLeast d) (hD : D ≤ C) (hd : d' ≤ d) : D.DistanceAtLeast d' :=
  fun c hc h0 => hd.trans (h c (hD hc) h0)

theorem DistanceAtLeast.eq_zero (h : C.DistanceAtLeast d) {c : ι → F} (hc : c ∈ C) (hw : (hammingNorm c : ℝ) < d) : c = 0 :=
  Classical.byContradiction fun h0 => not_lt.2 (h c hc h0) hw

/-- A light error is determined by its syndrome. -/
theorem DistanceAtLeast.eq_of_syndrome_eq {H : Matrix κ ι F} (h : (ofParityCheck H).DistanceAtLeast d) {e e' : ι → F}
    (hs : H *ᵥ e = H *ᵥ e') (hw : (hammingNorm e + hammingNorm e' : ℝ) < d) : e = e' := by
  refine sub_eq_zero.1 (h.eq_zero (by rw [mem_ofParityCheck, mulVec_sub, hs, sub_self]) (lt_of_le_of_lt ?_ hw))
  exact_mod_cast hammingNorm_sub_le e e'

/-- **Singleton's bound** for linear codes, over any field: distance more than `r` leaves dimension at most `n - r`. -/
theorem DistanceAtLeast.dim_add_le {r : ℕ} (h : C.DistanceAtLeast d) (hd : r < d) (hr : r ≤ Fintype.card ι) :
    C.dim + r ≤ Fintype.card ι := by
  classical
  obtain ⟨S, -, rfl⟩ := exists_subset_card_eq (s := (univ : Finset ι)) hr
  have h0 : C.vanishingOn (Sᶜ : Finset ι) = ⊥ := (Submodule.eq_bot_iff _).2 fun c hc =>
    h.eq_zero hc.1 (lt_of_le_of_lt (Nat.cast_le.2 (hammingNorm_le_card fun i hi => hc.2 i (mem_compl.2 hi))) hd)
  have h1 : (C.vanishingOn (Sᶜ : Finset ι)).dim = 0 := Submodule.finrank_eq_zero.2 h0
  have := dim_le_dim_vanishingOn_add C Sᶜ
  rw [card_compl] at this
  omega

end LinearCode
