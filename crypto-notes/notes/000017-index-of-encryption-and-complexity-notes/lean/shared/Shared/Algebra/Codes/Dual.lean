import Shared.Algebra.Codes.Basic

/-! # The dual of a linear code

Its dimension, generator and parity-check matrices, and the meaning of the dual distance. -/

noncomputable section

open Finset Matrix

namespace LinearCode

variable {F ι κ : Type*} [Field F] [Fintype ι] {C D : LinearCode F ι}

/-- The dual code is the orthogonal complement for the dot product. -/
theorem dual_eq_orthogonal (C : LinearCode F ι) : C.dual = LinearMap.BilinForm.orthogonal (dotProductBilin F F) C := rfl

theorem le_dual_comm : C ≤ D.dual ↔ D ≤ C.dual :=
  ⟨fun h d hd c hc => (dotProduct_comm c d).trans (h hc d hd), fun h c hc d hd => (dotProduct_comm d c).trans (h hd c hc)⟩

theorem dual_le_dual (h : C ≤ D) : D.dual ≤ C.dual := fun _ hx c hc => hx c (h hc)

theorem mem_dual_span {s : Set (ι → F)} {x : ι → F} : x ∈ dual (Submodule.span F s) ↔ ∀ c ∈ s, c ⬝ᵥ x = 0 := by
  refine ⟨fun h c hc => h c (Submodule.subset_span hc), fun h c hc => ?_⟩
  induction hc using Submodule.span_induction with
  | mem c hc => exact h c hc
  | zero => exact zero_dotProduct x
  | add a b _ _ ha hb => rw [add_dotProduct, ha, hb, add_zero]
  | smul a b _ hb => rw [smul_dotProduct, hb, smul_zero]

/-- A generator matrix of a code is a parity-check matrix of its dual. -/
theorem dual_ofGenerator (G : Matrix κ ι F) : (ofGenerator G).dual = ofParityCheck G := by
  ext x
  rw [ofGenerator, mem_dual_span, Set.forall_mem_range, mem_ofParityCheck, funext_iff]
  rfl

/-- A code of dimension `k` has a generator matrix with `k` independent rows. -/
theorem exists_generator (C : LinearCode F ι) {k : ℕ} (hk : C.dim = k) :
    ∃ G : Matrix (Fin k) ι F, ofGenerator G = C ∧ ∀ x, x ᵥ* G = 0 → x = 0 := by
  let b := Module.finBasisOfFinrankEq F C hk
  have li := b.linearIndependent.map' C.subtype (Submodule.ker_subtype C)
  have inj (x : Fin k → F) (hx : x ᵥ* of (fun j => (b j).1) = 0) : x = 0 :=
    funext (Fintype.linearIndependent_iff.1 li x ((vecMul_eq_sum x _).symm.trans hx))
  exact ⟨_, Submodule.eq_of_le_of_finrank_eq (ofGenerator_le.2 fun j => (b j).2)
    ((dim_ofGenerator inj).trans ((Fintype.card_fin k).trans hk.symm)), inj⟩

/-- If the rows of `H` are independent, then every syndrome occurs. -/
theorem exists_syndrome_eq [Fintype κ] {H : Matrix κ ι F} (h : ∀ x, x ᵥ* H = 0 → x = 0) (s : κ → F) : ∃ e, H *ᵥ e = s := by
  classical
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective Hᵀ.mulVecLin
    (LinearMap.ker_eq_bot'.2 fun x hx => h x ((mulVec_transpose H x).symm.trans hx))
  have h1 := congrArg LinearMap.toMatrix' hg
  rw [LinearMap.toMatrix'_comp, ← toLin'_apply', LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_id] at h1
  refine ⟨(LinearMap.toMatrix' g)ᵀ *ᵥ s, ?_⟩
  rw [mulVec_mulVec, ← transpose_transpose H, ← transpose_mul, h1, transpose_one, one_mulVec]

/-- The dimensions of a code and of its dual add up to the length. -/
theorem dim_add_dim_dual (C : LinearCode F ι) : C.dim + C.dual.dim = Fintype.card ι := by
  obtain ⟨G, hG, inj⟩ := C.exists_generator rfl
  have h := LinearMap.finrank_range_add_finrank_ker G.mulVecLin
  have hker : LinearMap.ker G.mulVecLin = C.dual := (dual_ofGenerator G).symm.trans (congrArg dual hG)
  rwa [hker, (LinearMap.range_eq_top (f := G.mulVecLin)).2 (exists_syndrome_eq inj), finrank_top,
    Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card] at h

theorem dim_dual (C : LinearCode F ι) : C.dual.dim = Fintype.card ι - C.dim := by
  have := C.dim_add_dim_dual; omega

@[simp] theorem dual_dual (C : LinearCode F ι) : C.dual.dual = C := by
  have h : C.dim = C.dual.dual.dim := by have := C.dim_add_dim_dual; have := C.dual.dim_add_dim_dual; omega
  exact (Submodule.eq_of_le_of_finrank_eq (le_dual_comm.1 le_rfl) h).symm

theorem dual_injective : Function.Injective (dual : LinearCode F ι → LinearCode F ι) :=
  fun C D h => by rw [← dual_dual C, h, dual_dual]

theorem dual_le_dual_iff : D.dual ≤ C.dual ↔ C ≤ D := by rw [le_dual_comm, dual_dual]

/-- A word is a codeword exactly when it passes every parity check. -/
theorem mem_iff_forall_dual {c : ι → F} : c ∈ C ↔ ∀ x ∈ C.dual, x ⬝ᵥ c = 0 := by rw [← mem_dual, dual_dual]

@[simp] theorem dual_bot : (⊥ : LinearCode F ι).dual = ⊤ := top_unique (le_dual_comm.1 bot_le)

@[simp] theorem dual_top : (⊤ : LinearCode F ι).dual = ⊥ := by rw [← dual_bot, dual_dual]

theorem dual_sup (C D : LinearCode F ι) : (C ⊔ D).dual = C.dual ⊓ D.dual :=
  eq_of_forall_le_iff fun E => by rw [le_dual_comm, sup_le_iff, le_inf_iff, le_dual_comm, le_dual_comm (C := D)]

theorem dual_inf (C D : LinearCode F ι) : (C ⊓ D).dual = C.dual ⊔ D.dual :=
  dual_injective (by rw [dual_sup, dual_dual, dual_dual, dual_dual])

theorem dual_ofParityCheck (H : Matrix κ ι F) : (ofParityCheck H).dual = ofGenerator H := by
  rw [← dual_ofGenerator, dual_dual]

/-- A code of length `n` and dimension `n - m` has a parity-check matrix with `m` independent rows. -/
theorem exists_parityCheck (C : LinearCode F ι) {m : ℕ} (hm : C.dim + m = Fintype.card ι) :
    ∃ H : Matrix (Fin m) ι F, ofParityCheck H = C ∧ ∀ x, x ᵥ* H = 0 → x = 0 := by
  obtain ⟨H, hH, inj⟩ := C.dual.exists_generator (k := m) (by have := C.dim_add_dim_dual; omega)
  exact ⟨H, by rw [← dual_ofGenerator, hH, dual_dual], inj⟩

/-- A dot product with a word that vanishes on `S` can be taken outside `S`. -/
theorem dotProduct_comp_val {S : Set ι} [DecidablePred (· ∈ S)] (c : ι → F) {x : ι → F} (hx : ∀ i ∈ S, x i = 0) :
    (c ∘ (Subtype.val : {i // i ∉ S} → ι)) ⬝ᵥ (x ∘ Subtype.val) = c ⬝ᵥ x := by
  refine (sum_subtype (univ.filter (· ∉ S)) (by simp) fun i => c i * x i).symm.trans ?_
  exact sum_subset (subset_univ _) fun i _ hi => by rw [hx i (by simpa using hi), mul_zero]

/-- Puncturing a code shortens its dual. -/
theorem dual_puncture (C : LinearCode F ι) (S : Set ι) [DecidablePred (· ∈ S)] : (C.puncture S).dual = C.dual.shorten S := by
  ext y
  constructor
  · intro hy
    let x : ι → F := fun i => if h : i ∈ S then 0 else y ⟨i, h⟩
    have hx : ∀ i ∈ S, x i = 0 := fun i hi => dite_eq_left hi
    have hxy : x ∘ Subtype.val = y := funext fun i => dite_eq_right i.2
    exact ⟨x, ⟨fun c hc => by rw [← dotProduct_comp_val c hx, hxy]; exact hy _ ⟨c, hc, rfl⟩, hx⟩, hxy⟩
  · rintro ⟨x, hx, rfl⟩ _ ⟨c, hc, rfl⟩
    exact (dotProduct_comp_val c hx.2).trans (hx.1 c hc)

/-- Shortening a code punctures its dual. -/
theorem dual_shorten (C : LinearCode F ι) (S : Set ι) [DecidablePred (· ∈ S)] : (C.shorten S).dual = C.dual.puncture S :=
  dual_injective (by rw [dual_puncture, dual_dual, dual_dual])

/-- The codewords take all values on `T` exactly when no nonzero parity check is supported in `T`. -/
theorem forall_exists_agree_iff (C : LinearCode F ι) (T : Finset ι) :
    (∀ y : ι → F, ∃ c ∈ C, ∀ i ∈ T, c i = y i) ↔ ∀ x ∈ C.dual, (∀ i, i ∉ T → x i = 0) → x = 0 := by
  classical
  constructor
  · intro h x hx hT
    refine dotProduct_eq_zero x fun y => ?_
    obtain ⟨c, hc, hcy⟩ := h y
    refine Eq.trans (sum_congr rfl fun i _ => ?_) (hx c hc)
    by_cases hi : i ∈ T
    · rw [hcy i hi, mul_comm]
    · rw [hT i hi, zero_mul, mul_zero]
  · intro h y
    have htop : C ⊔ vanishingOn ⊤ T = ⊤ := dual_injective <| by
      rw [dual_sup, dual_top, Submodule.eq_bot_iff]
      refine fun x hx => h x hx.1 fun i hi => ?_
      simpa using hx.2 (Pi.single i 1) ⟨trivial, fun j hj => Pi.single_eq_of_ne (fun e : j = i => hi (e ▸ hj)) _⟩
    obtain ⟨c, hc, z, hz, rfl⟩ := Submodule.mem_sup.1 (htop.ge (Submodule.mem_top (x := y)))
    exact ⟨c, hc, fun i hi => by rw [Pi.add_apply, hz.2 i hi, add_zero]⟩

/-- The dual distance exceeds `t` exactly when the codewords take all values on every set of at most `t` positions. -/
theorem dual_distanceAtLeast_iff [DecidableEq F] (C : LinearCode F ι) (t : ℕ) :
    C.dual.DistanceAtLeast (t + 1) ↔ ∀ T : Finset ι, #T ≤ t → ∀ y : ι → F, ∃ c ∈ C, ∀ i ∈ T, c i = y i := by
  simp only [distanceAtLeast_succ_iff, forall_exists_agree_iff]
  exact ⟨fun h T hT x hx h0 => h x hx ((hammingNorm_le_card h0).trans hT),
    fun h x hx hw => h {i | x i ≠ 0} hw x hx fun i hi => by simpa using hi⟩

end LinearCode
