import Shared.Quantum.Permutation.Soundness

/-! # The embedding of a family of independent oracles

It is the tensor product of the embeddings of the members. A query concerns one member `m`. Once the databases of the others
are fixed, what is left is a vector for that member alone, whose degree is no larger. -/

noncomputable section
namespace Shared.Quantum.IdealOracle
open Matrix Finset Function
variable {Φ Z A E M : Type} [Fintype M] [DecidableEq M]

namespace Product

theorem prod_ite_eq_mul (m : M) (u v : M → ℂ) : ∏ j, (if j = m then u j else v j) = u m * ∏ j ∈ univ.erase m, v j := by
  rw [← mul_prod_erase _ _ (mem_univ m), ite_eq_left rfl, prod_congr rfl fun j hj => ite_eq_right (mem_erase.1 hj).1]

theorem sum_prod_mul_prod [Fintype Φ] (a χ : M → Ket Φ) : ∑ φ : M → Φ, (∏ j, a j (φ j)) * ∏ j, χ j (φ j) = ∏ j, a j ⬝ᵥ χ j := by
  simp only [dotProduct, ← prod_mul_distrib]
  exact (Fintype.prod_sum fun j φ => a j φ * χ j φ).symm

/-- Two sums over tuples can be compared along one coordinate. -/
theorem sum_le_of_update {D : Type} [Fintype D] [Nonempty D] (m : M) {f g : (M → D) → ℝ}
    (h : ∀ K, ∑ J, f (update K m J) ≤ ∑ J, g (update K m J)) : ∑ K, f K ≤ ∑ K, g K := by
  have count (f : (M → D) → ℝ) : ∑ K, ∑ J, f (update K m J) = Fintype.card D * ∑ K, f K := by
    have : Involutive fun p : (M → D) × D => (update p.1 m p.2, p.1 m) := fun p => by simp
    have := this.bijective.sum_comp fun p => f p.1
    simpa [Fintype.sum_prod_type, mul_sum] using this
  have := sum_le_sum (s := univ) fun K _ => h K
  rw [count, count] at this
  exact le_of_mul_le_mul_left this (Nat.cast_pos.2 Fintype.card_pos)

variable [Fintype E] [DecidableEq E] {O : IdealOracle Φ Z A E} {m : M} {z : Z} {t : ℕ} {K : M → Finset E}

/-! ## Degrees -/

theorem completions_family (I : Finset (M × E)) : (O.family M).completions I = fun φ => ∏ m, O.completions (slice I m) (φ m) := by
  ext φ
  by_cases h : (O.family M).Contains φ I
  · exact (ite_eq_left h).trans (prod_eq_one fun m _ => ite_eq_left (contains_family.1 h m)).symm
  · obtain ⟨m, hm⟩ := not_forall.1 (mt contains_family.2 h)
    exact (ite_eq_right h).trans (prod_eq_zero (f := fun m => O.completions (slice I m) (φ m)) (mem_univ m) (ite_eq_right hm)).symm

theorem member_mem_degreeLE (m : M) {ψ : Ket Φ} (h : ψ ∈ O.degreeLE t) : (fun φ => ψ (φ m)) ∈ (O.family M).degreeLE t := by
  refine degreeLE_induction (p := fun ψ : Ket Φ => (fun φ : M → Φ => ψ (φ m)) ∈ (O.family M).degreeLE t) (fun I hI => ?_)
    (fun _ _ h h' => (Submodule.add_mem _ h h' :)) (fun c _ h => (Submodule.smul_mem _ c h :)) ψ h
  have : (fun φ => O.completions I (φ m)) = (O.family M).completions (I.image (m, ·)) := by
    ext φ
    have : (O.family M).Contains φ (I.image (m, ·)) ↔ O.Contains (φ m) I := forall_mem_image
    by_cases h : O.Contains (φ m) I <;> simp [completions, this, h]
  exact this ▸ completions_mem_degreeLE (card_image_le.trans hI)

/-! ## One member, with the others fixed -/

/-- The database of the family in which member `m` has `J`, and the others are as in `K`. -/
def among (K : M → Finset E) (m : M) : Finset E ↪ Finset (M × E) :=
  ⟨fun J => slices.symm (update K m J), slices.symm.injective.comp (update_injective K m)⟩

theorem slice_among (J : Finset E) : slice (among K m J) = update K m J := slice_slices_symm _

theorem mem_among {J : Finset E} {j : M} {e : E} : (j, e) ∈ among K m J ↔ e ∈ update K m J j := by rw [← mem_slice, slice_among]

theorem isDatabase_among {J : Finset E} :
    (O.family M).IsDatabase (among K m J) ↔ O.IsDatabase J ∧ ∀ j, j ≠ m → O.IsDatabase (K j) := by
  rw [isDatabase_family, slice_among]
  exact forall_update_iff K fun _ => O.IsDatabase

theorem compress_among [Fintype A] {h : Ket (Finset (M × E))} (support : ∀ I, h I ≠ 0 → (O.family M).IsDatabase I) (J : Finset E) :
    ((O.family M).compress (m, z) *ᵥ h) (among K m J) = (O.compress z *ᵥ fun J => h (among K m J)) J := by
  by_cases hK : ∀ j, j ≠ m → O.IsDatabase (K j)
  swap
  · have no (J) : ¬(O.family M).IsDatabase (among K m J) := fun h => hK (isDatabase_among.1 h).2
    have zero (J) : h (among K m J) = 0 := by_contra fun h => no J (support _ h)
    rw [compress_mulVec_of_not_isDatabase _ (no J)]
    simp [zero, mulVec, dotProduct]
  refine compressAlong_mulVec_map (O.forget_forget z) (forget_forget _ _) (among K m) (fun J => ?_) (fun I J e => ?_) h J
  · by_cases hJ : O.IsDatabase J
    · ext ⟨j, e⟩
      rw [(isDatabase_among.2 ⟨hJ, hK⟩).mem_forget]
      by_cases hj : j = m <;> simp [mem_among, hj, hJ.mem_forget, family]
    · rw [forget_of_not_isDatabase hJ, forget_of_not_isDatabase fun h => hJ (isDatabase_among.1 h).1]
  · refine ⟨slice I m, Finset.ext fun ⟨j, k⟩ => ?_⟩
    by_cases hj : j = m
    · simp [mem_among, hj]
    have : (j, k) ∈ (O.family M).forget (m, z) I ↔ (j, k) ∈ I := by
      by_cases hI : (O.family M).IsDatabase I
      · rw [hI.mem_forget]; simp [family, hj]
      · rw [forget_of_not_isDatabase hI]
    simpa [e, mem_among, hj] using this

/-! ## Tensor products -/

def tensor (B : M → Matrix (Finset E) Φ ℂ) : Matrix (Finset (M × E)) (M → Φ) ℂ := of fun I φ => ∏ m, B m (slice I m) (φ m)

theorem ne_zero_of_tensor {B : M → Matrix (Finset E) Φ ℂ} {I φ} (h : tensor B I φ ≠ 0) (m : M) : B m (slice I m) (φ m) ≠ 0 :=
  fun e => h (prod_eq_zero (f := fun m => B m (slice I m) (φ m)) (mem_univ m) e)

variable [Fintype Φ] {B : M → Matrix (Finset E) Φ ℂ}

theorem tensor_mulVec_prod (χ : M → Ket Φ) (I : Finset (M × E)) :
    (tensor B *ᵥ fun φ => ∏ m, χ m (φ m)) I = ∏ m, (B m *ᵥ χ m) (slice I m) :=
  sum_prod_mul_prod (fun m => B m (slice I m)) χ

theorem tensor_size {k : M → ℕ} (h : ∀ m t, ∀ ψ ∈ O.degreeLE t, ∀ I, (B m *ᵥ ψ) I ≠ 0 → #I ≤ t + k m) {ψ : Ket (M → Φ)}
    (hψ : ψ ∈ (O.family M).degreeLE t) {I : Finset (M × E)} (hI : (tensor B *ᵥ ψ) I ≠ 0) : #I ≤ t + ∑ m, k m := by
  by_contra large
  refine hI (mulVec_eq_zero_of_mem_degreeLE hψ fun J hJ => by_contra fun ne => large ?_)
  rw [completions_family, tensor_mulVec_prod] at ne
  have := sum_le_sum (s := univ) fun m _ => h m _ _ (completions_mem_degreeLE le_rfl) _ (prod_ne_zero_iff.1 ne m (mem_univ m))
  rw [sum_add_distrib, sum_card_slice, sum_card_slice] at this
  omega

variable [DecidableEq Φ]

theorem isIsometry_tensor (h : ∀ m, IsIsometry (B m)) : IsIsometry (tensor B) := isIsometry_of_normSq fun ψ =>
  (normSq_comp_equiv (tensorPi B *ᵥ ψ) slices).trans ((isIsometry_tensorPi h).normSq_mulVec ψ)

/-- Embeds all members but `m` by `W`, and takes the component on which their databases are as in `K`. -/
def others (W : Matrix (Finset E) Φ ℂ) (K : M → Finset E) (m : M) : Matrix Φ (M → Φ) ℂ :=
  of fun φ₀ φ => ∏ j, if j = m then ket φ₀ (φ j) else W (K j) (φ j)

theorem tensor_mulVec_among (V W : Matrix (Finset E) Φ ℂ) (ψ : Ket (M → Φ)) (J : Finset E) :
    (tensor (fun j => if j = m then V else W) *ᵥ ψ) (among K m J) = (V *ᵥ others W K m *ᵥ ψ) J := by
  rw [mulVec_mulVec]
  refine sum_congr rfl fun φ _ => congrArg (· * ψ φ) ?_
  have (j : M) : (if j = m then V else W) (update K m J j) (φ j) = if j = m then V J (φ j) else W (K j) (φ j) := by
    by_cases hj : j = m <;> simp [hj]
  simp only [tensor, others, of_apply, Matrix.mul_apply, slice_among, this, prod_ite_eq_mul]
  simp [ket_apply]

theorem others_mem_degreeLE (W : Matrix (Finset E) Φ ℂ) {ψ : Ket (M → Φ)} (h : ψ ∈ (O.family M).degreeLE t) :
    others W K m *ᵥ ψ ∈ O.degreeLE t := by
  refine degreeLE_induction (p := fun ψ => others W K m *ᵥ ψ ∈ O.degreeLE t) (fun I hI => ?_)
    (fun _ _ h h' => by rw [mulVec_add]; exact add_mem h h') (fun c _ h => by rw [mulVec_smul]; exact Submodule.smul_mem _ c h) ψ h
  have : others W K m *ᵥ (O.family M).completions I =
      (∏ j ∈ univ.erase m, W (K j) ⬝ᵥ O.completions (slice I j)) • O.completions (slice I m) := by
    ext φ₀
    rw [completions_family, Pi.smul_apply, smul_eq_mul, mul_comm, ← prod_ite_eq_mul m fun j => O.completions (slice I j) φ₀]
    refine (sum_prod_mul_prod (fun j φ => if j = m then ket φ₀ φ else W (K j) φ) _).trans (prod_congr rfl fun j _ => ?_)
    by_cases hj : j = m <;> simp [hj, dotProduct, ket_apply]
  exact this ▸ Submodule.smul_mem _ _ (completions_mem_degreeLE ((card_slice_le I m).trans hI))

end Product

open Product
variable [Fintype E] [DecidableEq E] [Fintype Φ] [DecidableEq Φ] [Fintype A] {O : IdealOracle Φ Z A E}

variable (M) in
/-- The tensor product of one embedding for each member of the family. -/
def Embedding.family (e : O.Embedding) : (O.family M).Embedding where
  W := Product.tensor fun _ => e.W
  Wz z := Product.tensor fun j => if j = z.1 then e.Wz z.2 else e.W
  isIsometry := isIsometry_tensor fun _ => e.isIsometry
  isIsometry_at z := isIsometry_tensor fun j => by split_ifs; exacts [e.isIsometry_at _, e.isIsometry]
  isDatabase _ _ h := isDatabase_family.2 fun m => e.isDatabase _ _ (ne_zero_of_tensor h m)
  isDatabase_at z _ _ h := isDatabase_family.2 fun m => by
    have := ne_zero_of_tensor h m
    split_ifs at this
    exacts [e.isDatabase_at _ _ _ this, e.isDatabase _ _ this]
  uniform := by
    have : uniformKet (M → Φ) = fun φ => ∏ m, uniformKet Φ (φ m) := by
      have (n : ℕ) : √((Fintype.card Φ : ℝ) ^ n) = √(Fintype.card Φ : ℝ) ^ n := by
        rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow, Real.mul_self_sqrt (Nat.cast_nonneg _)]
      ext; simp [uniformKet, this]
    ext I
    rw [this, tensor_mulVec_prod, e.uniform]
    obtain rfl | ⟨⟨m, k⟩, h⟩ := I.eq_empty_or_nonempty
    · simp [slice]
    · rw [ket_of_ne (ne_empty_of_mem h),
        prod_eq_zero (f := fun m => ket ∅ (slice I m)) (mem_univ m) (ket_of_ne (ne_empty_of_mem (mem_slice.2 h)))]
  size _ _ hψ _ h := by simpa using tensor_size (k := fun _ => 0) (fun _ => e.size) hψ h
  size_at z _ _ hψ _ h := by
    simpa using tensor_size (k := fun j => if j = z.1 then 1 else 0) (fun j => by split_ifs; exacts [e.size_at _, e.size]) hψ h
  degree I := by
    simpa [Product.tensor, sum_card_slice, conjTranspose_apply] using
      prod_mem_degreeLE univ fun m => member_mem_degreeLE m (e.degree (slice I m))
  valid := by
    rintro ⟨m, z⟩ ψ
    refine validAlong_forget.2 fun J hz => ?_
    by_cases hJ : (O.family M).IsDatabase J
    swap
    · exact sum_eq_zero fun a ha => (hJ ((mem_answers.1 ha).mono (subset_insert _ _))).elim
    rw [answers_family hJ, ← validAlong_forget.1 (e.valid z (others e.W (slice J) m *ᵥ ψ)) _ (mt defined_family.2 hz)]
    refine sum_congr rfl fun a _ => ?_
    have : among (slice J) m (insert (O.entry z a) (slice J m)) = insert ((O.family M).entry (m, z) a) J := by
      ext ⟨j, k⟩; by_cases hj : j = m <;> simp [mem_among, hj, IdealOracle.family]
    rw [← tensor_mulVec_among, this]
    simp only [ite_self]
  read z _ _ h := mem_slice.1 (e.read z.2 _ _ (by simpa using ne_zero_of_tensor h z.1))

theorem Embedding.family_W (e : O.Embedding) (I : Finset (M × E)) (φ : M → Φ) :
    (e.family M).W I φ = ∏ m, e.W (slice I m) (φ m) := rfl

/-- A family has the same error as one of its members. -/
theorem Embedding.Close.family {e : O.Embedding} {t : ℕ} {ε : ℝ} (h : e.Close t ε) (hε : 0 ≤ ε) : (e.family M).Close t ε := by
  rintro ⟨m, z⟩ ψ hψ
  rw [← Real.sqrt_sq hε]
  refine norm₂_le_sqrt_mul ?_
  rw [← (e.family M).isIsometry.normSq_mulVec ψ, ← normSq_comp_equiv _ slices.symm, ← normSq_comp_equiv (_ *ᵥ ψ) slices.symm,
    normSq, normSq, mul_sum]
  refine sum_le_of_update m fun K => ?_
  have hW (J) : ((e.family M).W *ᵥ ψ) (among K m J) = (e.W *ᵥ others e.W K m *ᵥ ψ) J := by
    rw [← tensor_mulVec_among]; simp only [ite_self]; rfl
  have hWz (J) : ((e.family M).Wz (m, z) *ᵥ ψ) (among K m J) = _ := tensor_mulVec_among (e.Wz z) e.W ψ J
  have fold (J) : slices.symm (update K m J) = among K m J := rfl
  have := pow_le_pow_left₀ (norm₂_nonneg _) (h z _ (others_mem_degreeLE (K := K) (m := m) e.W hψ)) 2
  rw [mul_pow, norm₂_sq, norm₂_sq, ← e.isIsometry.normSq_mulVec (others e.W K m *ᵥ ψ)] at this
  simp only [Function.comp_apply, Pi.sub_apply, fold, compress_among fun _ => (e.family M).isDatabase_of_ne_zero (ψ := ψ), hW, hWz,
    ← mul_sum]
  exact this

end Shared.Quantum.IdealOracle
