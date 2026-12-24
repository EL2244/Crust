import Shared.Quantum.Permutation.Definitions
import Shared.Quantum.Operators

/-! # The compression operator

Throughout, `f` is idempotent. Its fibre over `J` consists of `J` and the extensions of `J`, and compression acts on each
fibre separately. -/

noncomputable section
namespace Shared.Quantum
open Matrix Finset
variable {D D' : Type} [Fintype D] [DecidableEq D] [Fintype D'] [DecidableEq D'] {f : D → D} {I J : D} {h : Ket D}

/-! ## Extensions -/

@[simp] theorem mem_extensions : I ∈ extensions f J ↔ f I = J ∧ I ≠ J := by simp [extensions]

theorem mem_extensions_self (hI : f I ≠ I) : I ∈ extensions f (f I) := mem_extensions.2 ⟨rfl, hI.symm⟩

theorem eq_of_extensions_nonempty (hf : ∀ I, f (f I) = f I) (hJ : (extensions f J).Nonempty) : f J = J := by
  obtain ⟨I, hI⟩ := hJ
  rw [← (mem_extensions.1 hI).1, hf]

theorem sum_extensions {M : Type} [AddCommMonoid M] (f : D → D) (g : D → M) :
    ∑ J, ∑ I ∈ extensions f J, g I = ∑ I with f I ≠ I, g I := by
  rw [← sum_fiberwise {I | f I ≠ I} f g]
  refine sum_congr rfl fun J _ => sum_congr ?_ fun _ _ => rfl
  ext I
  simp only [mem_extensions, mem_filter, mem_univ, true_and]
  grind

/-- The amplitude of each extension of `J` in their uniform superposition. -/
def extensionAmp (f : D → D) (J : D) : ℝ := (√(#(extensions f J) : ℝ))⁻¹

theorem extensionAmp_nonneg (f : D → D) (J : D) : 0 ≤ extensionAmp f J := inv_nonneg.2 (Real.sqrt_nonneg _)

theorem extensionAmp_sq (f : D → D) (J : D) : extensionAmp f J ^ 2 = (#(extensions f J) : ℝ)⁻¹ := by
  rw [extensionAmp, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

theorem card_mul_extensionAmp_sq (hJ : (extensions f J).Nonempty) :
    (#(extensions f J) : ℂ) * (extensionAmp f J : ℂ) ^ 2 = 1 := by
  have : (#(extensions f J) : ℝ) * extensionAmp f J ^ 2 = 1 := by
    rw [extensionAmp_sq, mul_inv_cancel₀ (Nat.cast_ne_zero.2 (card_pos.2 hJ).ne')]
  exact_mod_cast this

theorem uniformOver_extensions (f : D → D) (J I : D) :
    uniformOver (extensions f J) I = if I ∈ extensions f J then (extensionAmp f J : ℂ) else 0 := rfl

theorem braket_uniformOver_extensions (f : D → D) (J : D) (h : Ket D) :
    braket (uniformOver (extensions f J)) h = extensionAmp f J * ∑ I ∈ extensions f J, h I := by
  rw [mul_sum, braket_def, ← sum_subset (subset_univ (extensions f J)) fun I _ hI => by
    rw [uniformOver_extensions, ite_eq_right hI, star_zero, zero_mul]]
  exact sum_congr rfl fun I hI => by rw [uniformOver_extensions, ite_eq_left hI]; simp

/-! ## The amplitudes after compression -/

theorem compressAlong_mulVec_eq (f : D → D) (h : Ket D) :
    compressAlong f *ᵥ h = h - ∑ J with (extensions f J).Nonempty,
      (h J - extensionAmp f J * ∑ I ∈ extensions f J, h I) • (ket J - uniformOver (extensions f J)) := by
  simp only [compressAlong, sub_mulVec, one_mulVec, sum_mulVec, ketbra_mulVec, braket_sub_left, braket_ket_left,
    braket_uniformOver_extensions]

theorem compressAlong_mulVec (hf : ∀ I, f (f I) = f I) (h : Ket D) (I : D) :
    (compressAlong f *ᵥ h) I = h I - if (extensions f (f I)).Nonempty then
      (h (f I) - extensionAmp f (f I) * ∑ I' ∈ extensions f (f I), h I') *
        (if f I = I then 1 else -(extensionAmp f (f I) : ℂ)) else 0 := by
  rw [compressAlong_mulVec_eq, Pi.sub_apply, Finset.sum_apply, sum_filter, Fintype.sum_eq_single (f I)]
  · have : (ket (f I) - uniformOver (extensions f (f I))) I = if f I = I then 1 else -(extensionAmp f (f I) : ℂ) := by
      by_cases hI : f I = I
      · simp [hI, uniformOver_extensions]
      · simp [hI, Ne.symm hI, uniformOver_extensions, ket_apply]
    rw [Pi.smul_apply, this, smul_eq_mul]
  · intro J hJ
    split_ifs with hne
    · have : I ≠ J := fun e => hJ (by rw [e, eq_of_extensions_nonempty hf hne])
      simp [uniformOver_extensions, ket_apply, this, hJ.symm]
    · rfl

/-- The amplitude of `J` becomes that of the uniform superposition of its extensions. -/
theorem compressAlong_mulVec_base (hf : ∀ I, f (f I) = f I) (h : Ket D) (hJ : (extensions f J).Nonempty) :
    (compressAlong f *ᵥ h) J = extensionAmp f J * ∑ I ∈ extensions f J, h I := by
  rw [compressAlong_mulVec hf, eq_of_extensions_nonempty hf hJ, ite_eq_left hJ, ite_eq_left rfl]
  ring

/-- An extension loses the mean amplitude of the extensions, and gains its share of the amplitude of `J`. -/
theorem compressAlong_mulVec_extension (hf : ∀ I, f (f I) = f I) (h : Ket D) (hI : I ∈ extensions f J) :
    (compressAlong f *ᵥ h) I =
      h I + extensionAmp f J * h J - (extensionAmp f J : ℂ) ^ 2 * ∑ I' ∈ extensions f J, h I' := by
  obtain ⟨rfl, hne⟩ := mem_extensions.1 hI
  rw [compressAlong_mulVec hf, ite_eq_left ⟨I, hI⟩, ite_eq_right hne.symm]
  ring

theorem compressAlong_mulVec_inert (hf : ∀ I, f (f I) = f I) (h : Ket D) (hI : ¬(extensions f (f I)).Nonempty) :
    (compressAlong f *ᵥ h) I = h I := by
  rw [compressAlong_mulVec hf, ite_eq_right hI, sub_zero]

/-- Compression does not move amplitude between fibres. -/
theorem compressAlong_mulVec_congr (hf : ∀ I, f (f I) = f I) {h h' : Ket D} (e : ∀ I', f I' = f I → h I' = h' I') :
    (compressAlong f *ᵥ h) I = (compressAlong f *ᵥ h') I := by
  rw [compressAlong_mulVec hf, compressAlong_mulVec hf, e I rfl, e (f I) (hf I),
    sum_congr rfl fun I' hI' => e I' (mem_extensions.1 hI').1]

theorem compressAlong_mulVec_eq_zero (hf : ∀ I, f (f I) = f I) (e : ∀ I', f I' = f I → h I' = 0) :
    (compressAlong f *ᵥ h) I = 0 := by
  rw [compressAlong_mulVec_congr hf (h' := 0) e, mulVec_zero, Pi.zero_apply]

theorem compressAlong_apply_of_ne (hf : ∀ I, f (f I) = f I) (e : f I ≠ f J) : compressAlong f I J = 0 := by
  simpa using compressAlong_mulVec_eq_zero hf (h := ket J) (I := I) fun I' hI' => ket_of_ne fun e' => e (by rw [← hI', e'])

/-- Compression commutes with any condition on the rest of the database. -/
theorem compressAlong_proj_mulVec (hf : ∀ I, f (f I) = f I) (p : D → Prop) (h : Ket D) :
    compressAlong f *ᵥ proj (fun I => p (f I)) *ᵥ h = proj (fun I => p (f I)) *ᵥ compressAlong f *ᵥ h := by
  classical
  ext I
  rw [proj_mulVec]
  split_ifs with hp
  · exact compressAlong_mulVec_congr hf fun I' e => by rw [proj_mulVec, ite_eq_left (by rwa [e])]
  · exact compressAlong_mulVec_eq_zero hf fun I' e => by rw [proj_mulVec, ite_eq_right (by rwa [e])]

/-- Compression commutes with a map that takes each fibre bijectively to a fibre. -/
theorem extensions_map {f' : D' → D'} (ι : D ↪ D') (comm : ∀ I, f' (ι I) = ι (f I))
    (onto : ∀ I' J, f' I' = ι J → ∃ I, ι I = I') (J : D) : extensions f' (ι J) = (extensions f J).map ι := by
  ext I'
  simp only [mem_extensions, mem_map]
  constructor
  · rintro ⟨e, ne⟩
    obtain ⟨I, rfl⟩ := onto I' J e
    exact ⟨I, ⟨ι.injective ((comm I).symm.trans e), fun e => ne (by rw [e])⟩, rfl⟩
  · rintro ⟨I, ⟨rfl, ne⟩, rfl⟩
    exact ⟨comm I, fun e => ne (ι.injective e)⟩

theorem compressAlong_mulVec_map {f' : D' → D'} (hf : ∀ I, f (f I) = f I) (hf' : ∀ I, f' (f' I) = f' I) (ι : D ↪ D')
    (comm : ∀ I, f' (ι I) = ι (f I)) (onto : ∀ I' J, f' I' = ι J → ∃ I, ι I = I') (h : Ket D') (I : D) :
    (compressAlong f' *ᵥ h) (ι I) = (compressAlong f *ᵥ fun I => h (ι I)) I := by
  simp only [compressAlong_mulVec hf, compressAlong_mulVec hf', comm, extensionAmp, extensions_map ι comm onto, sum_map,
    card_map, map_nonempty, ι.injective.eq_iff]

/-! ## Compression is a reflection -/

@[simp] theorem conjTranspose_compressAlong (f : D → D) : (compressAlong f)ᴴ = compressAlong f := by
  simp [compressAlong, conjTranspose_sum]

theorem star_compressAlong_apply (f : D → D) (I J : D) : star (compressAlong f I J) = compressAlong f I J := by
  have hu (K I : D) : (starRingEnd ℂ) (uniformOver (extensions f K) I) = uniformOver (extensions f K) I := by
    rw [uniformOver_extensions]; split_ifs <;> simp
  have h1 : (starRingEnd ℂ) ((1 : Op D) I J) = (1 : Op D) I J := by rw [one_apply]; split_ifs <;> simp
  simp [compressAlong, Matrix.sum_apply, ketbra_apply, hu, h1]

theorem compressAlong_compressAlong (hf : ∀ I, f (f I) = f I) (h : Ket D) :
    compressAlong f *ᵥ compressAlong f *ᵥ h = h := by
  ext I
  by_cases hJ : (extensions f (f I)).Nonempty
  swap
  · rw [compressAlong_mulVec_inert hf _ hJ, compressAlong_mulVec_inert hf _ hJ]
  have one := card_mul_extensionAmp_sq hJ
  have sum : extensionAmp f (f I) * ∑ I' ∈ extensions f (f I), (compressAlong f *ᵥ h) I' = h (f I) := by
    rw [sum_congr rfl fun I' hI' => compressAlong_mulVec_extension hf h hI', sum_sub_distrib, sum_add_distrib, sum_const,
      sum_const, nsmul_eq_mul, nsmul_eq_mul]
    linear_combination (h (f I) - extensionAmp f (f I) * ∑ I' ∈ extensions f (f I), h I') * one
  by_cases hI : f I = I
  · rw [hI] at hJ sum
    rw [compressAlong_mulVec_base hf _ hJ, sum]
  · rw [compressAlong_mulVec_extension hf _ (mem_extensions_self hI),
      compressAlong_mulVec_extension hf _ (mem_extensions_self hI), compressAlong_mulVec_base hf _ hJ]
    linear_combination (-(extensionAmp f (f I) : ℂ)) * sum

theorem compressAlong_mul_self (hf : ∀ I, f (f I) = f I) : compressAlong f * compressAlong f = 1 :=
  ext_ket fun I => by rw [← mulVec_mulVec, compressAlong_compressAlong hf, one_mulVec]

theorem isUnitary_compressAlong (hf : ∀ I, f (f I) = f I) : IsUnitary (compressAlong f) := by
  rw [IsUnitary, IsIsometry, conjTranspose_compressAlong, compressAlong_mul_self hf]

/-- How far compression moves a vector. -/
theorem normSq_compressAlong_sub (hf : ∀ I, f (f I) = f I) (h : Ket D) : normSq (compressAlong f *ᵥ h - h) =
    2 * ∑ J with (extensions f J).Nonempty, ‖h J - extensionAmp f J * ∑ I ∈ extensions f J, h I‖ ^ 2 := by
  have sq (x : ℂ) : (star x * x).re = ‖x‖ ^ 2 := by simp [Complex.sq_norm, Complex.normSq_apply]
  rw [normSq_sub, (isUnitary_compressAlong hf).normSq_mulVec, compressAlong_mulVec_eq, braket_sub_left, Complex.sub_re,
    ← normSq_eq_re, braket_sum_left, Complex.re_sum]
  simp only [braket_smul_left, braket_sub_left, braket_ket_left, braket_uniformOver_extensions, sq]
  ring

theorem compressAlong_ket (hf : ∀ I, f (f I) = f I) (hJ : (extensions f J).Nonempty) :
    compressAlong f *ᵥ ket J = uniformOver (extensions f J) := by
  have sum : ∑ I ∈ extensions f J, ket J I = 0 := sum_eq_zero fun I hI => ket_of_ne (mem_extensions.1 hI).2
  ext I
  rw [uniformOver_extensions]
  split_ifs with hI
  · rw [compressAlong_mulVec_extension hf _ hI, sum, ket_of_ne (mem_extensions.1 hI).2, ket_self]; ring
  · by_cases e : I = J
    · rw [e, compressAlong_mulVec_base hf _ hJ, sum, mul_zero]
    · exact compressAlong_mulVec_eq_zero hf fun I' hI' => ket_of_ne fun e' =>
        hI (mem_extensions.2 ⟨by rw [← hI', e', eq_of_extensions_nonempty hf hJ], e⟩)

theorem compressAlong_uniformOver (hf : ∀ I, f (f I) = f I) (hJ : (extensions f J).Nonempty) :
    compressAlong f *ᵥ uniformOver (extensions f J) = ket J := by
  rw [← compressAlong_ket hf hJ, compressAlong_compressAlong hf]

/-! ## Valid vectors -/

/-- Decompressing a valid vector leaves nothing on `J`. -/
theorem ValidAlong.compress_base (hh : ValidAlong f h) (hf : ∀ I, f (f I) = f I) (hJ : (extensions f J).Nonempty) :
    (compressAlong f *ᵥ h) J = 0 := by
  rw [compressAlong_mulVec_base hf h hJ, hh J, mul_zero]

/-- Decompressing a valid vector spreads the amplitude of `J` over its extensions. -/
theorem ValidAlong.compress_extension (hh : ValidAlong f h) (hf : ∀ I, f (f I) = f I) (hI : I ∈ extensions f J) :
    (compressAlong f *ᵥ h) I = h I + extensionAmp f J * h J := by
  rw [compressAlong_mulVec_extension hf h hI, hh J, mul_zero, sub_zero]

/-- Compressing a vector in which the entry is always there gives a valid vector. -/
theorem validAlong_compressAlong (hf : ∀ I, f (f I) = f I) (hh : ∀ J, (extensions f J).Nonempty → h J = 0) :
    ValidAlong f (compressAlong f *ᵥ h) := fun J => by
  obtain e | hJ := (extensions f J).eq_empty_or_nonempty
  · rw [e, sum_empty]
  rw [sum_congr rfl fun I hI => compressAlong_mulVec_extension hf h hI, hh J hJ, sum_sub_distrib, sum_add_distrib, sum_const,
    sum_const, nsmul_eq_mul, nsmul_eq_mul]
  linear_combination (-∑ I ∈ extensions f J, h I) * card_mul_extensionAmp_sq hJ

theorem ValidAlong.proj (hh : ValidAlong f h) (p : D → Prop) : ValidAlong f (proj (fun I => p (f I)) *ᵥ h) := fun J => by
  classical
  by_cases hp : p J
  · rw [← hh J]
    exact sum_congr rfl fun I hI => by rw [proj_mulVec, ite_eq_left (by rwa [(mem_extensions.1 hI).1])]
  · exact sum_eq_zero fun I hI => by rw [proj_mulVec, ite_eq_right (by rwa [(mem_extensions.1 hI).1])]

end Shared.Quantum
