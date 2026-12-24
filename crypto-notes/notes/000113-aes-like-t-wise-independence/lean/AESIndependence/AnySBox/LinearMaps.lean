import AESIndependence.AnySBox.TwoTori

/-!
# From the linear maps of the words to those of the column

This is the first rung of the climb inside a column: the cosine between `K`, the linear maps of the words before the
matrix, and `K'`, those after it. A vector that `K` fixes is far from being fixed by the root subgroups. For any matrix,
the three steps of Lemma 11.3 then show that it is far from being fixed by `K'`. For a matrix over the field, the two
tori give a better bound.
-/

noncomputable section
namespace AESIndependence.AnySBox
open Equiv

variable {ι F : Type} [Field F]

/-- The root subgroups for a vector and a form without zero entries, as in (11.3). -/
def Roots.of [DecidableEq ι] (o : ι) (u : ι → F) (φ : (ι → F) →ₗ[F] F) (one : u o = 1) (hu : ∀ i, u i ≠ 0)
    (hφ : ∀ i, φ (Pi.single i 1) ≠ 0) : Roots ι F where
  o := o
  v := u - Pi.single o 1
  ψ := φ - φ (Pi.single o 1) • .proj o
  v_zero := by simp [one]
  ψ_zero := by simp
  v_ne i h := by simp [h, hu]
  ψ_ne i h := by simp [h.symm, hφ]

variable [Fintype F] {a : ℕ} {M : (Fin a → F) ≃+ (Fin a → F)} {r μ : ℝ}

/-- The cosine between `K` and `K'`, in the linear group of the column, is at most `μ`. -/
def LinearCosLE (M : (Fin a → F) ≃+ (Fin a → F)) (μ : ℝ) : Prop :=
  CosLE (linearGroup (Fin a → F)) (wordwise (Fin a) F) (after (M.toEquiv : Perm (Fin a → F)) (wordwise (Fin a) F)) μ

omit [Fintype F] in
theorem after_linearGroup : after (M.toEquiv : Perm (Fin a → F)) (linearGroup (Fin a → F)) = linearGroup (Fin a → F) :=
  Subgroup.ext fun g => (Subgroup.le_normalizer (toEquiv_mem_linearGroup M) g).symm

/-- It is enough to find a subgroup of `K'` that moves every `K`-fixed vector far. -/
theorem LinearCosLE.of_far {X : Subgroup (Perm (Fin a → F))} {c : ℝ} (μ0 : 0 ≤ μ) (hμ : 1 - μ ^ 2 ≤ c)
    (inside : X ≤ after (M.toEquiv : Perm (Fin a → F)) (wordwise (Fin a) F))
    (far : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (ρ : OrthRep (Perm (Fin a → F)) E) (f : E),
      ρ.Fixed (wordwise (Fin a) F) f → ρ.avg (linearGroup (Fin a → F)) f = 0 → c * ‖f‖ ^ 2 ≤ ‖f - ρ.avg X f‖ ^ 2) :
    LinearCosLE M μ := by
  refine .of_sq_norm_avg_le wordwise_le_linearGroup
    ((Subgroup.comap_mono wordwise_le_linearGroup).trans (after_linearGroup (M := M)).le) μ0 fun ρ f hf h0 => ?_
  linarith [far ρ f hf h0, (ρ.isProjection X).sq_norm_sub f, ρ.sq_norm_avg_anti inside f,
    mul_le_mul_of_nonneg_right hμ (sq_nonneg ‖f‖)]

variable [DecidableEq F] [CharP F 2]

/-- **Lemma 11.4(a)** in the linear group, for words with at least `r²` values. -/
theorem linearCosLE_of_invertibleBlocks (ha : 2 ≤ a) (hM : InvertibleBlocks M) {w : ℕ} (hw : r = 2 ^ w) (two : 2 ≤ r)
    (hr : r ^ 2 ≤ Fintype.card F) (μ0 : 0 ≤ μ)
    (hμ : 1 - μ ^ 2 ≤ (1 - 1 / (r - 1)) * ((1 - r / (r ^ 2 - 1)) * (1 - 1 / (r + 1))) *
      ((1 - r⁻¹) * (1 - 4 / (r * (r - 1)))) / 2) : LinearCosLE M μ := by
  let _ := ZMod.algebra F 2
  have : Nontrivial (Fin a) := Fin.nontrivial_iff_two_le.2 ha
  obtain ⟨p₀, p₁, p₂, p₃⟩ : 0 < r ∧ 0 < r - 1 ∧ 0 < r ^ 2 - 1 ∧ 0 < r + 1 := by refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
  have one₁ : 1 / (r - 1) ≤ 1 := (div_le_one p₁).2 (by linarith)
  have one₂ : r / (r ^ 2 - 1) ≤ 1 := (div_le_one p₂).2 (by nlinarith)
  have one₃ : 1 / (r + 1) ≤ 1 := (div_le_one p₃).2 (by linarith)
  obtain ⟨B, inside, covers⟩ := exists_covers (ω₁ := 1 / (r - 1)) (ω₂ := r / (r ^ 2 - 1)) (ω₃ := 1 / (r + 1)) hM hw
    (by nlinarith) (by rw [div_mul_eq_mul_div, le_div_iff₀ p₁]; linarith)
    (by rw [div_mul_eq_mul_div, div_le_div_iff₀ p₀ p₂]; linarith)
    (by rw [div_mul_eq_mul_div, le_div_iff₀ p₃]; linarith) one₁ one₂
  let R : Roots (Fin a) F :=
    .of ⟨0, by omega⟩ 1 (∑ i, .proj i) rfl (fun _ => one_ne_zero) (by simp [LinearMap.sum_apply])
  refine .of_far μ0 hμ inside fun ρ f hf h0 => ?_
  have nonneg := mul_nonneg (sub_nonneg.2 one₁) (mul_nonneg (sub_nonneg.2 one₂) (sub_nonneg.2 one₃))
  generalize (1 - 1 / (r - 1)) * ((1 - r / (r ^ 2 - 1)) * (1 - 1 / (r + 1))) = c at covers nonneg ⊢
  linarith [covers {R.o} ρ f hf, covers {R.o}ᶜ ρ f hf,
    mul_le_mul_of_nonneg_left (R.far_from_across two hr ρ hf h0) nonneg]

/-- **Lemma 11.4(b)** in the linear group, for words with at least `r²` values. -/
theorem linearCosLE_of_fieldLinear (ha : 2 ≤ a) (hM : InvertibleBlocks M) (linear : IsFieldLinear M) {p : ℝ}
    (two : 2 ≤ r) (hr : r ^ 2 ≤ Fintype.card F) (hp : √(3 * Fintype.card F) + 3 ≤ p * (Fintype.card F - 1))
    (p1 : p ≤ 1) (μ0 : 0 ≤ μ) (hμ : 1 - μ ^ 2 ≤ (1 - p) * (1 - 4 / (r * (r - 1)))) : LinearCosLE M μ := by
  have : Nontrivial (Fin a) := Fin.nontrivial_iff_two_le.2 ha
  obtain ⟨j, blocks⟩ := hM
  -- `u` is column `j` of the inverse matrix and `φ` is row `j` of the matrix, scaled so that `u j = 1` and `φ u = 1`.
  have column (i : Fin a) : M.symm (Pi.single j 1) i ≠ 0 := fun h => one_ne_zero ((blocks i).2.1 (by simp [h]))
  have row (i : Fin a) : M (Pi.single i 1) j ≠ 0 := fun h => one_ne_zero ((blocks i).1.1 (by simp [h]))
  obtain ⟨z, hz⟩ : ∃ z, M.symm (Pi.single j 1) j = z := ⟨_, rfl⟩
  have z0 : z ≠ 0 := hz ▸ column j
  let u : Fin a → F := z⁻¹ • M.symm (Pi.single j 1)
  obtain ⟨φ, hφ⟩ : ∃ φ : (Fin a → F) →ₗ[F] F, ∀ x, φ x = z * M x j :=
    ⟨⟨⟨fun x => z * M x j, by simp [mul_add]⟩, fun c x => by simp [linear c, mul_left_comm]⟩, fun _ => rfl⟩
  have entries (i : Fin a) : φ (Pi.single i 1) ≠ 0 := hφ _ ▸ mul_ne_zero z0 (row i)
  have unit : φ u = 1 := by simp [hφ, u, linear _, z0]
  have entry : u j = 1 := by simp [u, hz, z0]
  let R : Roots (Fin a) F := .of j u φ entry (fun i => mul_ne_zero (inv_ne_zero z0) (column i)) entries
  -- `k c` scales word `j` after the matrix.
  let k : Fˣ →* Perm (Fin a → F) :=
    (MulAut.conj (M.toEquiv : Perm (Fin a → F))⁻¹).toMonoidHom.comp ((onPart j).comp scale)
  have inside : k.range ≤ after (M.toEquiv : Perm (Fin a → F)) (wordwise (Fin a) F) := by
    rintro _ ⟨c, rfl⟩
    have conj (g h : Perm (Fin a → F)) (mem : h ∈ wordwise (Fin a) F) :
        g⁻¹ * h * g⁻¹⁻¹ ∈ after g (wordwise (Fin a) F) := by
      simpa [mem_after, mul_assoc]
    exact conj _ _ (onPart_mem_each (U := linearGroup F) (g := scale c) (mul_add (c : F)) j)
  have tori := R.cos_two_tori (k := k) (entries j) (by simp [R, Roots.of, unit, entry]) (fun c x => by
    have value : k c x = x + ((c - 1) * φ x) • u := M.symm_apply_eq.2 <| funext fun i => by
      show onPart j (scale c) (M x) i = _
      by_cases h : i = j <;> simp [onPart_apply, u, linear _, hφ, h]
      field_simp
      ring
    simpa [R, Roots.of] using value) hp
  have p0 : 0 ≤ p := le_of_mul_le_mul_right (a := (Fintype.card F - 1 : ℝ))
    (by linarith [Real.sqrt_nonneg (3 * Fintype.card F)]) (by nlinarith)
  refine .of_far μ0 hμ inside fun ρ f hf h0 => ?_
  have moved := tori.sq_norm_avg_le ρ (f := f) (by
    rintro _ ⟨c, rfl⟩
    exact hf _ (onPart_mem_each (U := linearGroup F) (g := scale c) (mul_add (c : F)) j))
  have far := R.far_from_roots two hr ρ hf h0
  rw [Real.sq_sqrt p0] at moved
  rw [(ρ.isProjection _).sq_norm_sub] at far ⊢
  linarith [mul_le_mul_of_nonneg_left far (sub_nonneg.2 p1),
    mul_le_mul_of_nonneg_left (ρ.sq_norm_avg_anti (X := R.plus ⊔ R.minus) (Y := R.group) le_sup_left f)
      (sub_nonneg.2 p1)]

end AESIndependence.AnySBox
