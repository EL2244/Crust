import TestableCodes.Robust.DoubleCosets
import TestableCodes.Robust.LowDegree

/-!
# Agreement testability on the double cosets (Lemma A.1)

If a word of `𝒜ₐ'` and a word of `𝒜_b` rarely differ on a double coset, then Steps 1 and 2 give a nearby word of the
tensor product code on the square that covers it. That word is unique, so it is a function on the double coset. We
treat all the double cosets at once.
-/

namespace TestableCodes.Robust

variable {F : Type} [Field F] [Fintype F] [Alphabet F] {r ν : ℕ} {δ ρ : ℝ} {Λ : LocalCodes F r δ} {a b : ZMod 3}
  {f f₁ f₂ : G F ν → F}

/-- The triangle inequality for the relative Hamming distance. -/
theorem pr_ne_le_add {Ω A : Type} (μ : Law Ω) (c c₁ c₂ : Ω → A) :
    (μ.pr fun ω => c₁ ω ≠ c₂ ω) ≤ (μ.pr fun ω => c ω ≠ c₁ ω) + μ.pr fun ω => c ω ≠ c₂ ω :=
  μ.pr_le_add fun ω => by grind

theorem relDist_le_add (f f₁ f₂ : G F ν → F) : relDist f₁ f₂ ≤ relDist f f₁ + relDist f f₂ := pr_ne_le_add _ f f₁ f₂

/-- **Step 3 of Lemma A.1.** Only one array with its rows in `Λ_b` agrees with `f` on three quarters of the columns. So
its value at an element of the double coset does not depend on the point from which the square is laid out. -/
theorem nearby_array_unique {g : G F ν} {x y : Fin 3 → F} {R R' : (Fin 3 → F) → (Fin 3 → F) → F}
    (hR : R x ∈ Λ.code b) (hR' : R' 0 ∈ Λ.code b) (near : columnDist (array a b f g) R ≤ 1 / 4)
    (near' : columnDist (array a b f ((doubleCosets a b).point g (x, y))) R' ≤ 1 / 4) : R' 0 0 = R x y := by
  -- Compare both arrays with f along the row of this element.
  have first : ((unif _).pr fun z => array a b f g x (heisMul y z) ≠ R x (heisMul y z)) ≤ 1 / 4 := by
    rw [pr_unif_comp (law_bijective (heisMul_bijective y)) fun z => array a b f g x z ≠ R x z]
    exact (pr_ne_le_columnDist _ R x).trans near
  have second : ((unif _).pr fun z => array a b f g x (heisMul y z) ≠ R' 0 z) ≤ 1 / 4 := by
    simpa only [array_point, heisMul_zero] using (pr_ne_le_columnDist _ R' 0).trans near'
  -- So they agree on half of the row, which is too much for distinct words of the local code.
  have half : ((unif _).pr fun z => R' 0 z ≠ R x (heisMul y z)) ≤ 1 / 4 + 1 / 4 :=
    (pr_ne_le_add ..).trans (add_le_add second first)
  by_contra ne
  have rarely : ((unif _).pr fun z => R' 0 z = R x (heisMul y z)) ≤ δ := by
    simpa [sub_eq_zero] using Λ.few_zeros (sub_mem hR' (comp_heisMul_mem hR y)) (x₀ := 0)
      (by simpa [heisMul_zero, sub_eq_zero] using ne)
  rw [Law.pr_not] at half
  linarith [Λ.δ_le]

/-- **Lemma A.1.** Let `f₁ ∈ 𝒜ₐ'` and `f₂ ∈ 𝒜_b`. There is `f₀` in both codes with the following property on every
double coset. The fraction of the columns on which `f₀ ≠ f₁` and the fraction of the rows on which `f₀ ≠ f₂` add up to
at most `256` times the fraction of the elements at which `f₁ ≠ f₂`. -/
theorem agreement (h₁ : f₁ ∈ Λ.right ν a) (h₂ : f₂ ∈ Λ.left ν b) : ∃ f₀ ∈ Λ.right ν a ⊓ Λ.left ν b, ∀ g,
    columnDist (array a b f₁ g) (array a b f₀ g) + rowDist (array a b f₂ g) (array a b f₀ g) ≤
      256 * entryDist (array a b f₁ g) (array a b f₂ g) := by
  classical
  -- Where the two functions are close, Step 2 gives a nearby word R of the tensor product code.
  let close : Set (G F ν) := {g | entryDist (array a b f₁ g) (array a b f₂ g) ≤ 1 / 128}
  have union : (doubleCosets a b).IsUnion close := fun g p => by simp [close, entryDist_array]
  choose! R codeword near₁ near₂ using fun g (hg : g ∈ close) =>
    exists_nearby_codeword (isLowDegree_code Λ a) (isLowDegree_code Λ b) (array_column_mem h₁ g) (array_row_mem h₂ g) hg
  have quarter (g) (hg : g ∈ close) : columnDist (array a b f₁ g) (R g) ≤ 1 / 4 := by linarith [near₁ g hg, hg.out]
  -- By Step 3, these arrays are the pullbacks of one function. Let it be zero on the other double cosets.
  let f₀ (g : G F ν) : F := if g ∈ close then R g 0 0 else 0
  have inside (g) (hg : g ∈ close) : array a b f₀ g = R g := by
    ext x y
    have hg' := (union g (x, y)).2 hg
    rw [← nearby_array_unique ((codeword g hg).row x) ((codeword _ hg').row 0) (quarter g hg) (quarter _ hg')]
    exact ite_eq_left hg'
  have outside (g) (hg : g ∉ close) : array a b f₀ g = 0 := by
    ext x y
    exact ite_eq_right (mt (union g (x, y)).1 hg)
  refine ⟨f₀, mem_inf_iff.2 fun g => ?_, fun g => ?_⟩ <;> by_cases hg : g ∈ close
  · exact inside g hg ▸ codeword g hg
  · exact outside g hg ▸ .zero
  · rw [inside g hg]
    linarith [near₁ g hg, near₂ g hg, entryDist_nonneg (array a b f₁ g) (array a b f₂ g)]
  · have far : 1 / 128 < entryDist (array a b f₁ g) (array a b f₂ g) := not_le.1 hg
    linarith [columnDist_le_one (array a b f₁ g) (array a b f₀ g), rowDist_le_one (array a b f₂ g) (array a b f₀ g)]

/-- So a function that is `ρ`-close to `𝒜ₐ'` and to `𝒜_b` is `513 ρ`-close to their intersection. -/
theorem isClose_inf (right : IsClose ρ f (Λ.right ν a)) (left : IsClose ρ f (Λ.left ν b)) :
    IsClose (513 * ρ) f (Λ.right ν a ⊓ Λ.left ν b) := by
  obtain ⟨f₁, h₁, near₁⟩ := right
  obtain ⟨f₂, h₂, near₂⟩ := left
  obtain ⟨f₀, h₀, agrees⟩ := agreement h₁ h₂
  -- Average Lemma A.1 over the double cosets.
  have total : density ((columns a).support (f₁ - f₀)) + density ((rows b).support (f₂ - f₀)) ≤
      256 * density {g | f₁ g ≠ f₂ g} := by
    simpa only [columnDist_array, rowDist_array, entryDist_array, Law.ex_add, Law.ex_const_mul, Cosets.ex_densityAt]
      using (unif _).ex_mono agrees
  have apart : density {g | f₁ g ≠ f₂ g} ≤ relDist f f₁ + relDist f f₂ := relDist_le_add f f₁ f₂
  have unchanged (g) (hg : g ∉ (columns a).support (f₁ - f₀)) : f₁ g = f₀ g :=
    eq_of_sub_eq_zero ((columns a).eq_zero_of_notMem_support (f := f₁ - f₀) hg)
  refine ⟨f₀, h₀, ?_⟩
  calc relDist f f₀ ≤ relDist f f₁ + density ((columns a).support (f₁ - f₀)) := Law.pr_le_add _ fun g => by grind
    _ ≤ 513 * ρ := by linarith [density_nonneg ((rows b).support (f₂ - f₀))]

end TestableCodes.Robust
