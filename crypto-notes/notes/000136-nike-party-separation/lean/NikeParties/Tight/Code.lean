import Shared.Probability.Basic

/-!
# A maximum distance separable code

The code is given by `r` checks `∑ j, w j * α j ^ c = 0`, for `c < r`. With distinct points `α j` it is a generalized
Reed–Solomon code. With `r = 1` it is the parity-check code and with `r = 0` the whole space, whatever the points are.
-/

noncomputable section

namespace NikeParties.Tight

open Function Finset

variable {F : Type} [Field F] {k d r m : ℕ}

/-- The values of the `r` checks. -/
def syndrome (α : Fin m → F) (r : ℕ) (w : Fin m → F) : Fin r → F := fun c => ∑ j, w j * α j ^ c.val

theorem syndrome_add (α w w' : Fin m → F) : syndrome α r (w + w') = syndrome α r w + syndrome α r w' :=
  funext fun c => by simp [syndrome, add_mul, sum_add_distrib]

variable {α : Fin (k + d) → F} {known : Fin k → Fin (k + d)}

/-- Any syndrome can be reached without touching `k` given coordinates, since a Vandermonde matrix is invertible. -/
theorem exists_syndrome_eq (hr : r ≤ d) (hα : r ≤ 1 ∨ Injective α) (hknown : Injective known) (y : Fin r → F) :
    ∃ w : Fin (k + d) → F, (∀ t, w (known t) = 0) ∧ syndrome α r w = y := by
  obtain ⟨free⟩ : Nonempty (Fin r ↪ ((univ.image known)ᶜ : Finset _)) := Embedding.nonempty_of_card_le <| by
    rw [Fintype.card_coe, card_compl, card_image_of_injective _ hknown]
    simpa using hr
  have distinct : Injective fun i => α (free i) := hα.elim (fun le i j _ => Fin.ext (by omega))
    fun h => h.comp (Subtype.val_injective.comp free.injective)
  obtain ⟨x, rfl⟩ := Matrix.vecMul_surjective_iff_isUnit.2
    ((Matrix.isUnit_iff_isUnit_det _).2 (Matrix.det_vandermonde_ne_zero_iff.2 distinct).isUnit) y
  refine ⟨fun j => ∑ i, if (free i).val = j then x i else 0, fun t => sum_eq_zero fun i _ => ite_eq_right fun h => ?_, ?_⟩
  · exact mem_compl.1 (free i).2 (h ▸ mem_image_of_mem _ (mem_univ t))
  · funext c
    simp only [syndrome, sum_mul]
    rw [sum_comm]
    simp [Matrix.vecMul, dotProduct, Matrix.vandermonde_apply]

variable [Fintype F]

/-- In a uniform word, any `k` coordinates and the syndrome are uniform and independent. -/
theorem law_known_syndrome (hr : r ≤ d) (hα : r ≤ 1 ∨ Injective α) (hknown : Injective known) :
    (law fun w : Fin (k + d) → F => (w ∘ known, syndrome α r w)) = unif _ := by
  refine law_of_surjective (.mk' (fun w => (w ∘ known, syndrome α r w)) fun _ _ => Prod.ext rfl (syndrome_add ..)) ?_
  rintro ⟨v, y⟩
  obtain ⟨w, zero, eq⟩ := exists_syndrome_eq hr hα hknown (y - syndrome α r (extend known v 0))
  refine ⟨extend known v 0 + w, Prod.ext (funext fun t => ?_) ?_⟩
  · simp [zero, hknown.extend_apply]
  · simp [syndrome_add, eq]

/-- A uniform word is a codeword with probability `q ^ (-r)`. -/
theorem pr_codeword (hr : r ≤ d) (hα : r ≤ 1 ∨ Injective α) :
    (unif (Fin (k + d) → F)).pr (syndrome α r · = 0) = 1 / (Fintype.card F : ℝ) ^ r := by
  have uniform := law_known_syndrome hr hα (Fin.castAdd_injective k d)
  rw [pr_unif_comp uniform (·.2 = 0), pr_unif_snd (· = (0 : Fin r → F)), pr_unif_eq]
  simp

open Classical in
/-- The codewords that have the values `v` at the coordinates `known`. -/
def completions (α : Fin m → F) (r : ℕ) (known : Fin k → Fin m) (v : Fin k → F) : Finset (Fin m → F) :=
  univ.filter fun w => (∀ t, w (known t) = v t) ∧ ∀ c, syndrome α r w c = 0

theorem mem_completions {v : Fin k → F} {w : Fin (k + d) → F} :
    w ∈ completions α r known v ↔ w ∘ known = v ∧ syndrome α r w = 0 := by
  simp [completions, funext_iff]

/-- Any values at `k` coordinates have exactly `q ^ (d - r)` completions. -/
theorem card_completions (hr : r ≤ d) (hα : r ≤ 1 ∨ Injective α) (hknown : Injective known) (v : Fin k → F) :
    (completions α r known v).card = Fintype.card F ^ (d - r) := by
  have fraction := pr_eq_of_unif (law_known_syndrome hr hα hknown) (v, 0)
  simp only [Prod.mk.injEq, ← mem_completions] at fraction
  have q0 : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [pr_unif_mem, div_eq_iff (Nat.cast_ne_zero.2 Fintype.card_ne_zero)] at fraction
  rw [← Nat.cast_inj (R := ℝ), fraction]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow]
  rw [pow_sub₀ _ q0 hr, pow_add]
  field_simp

end NikeParties.Tight
