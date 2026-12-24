import TestableCodes.Construction.Windows

/-!
# Labels imitate polynomials (Lemma 5.3)

This is the first demand on the label code in Section 2.2. Take a sum of products in which all terms have the same
shape: the `p`th factor reads the place `x p` of a window, and is raised to the power `2 ^ s p`. Only the words that
they read change from term to term. As the window slides, such a sum vanishes everywhere or almost nowhere.

The paper states the lemma for tensors, and the first step of its proof turns a tensor into these sums.
-/

namespace TestableCodes.LocalCodes

variable {F M ι : Type} [Field F] [Fintype F] [Alphabet F] [Fintype M] [Fintype ι] {r ν : ℕ} [NeZero ν] {δ : ℝ}
  (Λ : LocalCodes F r δ) (few : Fintype.card ι ≤ r) (c : M → F) (s : ι → ℕ) {f : M → ι → G F ν → F}
include few

/-- Along a line each factor is a power of a local codeword, so Lemma 3.7 applies. If the sum is nonzero at a point,
then it is nonzero on nearly all of the three lines through that point. -/
theorem saturated_sliding (hf : ∀ m p, f m p ∈ Λ.twoSided ν) (a : ι → G F ν) (j : ZMod 3) (b : ι → F) :
    Saturated δ {g | ∑ m, c m * ∏ p, f m p (a p * g * u j (b p)) ^ 2 ^ s p ≠ 0} := by
  intro g nonzero i
  obtain ⟨k, hi, hj⟩ := exists_ne_ne i j
  have line := Λ.few_zeros_of_products few c s
    (fun m p => Λ.line_mem (Λ.mem_twoSided.1 (hf m p) k).1 hi hj (a p * g) (b p)) (x₀ := 0) (by simpa using nonzero)
  rw [← pr_unif_comp (law_apply (K := fun _ : Fin 3 => F) 0)]
  simpa only [Set.mem_ofPred_eq, not_not, mul_assoc] using line

/-- **Lemma 5.3.** If the sum is nonzero in one window, then it vanishes in at most a fraction `4 δ` of the windows of
the same type. -/
theorem few_zeros_sliding (hf : ∀ m p, f m p ∈ Λ.twoSided ν) (t : WindowType) (x : ι → Fin 3 → F) {g₀ : G F ν}
    (nonzero : ∑ m, c m * ∏ p, f m p (t.point g₀ (x p)) ^ 2 ^ s p ≠ 0) :
    ((unif (G F ν)).pr fun g => ∑ m, c m * ∏ p, f m p (t.point g (x p)) ^ 2 ^ s p = 0) ≤ 4 * δ := by
  cases t with
  | square i j =>
    simpa [WindowType.point] using (Λ.saturated_sliding few c s hf (fun p => u i (x p 0)) j (x · 1)).large ⟨g₀, nonzero⟩
  | right k =>
    simpa [WindowType.point] using (Λ.saturated_sliding few c s hf (fun p => (heis k (x p))⁻¹) 0 0).large
      ⟨g₀, by simpa [WindowType.point] using nonzero⟩
  | left k =>
    -- Here we step on the left, which is to say that we use the symmetry `g ↦ g⁻¹`.
    have mirror := Λ.saturated_sliding few c s (fun m p => Λ.inv_mem_twoSided (hf m p)) (fun p => (heis k (x p))⁻¹) 0 0
    rw [← pr_unif_comp law_inv]
    simpa [WindowType.point] using mirror.large ⟨g₀⁻¹, by simpa [WindowType.point] using nonzero⟩

end TestableCodes.LocalCodes
