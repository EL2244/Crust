import PermutedCodes.FunctionField.Degree

/-!
# Riemann's inequality

The *defect* `deg G - dim L(G)` can only grow with `G`, and is the same for divisors that differ by a principal one. So
a bound on it for a sequence of divisors of growing degree is a bound for all divisors. This is how we bound the genus
of a field, and it gives Riemann's theorem that the genus is finite (Stichtenoth, Theorem 1.4.17). We never need the
Riemann–Roch theorem.
-/

noncomputable section

namespace PermutedCodes

open Module

/-- Riemann's inequality holds with the constant `g`. The genus is the least such constant. -/
def GenusAtMost (K F : Type) [Field K] [Field F] [Algebra K F] (g : ℤ) : Prop :=
  ∀ G : Divisor K F, deg G + 1 - g ≤ finrank K (riemannRoch G)

variable {K F : Type} [Field K] [Field F] [Algebra K F]
  [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F] [FunctionField K F] {G H : Divisor K F}

/-- By how much the dimension of `L(G)` falls short of the degree of `G`. -/
def defect (G : Divisor K F) : ℤ := deg G - finrank K (riemannRoch G)

theorem defect_mono (le : H ≤ G) : defect H ≤ defect G := by
  have := finrank_le_inf_riemannRoch (riemannRoch G) le_rfl le
  rw [inf_of_le_right (riemannRoch_mono le)] at this
  unfold defect
  omega

/-- The defect of `H` is at most that of any divisor with a large enough Riemann–Roch space. -/
theorem exists_defect_le (H : Divisor K F) :
    ∃ d : ℤ, ∀ G : Divisor K F, d ≤ finrank K (riemannRoch G) → defect H ≤ defect G := by
  obtain ⟨E, effective, le⟩ := exists_ge_ge 0 H
  refine ⟨deg E + 1, fun G large => ?_⟩
  -- Some nonzero `f` lies in `L(G - E)`, and then `H ≤ G + (f)`.
  obtain ⟨f, hf, f0⟩ := (riemannRoch (G - E)).ne_bot_iff.1 fun bot => by
    have := defect_mono (H := G - E) (G := G) (sub_le_self G effective)
    rw [defect, defect, Submodule.finrank_eq_zero.2 bot, map_sub] at this
    omega
  refine (defect_mono (G := G + principal K f) fun P => ?_).trans ?_
  · have : -(G P - E P) ≤ P.ord f := Place.le_ord (mem_riemannRoch.1 hf P) f0
    exact (le P).trans (show E P ≤ G P + P.ord f by omega)
  have onto : riemannRoch G ≤ (riemannRoch (G + principal K f)).map (LinearMap.mulLeft K f) := fun g hg =>
    ⟨g * f⁻¹, mul_mem_riemannRoch hg (mem_riemannRoch.2 fun P => P.mem_of_le_ord (by simp)),
      show f * (g * f⁻¹) = g by field_simp⟩
  have := (Submodule.finrank_mono onto).trans (Submodule.finrank_map_le _ _)
  rw [defect, defect, map_add, deg_principal]
  omega

/-- It is enough to know Riemann's inequality for divisors of arbitrarily large degree. -/
private theorem genusAtMost_of_progression {g : ℤ} (B C : Divisor K F) (hB : 0 < deg B)
    (h : ∀ n : ℕ, defect ((n : ℤ) • B + C) < g) : GenusAtMost K F g := fun G => by
  obtain ⟨d, hd⟩ := exists_defect_le G
  obtain ⟨n, hn⟩ : ∃ n : ℕ, d + g - deg C ≤ n * deg B :=
    ⟨_, (Int.self_le_toNat _).trans (le_mul_of_one_le_right (by omega) hB)⟩
  have le := hd ((n : ℤ) • B + C)
  have lt := h n
  simp only [defect, map_add, map_zsmul, smul_eq_mul] at le lt
  omega

/-- It is enough to know Riemann's inequality for the multiples of one divisor of positive degree. -/
theorem genusAtMost_of_multiples {g : ℤ} (B : Divisor K F) (hB : 0 < deg B)
    (h : ∀ n : ℕ, n * deg B + 1 - g ≤ finrank K (riemannRoch ((n : ℤ) • B))) : GenusAtMost K F g :=
  genusAtMost_of_progression B 0 hB fun n => by
    have := h n
    rw [add_zero, defect, map_zsmul, smul_eq_mul]
    omega

variable (K F) in
/-- **Riemann's theorem.** The genus is finite. -/
theorem exists_genusAtMost : ∃ g, GenusAtMost K F g := by
  have hx := transcendental_X K F
  generalize algebraMap (RatFunc K) F .X = x at hx
  have := FunctionField.finiteDimensional_of_adjoin_transcendental hx
  obtain ⟨C, -, lower⟩ := exists_mul_le_finrank hx
  refine ⟨deg C + 1, genusAtMost_of_progression (poles K x) C (deg_poles_eq_finrank hx ▸ mod_cast finrank_pos) fun n => ?_⟩
  have := lower n
  rw [defect, map_add, map_zsmul, smul_eq_mul, deg_poles_eq_finrank hx, ← Nat.cast_mul]
  omega

variable (K F) in
/-- Once the degree of `G` is large, allowing one more pole at `P` gives a function that has it. -/
theorem exists_one_more_pole : ∃ d : ℤ, ∀ G : Divisor K F, d ≤ deg G →
    ∀ P : Place K F, ∃ f ∈ riemannRoch (G + Finsupp.single P 1), f ∉ P.atLeast (-G P) := by
  obtain ⟨g, genus⟩ := exists_genusAtMost K F
  obtain ⟨H, -, greatest⟩ :=
    (InvImage.wf (fun H : Divisor K F => (g - defect H).toNat) wellFounded_lt).has_min Set.univ ⟨0, trivial⟩
  obtain ⟨d, hd⟩ := exists_defect_le H
  refine ⟨d + g, fun G large P => ?_⟩
  by_contra! none
  -- Otherwise the defect of `G + P` would exceed that of `G`, which is already the greatest.
  have same := Submodule.finrank_mono (s := riemannRoch (G + Finsupp.single P 1)) (t := riemannRoch G) fun f hf =>
    mem_riemannRoch.2 fun Q => by
      obtain rfl | ne := eq_or_ne P Q
      exacts [none f hf, by simpa [ne] using mem_riemannRoch.1 hf Q]
  have le := hd G (by have := genus G; omega)
  have ge := greatest (G + Finsupp.single P 1) trivial
  have bound := genus H
  have pos := P.degree_pos
  simp only [InvImage, defect, map_add, deg_single] at le ge
  omega

/-! ## Spaces of functions with one rational pole -/

variable {P : Place K F}

theorem riemannRoch_single_neg (rational : P.degree = 1) : riemannRoch (Finsupp.single P (-1)) = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun _ hf => eq_zero_of_deg_neg hf (by simp [rational])

/-- Each order of the pole adds at most one dimension. -/
theorem finrank_riemannRoch_single_le (rational : P.degree = 1) {m n : ℤ} (h : m ≤ n) :
    (finrank K (riemannRoch (Finsupp.single P n)) : ℤ) ≤ finrank K (riemannRoch (Finsupp.single P m)) + (n - m) := by
  have := defect_mono (Finsupp.single_mono (i := P) h)
  simp only [defect, deg_single, rational] at this
  omega

end PermutedCodes
