import PlantedClique.Contiguity.Sampling

/-!
# Contiguous and faint laws

A planted distribution need not look like noise. What the hardness of *finding* the planted object gives is less: an
efficient test that almost never accepts noise seldom accepts a planted instance. This file has that notion, and a
sharper one that holds once the planted signal has been weakened a little. The paper has no name for the sharper
notion, but it is the form of Lemma 11.6(b).
-/

noncomputable section

namespace PlantedClique

open CliqueToHypergraph Complexity

variable {I J Ω : Type} [Fintype I] [Fintype J]

/-- **Definition 10.5,** for one law at one size. A nonnegative test of size `Z` that has the mean `x₀` on uniform signs
has a mean of at most `c √x₀ + 1 / Z` on `P`. -/
def Contiguous (c : ℝ) (Z : ℕ) (P : Law (I → Bool)) : Prop :=
  ∀ f : (I → Bool) → ℝ, Tossable Z f → (∀ y, 0 ≤ f y) → P.ex f ≤ c * √((unif _).ex f) + 1 / Z

/-- On average under `P`, no test of size `Z` is much larger than its root mean square on uniform signs. So, as far as
these tests can tell, the likelihood ratio of `P` has a bounded second moment. -/
def Faint (Z : ℕ) (P : Law (I → Bool)) : Prop :=
  ∀ f : (I → Bool) → ℝ, Tossable Z f → (P.ex fun y => |f y|) ≤ 3 * √(normSq f) + 1 / Z

/-- Draw signs from `P`, keep each with probability `θ`, and replace the others by uniform ones. -/
def weaken (θ : ℝ) (P : Law (I → Bool)) : Law (I → Bool) := P.bind fun y => signs fun i => θ * sgn (y i)

variable {c c' θ : ℝ} {Z Z' : ℕ} {P : Law (I → Bool)} {μ : I → ℝ}

/-! ## Weakening -/

/-- Weakening independent signs multiplies their means by `θ`. -/
theorem weaken_signs (hθ : |θ| ≤ 1) (hμ : ∀ i, |μ i| ≤ 1) : weaken θ (signs μ) = signs fun i => θ * μ i :=
  signs_bind_signs (fun _ => hθ) hμ

/-- The same holds when the means are random. -/
theorem weaken_bind_signs (hθ : |θ| ≤ 1) {M : Law Ω} {μ : Ω → I → ℝ} (hμ : ∀ ω ∈ M.support, ∀ i, |μ ω i| ≤ 1) :
    weaken θ (M.bind fun ω => signs (μ ω)) = M.bind fun ω => signs fun i => θ * μ ω i :=
  M.bind_congr_support fun ω mem => weaken_signs hθ (hμ ω mem)

/-! ## Simple reductions -/

theorem Contiguous.mono (h : Contiguous c Z P) (cost : c ≤ c') (pos : 0 < Z') (size : Z' ≤ Z) : Contiguous c' Z' P :=
  fun f test nonneg => (h f (test.mono size) nonneg).trans (by gcongr)

theorem Faint.mono (h : Faint Z P) (pos : 0 < Z') (size : Z' ≤ Z) : Faint Z' P :=
  fun f test => (h f (test.mono size)).trans (by gcongr)

/-- Some of the signs of a faint law, in any order, are faint. -/
theorem Faint.reindex (h : Faint Z P) {e : J → I} (injective : Function.Injective e) :
    Faint Z (P.map fun y j => y (e j)) := fun f test => by
  have same : normSq (fun y : I → Bool => f fun j => y (e j)) = normSq f := by
    simp only [normSq, ← signs_zero]
    exact congrArg (Law.ex · fun y => f y ^ 2) (signs_map_comp (fun _ => 0) injective)
  exact same ▸ h (fun y => f fun j => y (e j)) (test.rewire (by fun_prop))

/-- A small circuit that keeps uniform signs uniform keeps a faint law faint. -/
theorem Faint.map {t : ℕ} (h : Faint ((2 * Z + 1) * (t + 1)) P) (pos : 0 < Z) {g : (I → Bool) → J → Bool}
    (small : LocalCirc g t) (uniform : law g = unif _) : Faint Z (P.map g) := fun f test =>
  (h _ (test.call small)).trans <| by
    rw [normSq, ex_unif_comp uniform fun y => f y ^ 2, normSq]
    gcongr
    exact Nat.le_trans (by omega) (Nat.le_mul_of_pos_right _ t.succ_pos)

/-- Negating some of the signs keeps a law faint. -/
theorem Faint.flip (h : Faint (4 * Z + 2) P) (pos : 0 < Z) (b : I → Bool) : Faint Z (P.map fun y i => y i == b i) :=
  have uniform : law (fun (y : I → Bool) i => y i == b i) = unif _ := by
    simpa only [zero_mul, signs_zero, unif_map] using (signs_mul_sgn (fun _ => 0) b).symm
  Faint.map (t := 1) (h.mono (by omega) (by omega)) pos (localCirc_mul_signs b id) uniform

end PlantedClique
