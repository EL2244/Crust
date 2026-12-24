import PlantedClique.Protocol.Edge
import PlantedClique.Parameters.Overwhelming
import PlantedClique.Signs

/-!
# The lemmas on random signs, at the parameters of the protocol

Noise almost never exceeds ℓ, and sums of `K` signs pass for Gaussians up to an error m⁻⁷⁰.
-/

noncomputable section

namespace PlantedClique.Params

open CliqueToHypergraph Finset Matrix

variable (L : Params) {I J J' : Type} [Fintype I] [Fintype J] [Fintype J'] {μ : Law (I → ℝ)} {v : ℝ} {t : ℕ}

/-! ## Tails -/

/-- If noise has a width of at most 2 σ, then its entries almost never exceed ℓ σ. -/
theorem pr_large_entry_le (h : Around μ 0 v) {σ : ℝ} (hσ : 0 < σ) (variance : v ≤ (2 * σ) ^ 2) :
    (μ.pr fun x => ¬∀ i, |x i| ≤ L.ℓ * σ) ≤ Fintype.card I * L.tiny := by
  classical
  simp only [not_forall, not_le]
  refine μ.pr_exists_le_card_mul_const fun i => ?_
  have hoeffding := h.tail (Pi.single i 1) (σ := 2 * σ) (t := L.ℓ / 2) (by positivity) (by simpa) (by positivity)
  simp only [single_dotProduct, one_mul, Pi.zero_apply, sub_zero] at hoeffding
  rw [show (L.ℓ : ℝ) / 2 * (2 * σ) = L.ℓ * σ by ring] at hoeffding
  exact hoeffding.trans (L.two_mul_exp_le_tiny (by linarith [sq_nonneg (L.ℓ : ℝ)]))

/-- No entry of the vector exceeds ℓ. -/
abbrev Modest (x : I → ℝ) : Prop := ∀ i, |x i| ≤ L.ℓ

theorem pr_not_modest_le (h : Around μ 0 v) (hv : v ≤ 4) : μ.pr (¬L.Modest ·) ≤ Fintype.card I * L.tiny := by
  simpa only [mul_one, Modest] using L.pr_large_entry_le h one_pos (by linarith)

/-! ## A secret and its noisy copy -/

theorem fresh_map_fst (t : ℕ) : (L.fresh t).map Prod.fst = unif _ := by
  simp only [fresh, Law.bind_map, Law.map_map, Law.map_const, Law.bind_pure]

/-- A secret vector is almost always modest. -/
theorem pr_secret_not_modest (ht : t ≤ L.R + 1) :
    ((unif (L.Secret t)).pr fun x => ¬L.Modest (rowSum x)) ≤ 1 / (L.K' : ℝ) ^ 4 :=
  (L.pr_not_modest_le (around_noise (K := L.K) (I := L.Dim t)) (by norm_num)).trans (by crude)

/-- The same holds for a secret that is part of a larger experiment. -/
theorem modest_of_uniform {Ω : Type} {μ : Law Ω} {x : Ω → L.Secret t} (ht : t ≤ L.R + 1) (uniform : μ.map x = unif _) :
    L.Overwhelming 1 μ fun ω => L.Modest (rowSum (x ω)) :=
  (Overwhelming.of_pr_le (L.pr_secret_not_modest ht)).of_map uniform

/-- The noisy copy of a secret has the variance 2, so it is almost always modest too. -/
theorem pr_copy_not_modest (ht : t ≤ L.R + 1) :
    ((L.fresh t).pr fun new => ¬L.Modest new.2) ≤ 1 / (L.K' : ℝ) ^ 4 := by
  have copy : Around ((noise L.K (L.Dim t)).bind (noisyCopy L.K')) 0 (1 + 1) :=
    around_noise.bind fun _ mem => around_noisyCopy fun _ => by crude [abs_le_of_mem_noise mem]
  exact (L.pr_not_modest_le copy (by norm_num)).trans (by crude)

/-- So two experiments that start with a fresh secret need only be compared when its copy is modest. -/
theorem below_of_modest_copy {Ω : Type} {f g : L.Secret t × (L.Dim t → ℝ) → Law Ω} {c δ δ' : ℝ} (ht : t ≤ L.R + 1)
    (hc : 0 ≤ c) (hδ : 0 ≤ δ) (room : δ + 1 / (L.K' : ℝ) ^ 4 ≤ δ')
    (h : ∀ new, L.Modest new.2 → Below c δ (f new) (g new)) : Below c δ' ((L.fresh t).bind f) ((L.fresh t).bind g) :=
  (Below.bind_of_good _ (L.Modest ·.2) hc hδ fun new _ => h new).mono le_rfl
    ((add_le_add le_rfl (L.pr_copy_not_modest ht)).trans room)

/-! ## Two moments -/

/-- Lemma 13.2, for two linear maps with the same covariance. Seen through a further noisy copy, `P` times a noisy copy
of `u` looks like P u plus `P'` times noise. -/
theorem close_of_same_covariance {P : Matrix I J ℝ} {P' : Matrix I J' ℝ} (same : P * Pᵀ = P' * P'ᵀ) (hP : P.opNorm ≤ 2)
    (few : (Fintype.card I + Fintype.card J + Fintype.card J' : ℝ) ≤ (L.m : ℝ) ^ 5) {u : J → ℝ} (hu : ∀ j, |u j| ≤ 1) :
    Close (1 / (L.m : ℝ) ^ 70) ((noisyCopy L.K u).bind fun x => spread L.K' (P *ᵥ x))
      ((noise L.K J').bind fun g => spread L.K' (P *ᵥ u + P' *ᵥ g)) := by
  have : NeZero L.K := ⟨L.K_pos.ne'⟩
  have few : Fintype.card I + Fintype.card J + Fintype.card J' ≤ L.m ^ 5 := by exact_mod_cast few
  have long : 64 * L.m ^ 5 * Fintype.card (Fin L.K) ≤ L.K' := by
    rw [Fintype.card_fin]
    exact_mod_cast (by crude : 64 * (L.m : ℝ) ^ 5 * L.K ≤ L.K')
  have close := (SpreadsOut.evenly L.K_pos hu).close_image same hP (B := L.m ^ 5) (Nat.pow_pos L.m_pos) (by omega)
    (by omega) (by omega) long
  rw [Fintype.card_fin, Nat.cast_pow] at close
  exact close.mono (by crude)

end PlantedClique.Params
