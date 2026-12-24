import ComposedSoundness

/-! For a challenge generator: only the probability of landing in a fixed
F-subspace (tensored with G) of codimension at most s0+1 is used. -/
open Polynomial Module Finset
namespace LigeroProximity
open ComposedSoundness
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {ι R : Type*} [Fintype ι] [Fintype R] [DecidableEq R]
variable {G : Type*} [AddCommGroup G] [Module F G] [Fintype G]

lemma Pr_or {Γ : Type*} [Fintype Γ] (p p' : Γ → Prop) : Pr (fun γ => p γ ∨ p' γ) ≤ Pr p + Pr p' := by
  classical
  unfold Pr
  rw [← add_div]
  gcongr
  norm_cast
  refine le_trans (card_le_card fun γ h => ?_) (card_union_le _ _)
  have := mf h
  simpa using this

lemma Pr_exists {Γ α : Type*} [Fintype Γ] (s : Finset α) (p : α → Γ → Prop) (g : α → ℚ)
    (h : ∀ a ∈ s, Pr (p a) ≤ g a) : Pr (fun γ => ∃ a ∈ s, p a γ) ≤ ∑ a ∈ s, g a := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Pr_false (by simp)]; simp
  | insert a s ha ih =>
    rw [sum_insert ha]
    refine le_trans (Pr_mono fun γ hγ => ?_) ((Pr_or _ _).trans
      (add_le_add (h a (mem_insert_self _ _)) (ih fun b hb => h b (mem_insert_of_mem hb))))
    simpa using hγ

omit [Fintype F] in
/-- k = κ+1, e = e'+1 -/
theorem bad_challenge_gen {Γ : Type*} [Fintype Γ] (x : ι → F) (v : ι → R → F) (κ e' s0 : ℕ)
    (gen : Γ → R → Fin (e'+1) → G) (μ : ℕ → ℚ) (hμ0 : ∀ ρ, 0 ≤ μ ρ)
    (hμ : ∀ (V : Submodule F (R → Fin (e'+1) → F)) (ρ : ℕ), ρ ≤ s0 + 1 →
      finrank F V + ρ ≤ Fintype.card R * (e'+1) →
      Pr (fun γ => ∀ f : G →ₗ[F] F, (fun i t => f (gen γ i t)) ∈ V) ≤ μ ρ) :
    Pr (fun γ => gen γ ∈ Bad G x v (κ+1) (e'+1) s0) ≤
      (Fintype.card ι).choose (κ + (e'+1) + s0 + 1) * μ (s0+1) +
      (μ (min (Fintype.card R * (e'+1)) (s0+1)) +
      ∑ js ∈ (Ico 1 (Fintype.card R) ×ˢ range (s0 + 1)).filter
          (fun js => js.1 * (e'+1) + js.2 ≤ s0),
        (Fintype.card ι).choose (κ + (js.1 + 1) * (min js.2 e' + 1) + js.2) *
          μ (js.1 * (e'+1) + js.2)) := by
  classical
  let ev : Submodule F (R → Fin (e'+1) → F) → ℕ → Γ → Prop := fun V ρ γ =>
    finrank F V + ρ ≤ Fintype.card R * (e'+1) ∧ ∀ f : G →ₗ[F] F, (fun i t => f (gen γ i t)) ∈ V
  have hev : ∀ V ρ, ρ ≤ s0 + 1 → Pr (ev V ρ) ≤ μ ρ := fun V ρ hρ => by
    by_cases h : finrank F V + ρ ≤ Fintype.card R * (e'+1)
    · exact (Pr_mono fun γ hγ => hγ.2).trans (hμ V ρ hρ h)
    · rw [Pr_false fun γ hγ => h hγ.1]; exact hμ0 ρ
  have hS : ∀ (t ρ : ℕ) (V : Finset ι → Submodule F (R → Fin (e'+1) → F)), ρ ≤ s0 + 1 →
      Pr (fun γ => ∃ S ∈ powersetCard t (univ : Finset ι), ev (V S) ρ γ) ≤
        (Fintype.card ι).choose t * μ ρ := fun t ρ V hρ => by
    refine (Pr_exists _ _ (fun _ => μ ρ) fun S _ => hev _ _ hρ).trans ?_
    rw [sum_const, card_powersetCard, card_univ, nsmul_eq_mul]
  refine le_trans (Pr_mono fun γ hγ => ?_) ((Pr_or _ _).trans (add_le_add
    (hS _ _ (fun S => (U (wt κ) x (yv v) S (e'+1)).map (proj (e'+1))) le_rfl)
    ((Pr_or _ _).trans (add_le_add (hev ⊥ _ (min_le_right _ _))
      (Pr_exists _ _ _ fun js hjs => hS _ _ (fun S =>
        (Gen (U (wt κ) x (yv v) S (min js.2 e' + 1)) (e' - min js.2 e')).map (proj (e'+1)))
        (by have := (mem_filter.1 hjs).2; omega))))))
  obtain ⟨z, hz, hno⟩ := mf hγ
  rw [show κ + 1 + (e' + 1) - 1 = κ + (e' + 1) by omega] at hz
  have hm := mem_proj x v κ (e'+1) (gen γ) z
  rcases cases_of_large x v κ (agree x v (gen γ) z) e' s0 hz with
    h | ⟨S, h1, h2, h3⟩ | h | ⟨j, sig, S, h1, h2, h3, h4, h5, h6⟩
  · exact absurd h hno
  · refine Or.inl ⟨S, by simp [h1], ?_, fun f => Submodule.map_mono h2 (hm f)⟩
    have := Submodule.finrank_map_le (proj (e'+1)) (U (wt κ) x (yv v) S (e'+1))
    omega
  · refine Or.inr (Or.inl ⟨by simp, fun f => ?_⟩)
    have := Submodule.map_mono (f := proj (e'+1)) h.le (hm f)
    rwa [Submodule.map_bot] at this
  · refine Or.inr (Or.inr ⟨(j, sig), ?_, S, by simp [h4], ?_,
      fun f => Submodule.map_mono h5.le (hm f)⟩)
    · simp only [mem_filter, mem_product, mem_Ico, mem_range]
      exact ⟨⟨⟨h1, h2⟩, by omega⟩, h3⟩
    · have := Submodule.finrank_map_le (proj (e'+1))
        (U (wt κ) x (yv v) (agree x v (gen γ) z) (e'+1))
      dsimp only
      rw [← h5]; omega

/-- Uniform coefficients meet `hμ` with μ ρ = |G|^-ρ. -/
theorem gen_uniform {e : ℕ} (V : Submodule F (R → Fin e → F)) (ρ : ℕ)
    (h : finrank F V + ρ ≤ Fintype.card R * e) :
    Pr (fun c : R → Fin e → G => ∀ f : G →ₗ[F] F, (fun i t => f (c i t)) ∈ V) ≤
      1 / (Fintype.card G : ℚ) ^ ρ := by
  classical
  have hG : (0 : ℚ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hc : (Fintype.card (R → Fin e → G) : ℚ) = (Fintype.card G : ℚ) ^ (Fintype.card R * e) := by
    simp [← pow_mul, mul_comm]
  unfold Pr
  rw [hc, div_le_iff₀ (by positivity), one_div_mul_eq_div]
  refine le_trans ?_ (card_Ev (G := G) V ρ)
  exact_mod_cast card_le_card fun c hc => by simpa [Ev, h] using mf hc

/-- One seed already lies in a subspace of dimension at most dim G. So `hμ` forces μ ρ ≥ 1/|Γ| when
dim G + ρ ≤ r e. At ρ = s0 + 1, the bound of `bad_challenge_gen` is then at least 1 unless there are more seeds
than sets of κ + e + s0 + 1 positions. -/
theorem gen_floor {Γ : Type*} [Fintype Γ] [Nonempty Γ] {e ρ : ℕ} (gen : Γ → R → Fin e → G) {μ : ℚ}
    (hρ : finrank F G + ρ ≤ Fintype.card R * e)
    (hμ : ∀ V : Submodule F (R → Fin e → F), finrank F V + ρ ≤ Fintype.card R * e →
      Pr (fun γ => ∀ f : G →ₗ[F] F, (fun i t => f (gen γ i t)) ∈ V) ≤ μ) :
    1 / (Fintype.card Γ : ℚ) ≤ μ := by
  classical
  have : Module.Finite F G := Module.Finite.of_finite
  obtain ⟨γ₀⟩ := ‹Nonempty Γ›
  let Φ : (G →ₗ[F] F) →ₗ[F] (R → Fin e → F) :=
    LinearMap.pi fun i => LinearMap.pi fun t => LinearMap.applyₗ (gen γ₀ i t)
  have hd : finrank F (LinearMap.range Φ) ≤ finrank F G :=
    (LinearMap.finrank_range_le Φ).trans_eq Subspace.dual_finrank_eq
  refine le_trans ?_ (hμ (LinearMap.range Φ) (by omega))
  unfold Pr
  gcongr
  refine Nat.one_le_cast.2 (card_pos.2 ⟨γ₀, ?_⟩)
  simp only [mem_filter, mem_univ, true_and]
  exact fun f => LinearMap.mem_range.2 ⟨f, rfl⟩

/-- At the running example (n = 2^24, r = 179, k = 245, e = 93, s = 179, dim G = 2), the first term of the bound is
at least 1 for every generator with at most 2^8487 seeds. -/
theorem gen_floor_running {Γ : Type*} [Fintype Γ] [Nonempty Γ] (hΓ : Fintype.card Γ ≤ 2 ^ 8487)
    (hR : Fintype.card R = 179) (hG : finrank F G = 2) (gen : Γ → R → Fin 93 → G) {μ : ℚ}
    (hμ : ∀ V : Submodule F (R → Fin 93 → F), finrank F V + (179 + 1) ≤ Fintype.card R * 93 →
      Pr (fun γ => ∀ f : G →ₗ[F] F, (fun i t => f (gen γ i t)) ∈ V) ≤ μ) :
    1 ≤ ((2 ^ 24).choose (244 + 93 + 179 + 1) : ℚ) * μ := by
  have c : 2 ^ 8487 ≤ (2 ^ 24).choose (244 + 93 + 179 + 1) := by
    rw [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel
  have h0 : (0 : ℚ) < Fintype.card Γ := by exact_mod_cast Fintype.card_pos
  have h := gen_floor gen (by rw [hG, hR]; norm_num) hμ
  rw [div_le_iff₀ h0, mul_comm] at h
  exact h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hΓ.trans c))
    (nonneg_of_mul_nonneg_right (zero_le_one.trans h) h0))
end LigeroProximity
#print axioms LigeroProximity.bad_challenge_gen
#print axioms LigeroProximity.gen_uniform
#print axioms LigeroProximity.gen_floor
#print axioms LigeroProximity.gen_floor_running
