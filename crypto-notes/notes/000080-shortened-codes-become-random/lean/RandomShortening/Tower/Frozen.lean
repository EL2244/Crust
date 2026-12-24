import RandomShortening.Tower.Definitions
import RandomShortening.Tower.Sizes
import RandomShortening.Tower.TopRow

/-!
# Frozen forms (Lemma 9.3)

A linear form is *frozen* if its composition with a random map is usually one fixed form. Any other form has values that
are hard to predict. If the random map is nearly uniform on a spread set, then the frozen forms span at most a tenth of the
dimension: otherwise the map would too often lie in one of a few cosets, all of which are small.
-/

noncomputable section

namespace RandomShortening

open Finset Module Submodule

variable {F V W T : Type} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W] {p : Params F}

/-- The form `c`, composed with the random map, is one fixed form at least half of the time. -/
def Frozen (μ : Law (V →ₗ[F] W)) (c : Dual F W) : Prop := ∃ x : Dual F V, 1 / 2 ≤ μ.pr (c ∘ₗ · = x)

/-! ## Other forms are hard to predict -/

private theorem one_sub_le_neg_logb {x : ℝ} (pos : 0 < x) (le : x ≤ 1) : 1 - x ≤ -Real.logb 2 x := by
  have := Real.log_le_logb_two (x := x⁻¹) (one_le_inv₀ pos |>.2 le)
  rw [Real.log_inv, Real.logb_inv] at this
  linarith [Real.log_le_sub_one_of_pos pos]

/-- Two independent copies of a form that is not frozen are usually different, and then they differ on many rows. -/
theorem le_entropy_of_not_frozen [Finite F] [Finite V] {ν : Law V} (flat : Flat F p.β ν) {μ : Law (V →ₗ[F] W)}
    {c : Dual F W} (moves : ¬Frozen μ c) : 1 / 5 ≤ ν.ex fun v => (μ.map fun ψ => c (ψ v)).entropy := by
  classical
  have agree (ψ : V →ₗ[F] W) : ν.ex (fun v => μ.pr fun χ => c (χ v) = c (ψ v)) ≤ 4 / 5 :=
    calc _ = μ.ex fun χ => ν.pr fun v => c (χ v) = c (ψ v) := ν.ex_comm μ _
      _ ≤ μ.ex fun χ => if c ∘ₗ χ = c ∘ₗ ψ then 1 else 11 / 20 := μ.ex_mono fun χ => by
          split_ifs with same
          · exact ν.pr_le_one _
          · refine (ν.pr_mono fun v e => ?_).trans (flat.pr_le_of_ne_top (U := LinearMap.ker (c ∘ₗ χ - c ∘ₗ ψ)) ?_)
            · exact sub_eq_zero.2 e
            · rwa [Ne, LinearMap.ker_eq_top, sub_eq_zero]
      _ ≤ _ := by
          rw [Law.ex_ite]
          linarith [not_le.1 (not_exists.1 moves (c ∘ₗ ψ))]
  calc _ ≤ μ.ex fun ψ => ν.ex fun v => 1 - μ.pr fun χ => c (χ v) = c (ψ v) :=
        μ.const_le_ex fun ψ => by rw [Law.ex_sub, Law.ex_const]; linarith [agree ψ]
    _ ≤ _ := by
        rw [Law.ex_comm]
        refine ν.ex_mono fun v => ?_
        rw [Law.entropy_map_eq_ex]
        exact μ.ex_mono_support fun ψ hψ => one_sub_le_neg_logb (Law.pr_fiber_pos (fun χ => c (χ v)) hψ) (μ.pr_le_one _)

/-- If all frozen forms vanish on `G`, then every nonzero quotient that is onto from `G` is hard to predict. -/
theorem le_topEntropy_of_moving [Finite F] [Finite V] {π : Law (V × T)} (flat : Flat F p.β (π.map Prod.fst))
    {μ : Law (V →ₗ[F] W)} {G U : Submodule F W} (moving : ∀ c, Frozen μ c → G ≤ LinearMap.ker c) (onto : U ⊔ G = ⊤)
    (nonzero : 0 < codim U) : 1 / 5 ≤ topEntropy (carry μ π) U.mkQ := by
  obtain ⟨v, outside⟩ := not_forall.1 (mt eq_top_iff'.2 (by rintro rfl; simp [codim] at nonzero : U ≠ ⊤))
  obtain ⟨c, one, kills⟩ := exists_dual_eq_one_of_notMem outside
  have moves : ¬Frozen μ c := fun frozen =>
    one_ne_zero (one.symm.trans ((onto.ge.trans (sup_le (c := LinearMap.ker c) kills (moving c frozen))) mem_top))
  refine ((le_entropy_of_not_frozen flat moves).trans (ex_entropy_le_topEntropy μ π c)).trans
    (topEntropy_mono _ fun x y e => sub_eq_zero.1 ?_)
  rw [← map_sub, kills _ ((Submodule.Quotient.eq _).1 e)]

/-! ## Few forms are frozen -/

/-- The common kernel of `n` linearly independent forms has codimension `n`. -/
private theorem codim_dualCoannihilator [Finite W] {S : Finset (Dual F W)}
    (independent : LinearIndepOn F id (S : Set (Dual F W))) :
    codim (span F (S : Set (Dual F W))).dualCoannihilator = #S := by
  rw [codim, ← Subspace.finrank_add_finrank_dualCoannihilator_eq (span F (S : Set (Dual F W))), Nat.add_sub_cancel,
    finrank_span_finset_eq_card independent]

variable {K ω : ℕ} {h s : ℝ} {Ψ : Finset (Map F K ω)} {μ : Law (Map F K ω)}

theorem mem_agreeing_iff {ψ ψ₀ : Map F K ω} {U : Submodule F (Fin ω → F)} :
    ψ ∈ agreeing Ψ ψ₀ U ↔ ψ ∈ Ψ ∧ ∀ x, ψ x - ψ₀ x ∈ U := by
  classical
  unfold agreeing
  convert mem_filter

/-- A message that confines the map to a `2⁻ᵇ` fraction of `Ψ` leaves `b` bits less than `log |Ψ|` of its entropy. -/
private theorem entropy_le_of_confined {γ : Type} (hμ : μ.support ⊆ Ψ) (Y : Map F K ω → γ) (b : Map F K ω → ℝ)
    (confined : ∀ ψ, ∃ S : Finset (Map F K ω), (∀ χ ∈ Ψ, Y χ = Y ψ → χ ∈ S) ∧ #S * (2 : ℝ) ^ b ψ ≤ #Ψ) :
    μ.entropy ≤ (μ.map Y).entropy + Real.logb 2 #Ψ - μ.ex b := by
  classical
  have rest : μ.condEntropy (fun ψ => ψ) Y ≤ μ.ex fun ψ => Real.logb 2 #Ψ - b ψ := by
    refine (μ.condEntropy_le_ex_logb_card _ Y (fun y => {χ ∈ Ψ | Y χ = y}) fun ψ hψ => mem_filter.2 ⟨hμ hψ, rfl⟩).trans
      (μ.ex_mono_support fun ψ hψ => ?_)
    obtain ⟨S, sub, small⟩ := confined ψ
    have pos : (0 : ℝ) < #{χ ∈ Ψ | Y χ = Y ψ} := Nat.cast_pos.2 (card_pos.2 ⟨ψ, mem_filter.2 ⟨hμ hψ, rfl⟩⟩)
    rw [Real.logb_le_iff_le_rpow one_lt_two pos, Real.rpow_sub two_pos,
      Real.two_rpow_logb (Nat.cast_pos.2 (card_pos.2 ⟨ψ, hμ hψ⟩)), le_div_iff₀ (Real.rpow_pos_of_pos two_pos _)]
    exact le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_le_card fun χ hχ => (mem_filter.1 hχ).elim (sub χ)))
      (Real.rpow_pos_of_pos two_pos _).le) small
  have chain := μ.entropy_sub_entropy_le_condEntropy (fun ψ => ψ) Y
  rw [Law.ex_sub, Law.ex_const] at rest
  rw [Law.map_id] at chain
  linarith

/-- Modulo a small subspace, a random member of a spread set keeps `h` bits per dimension, less what it lacks of being
uniform. -/
theorem Spread.le_entropy_modulo (spread : Spread p h s Ψ) (hμ : μ.support ⊆ Ψ) {Θ : Submodule F (Fin ω → F)}
    (small : finrank F Θ * p.D ^ 4 ≤ ω) : h * K - (Real.logb 2 #Ψ - μ.entropy) ≤ (μ.map fun ψ => Θ.mkQ ∘ₗ ψ).entropy := by
  have := entropy_le_of_confined hμ (Θ.mkQ ∘ₗ ·) (fun _ => h * K) fun ψ => ⟨agreeing Ψ ψ Θ, fun χ hχ e =>
    mem_agreeing_iff.2 ⟨hχ, fun x => (Submodule.Quotient.eq _).1 (LinearMap.congr_fun e x)⟩, spread.modulo_small ψ Θ small⟩
  rw [Law.ex_const] at this
  linarith

/-- **The map moves in nine tenths of the dimensions,** if it is nearly uniform on a spread set. -/
theorem Spread.exists_moving [Finite F] (spread : Spread p h s Ψ) (hμ : μ.support ⊆ Ψ)
    (nearly_uniform : 3 * (Real.logb 2 #Ψ - μ.entropy + ω) < s * K) :
    ∃ G : Submodule F (Fin ω → F), 10 * codim G ≤ ω ∧ ∀ c, Frozen μ c → G ≤ LinearMap.ker c := by
  classical
  -- Take a basis `B` of frozen forms, and let `G` be their common kernel.
  obtain ⟨B, frozen, spans, independent⟩ := exists_linearIndependent F {c | Frozen μ c}
  lift B to Finset (Dual F (Fin ω → F)) using B.toFinite
  have rank {S} (hS : S ⊆ B) := codim_dualCoannihilator (LinearIndepOn.mono independent (coe_subset.2 hS))
  refine ⟨_, ?_, fun c hc x hx => (mem_dualCoannihilator x).1 hx c (spans.ge (subset_span hc))⟩
  have B_le : #B ≤ ω := (rank le_rfl).ge.trans ((Nat.sub_le _ _).trans (by simp))
  rw [rank le_rfl]
  by_contra! many
  choose! usual often using fun c (hc : c ∈ B) => frozen hc
  -- Say which forms of the basis take their usual value. With probability `1/3`, a quarter of them do.
  let hits (ψ : Map F K ω) := {c ∈ B | c ∘ₗ ψ = usual c}
  have cheap : (μ.map hits).entropy ≤ ω := by
    refine (Law.entropy_le_logb_card_of_subset _ (s := B.powerset) fun S hS => ?_).trans
      (logb_le_of_le_two_pow (card_powerset B ▸ Nat.pow_le_pow_right two_pos B_le))
    obtain ⟨ψ, -, rfl⟩ := Law.mem_support_map.1 hS
    exact mem_powerset.2 (filter_subset _ _)
  have likely : 1 / 3 ≤ μ.pr fun ψ => (#B / 4 : ℝ) < #(hits ψ) := by
    have mean : (#B / 2 : ℝ) ≤ μ.ex fun ψ => #(hits ψ) := by
      rw [Law.ex_card_filter]
      exact le_trans (by rw [sum_const, nsmul_eq_mul, mul_one_div]) (sum_le_sum often)
    have markov := μ.ex_sub_le_mul_pr_gt (φ := fun ψ => #(hits ψ)) (fun ψ => Nat.cast_le.2 (card_filter_le B _)) (#B / 4)
    exact le_of_mul_le_mul_left (by linarith) (Nat.cast_pos.2 (by omega) : (0 : ℝ) < #B)
  -- The map then lies in a coset of large codimension.
  have saving := entropy_le_of_confined hμ hits (fun ψ => if (#B / 4 : ℝ) < #(hits ψ) then s * K else 0) fun ψ => by
    split_ifs with quarter
    · have quarter : #B < #(hits ψ) * 4 := by exact_mod_cast (div_lt_iff₀ (by norm_num)).1 quarter
      refine ⟨_, fun χ hχ e => mem_agreeing_iff.2 ⟨hχ, fun x => ?_⟩,
        spread.modulo_large ψ (span F (hits ψ : Set (Dual F (Fin ω → F)))).dualCoannihilator
          (by rw [rank (S := hits ψ) (filter_subset _ _)]; omega)⟩
      refine (coe_dualCoannihilator_span _).ge fun c hc => ?_
      have same := LinearMap.congr_fun ((mem_filter.1 (e.ge hc)).2.trans (mem_filter.1 hc).2.symm) x
      exact (map_sub c _ _).trans (sub_eq_zero.2 same)
    · exact ⟨Ψ, fun χ hχ _ => hχ, by simp⟩
  rw [Law.ex_ite] at saving
  have : 0 ≤ s * K := by linarith [μ.entropy_le_logb_card_of_subset hμ, (ω.cast_nonneg : (0 : ℝ) ≤ ω)]
  linarith [mul_le_mul_of_nonneg_right likely this]

end RandomShortening
