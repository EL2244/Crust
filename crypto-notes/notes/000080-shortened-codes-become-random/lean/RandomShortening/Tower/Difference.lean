import RandomShortening.Tower.Copies
import RandomShortening.Tower.Probes
import RandomShortening.Tower.Stable

/-!
# The difference of two copies (Sections 2.3 and 2.4, Lemma 9.4)

Sort the values of a crowded random map into buckets, so that `r` of their `B` bits are left inside a bucket. Draw two maps
that use the same buckets and also agree on a tenth of the space. Their difference has values of only about `r` bits
(`Stable.exists_farCopies`). Yet the two maps are far from equal, and this forces the difference to have a large rank
(`Stable.rank_of_difference`).
-/

noncomputable section

namespace RandomShortening

open Module Submodule

variable {F V W T : Type} [Field F] [Finite F] [AddCommGroup V] [Module F V] [Finite V]
variable [AddCommGroup W] [Module F W] [Finite W] {p : Params F} {ζ : Law (V →ₗ[F] W)} {π : Law (V × T)} {ϑ : ℝ}

/-- Two copies of a random map that use the same buckets, the cosets of `N`, and are nearly as far from equal as that
allows. -/
structure FarCopies (ζ : Law (V →ₗ[F] W)) (π : Law (V × T)) (N : Submodule F W)
    (ρ : Law ((V →ₗ[F] W) × (V →ₗ[F] W))) : Prop where
  fst : ρ.map Prod.fst = ζ
  snd : ρ.map Prod.snd = ζ
  buckets : ∀ w ∈ ρ.support, ∀ v, N.mkQ (w.1 v) = N.mkQ (w.2 v)
  far : finrank F V * (87 / 100 * entropyInside (carry ζ π) N) ≤ ρ.entropy - ζ.entropy

/-! ## The difference has large rank -/

/-- If the entropy of the values is diffuse, then the difference of far copies has large rank, even on a given subspace
`G` with nine tenths of the dimension. For otherwise one copy could be described too cheaply with the help of the other. -/
theorem Stable.rank_of_difference (stable : Stable p ζ π) (diffuse : Diffuse F ϑ (carry ζ π)) {N : Submodule F W}
    (big : 1 / 100 ≤ entropyInside (carry ζ π) N) {ρ : Law _} (hρ : FarCopies ζ π N ρ)
    (G : Submodule F V) (hG : 10 * codim G ≤ finrank F V) :
    3 / 4 * entropyInside (carry ζ π) N ≤
      ρ.ex fun w => min (ϑ * finrank F (G.map (w.1 - w.2))) (entropyInside (carry ζ π) N) := by
  have (S : Submodule F W) : ∃ P : W →ₗ[F] W, ∀ x y, P x = P y ↔ S.mkQ x = S.mkQ y := by
    obtain ⟨lift, h⟩ := S.mkQ.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 S.mkQ_surjective)
    exact ⟨lift ∘ₗ S.mkQ, fun x y => (Function.LeftInverse.injective (g := S.mkQ) (LinearMap.congr_fun h)).eq_iff⟩
  choose modulo modulo_eq using this
  let image (w : (V →ₗ[F] W) × (V →ₗ[F] W)) := G.map (w.1 - w.2)
  let coarse (w : (V →ₗ[F] W) × (V →ₗ[F] W)) := modulo (image w) ∘ₗ w.1
  -- First describe the image of `G` under the difference.
  have first : (ρ.map image).entropy ≤ (p.D : ℝ) ^ 11 := p.entropy_subspace_le stable.small _
  -- Modulo this image the two maps agree on `G`, and each other dimension costs the entropy inside a bucket.
  have bucket : (π.map Prod.fst).ex (fun v => ρ.condEntropy (coarse · v) fun w => (image w, w.2)) ≤
      entropyInside (carry ζ π) N := by
    refine (Law.ex_mono _ fun v => ?_).trans (ex_condEntropy_le_entropyInside ζ π N)
    rw [← hρ.fst, Law.condEntropy_map]
    refine ρ.condEntropy_mono _ _ _ _ fun w hw w' hw' e => ?_
    rw [Prod.mk.injEq] at e
    exact ⟨by rw [hρ.buckets w hw, hρ.buckets w' hw', e.2], fun h => by simp only [coarse, LinearMap.comp_apply, e.1, h]⟩
  have agree (w) {v} (hv : v ∈ G) : coarse w v = modulo (image w) (w.2 v) :=
    (modulo_eq _ _ _).2 ((Submodule.Quotient.eq _).2 ⟨v, hv, rfl⟩)
  have second := condEntropy_le_of_values stable.flat stable.large stable.small ρ coarse _ bucket G
    fun w _ w' _ e v hv => by rw [agree w hv, agree w' hv, (Prod.mk.inj e).1, (Prod.mk.inj e).2]
  -- What is left of a value lies both inside the image and inside a bucket.
  have rest : (π.map Prod.fst).ex (fun v => ρ.condEntropy (·.1 v) fun w => (coarse w, image w, w.2)) ≤
      ρ.ex (fun w => min (ϑ * finrank F (G.map (w.1 - w.2))) (entropyInside (carry ζ π) N)) + 1 / 10 ^ 4 := by
    refine le_trans (Law.ex_mono _ fun v => ?_)
      ((stable.decouple ρ hρ.fst image first fun S y => (modulo S y, N.mkQ y)).trans
        (add_le_add (ρ.ex_mono fun w => le_min (le_trans ?_ (diffuse (image w))) ?_) le_rfl))
    · refine ρ.condEntropy_mono _ _ _ _ fun w hw w' hw' e => ⟨?_, id⟩
      simp only [Prod.mk.injEq] at e ⊢
      exact ⟨⟨LinearMap.congr_fun e.1 v, by rw [hρ.buckets w hw, hρ.buckets w' hw', e.2.2]⟩, e.2.1⟩
    all_goals exact Law.condEntropy_mono _ _ _ _ _ (by simp only [Prod.mk.injEq, modulo_eq]; tauto)
  have third := condEntropy_le_of_values stable.flat stable.large stable.small ρ Prod.fst _ rest ⊥ (by simp)
  rw [codim, finrank_bot, Nat.sub_zero] at third
  have total : ρ.entropy - ζ.entropy ≤ ρ.condEntropy (fun w => (image w, coarse w, w.1)) Prod.snd :=
    hρ.snd ▸ ρ.condEntropy_mono Prod.fst Prod.snd _ _
  rw [ρ.condEntropy_pair, ρ.condEntropy_pair] at total
  have hG : 10 * (codim G : ℝ) ≤ finrank F V := by exact_mod_cast hG
  have K_nonneg : (0 : ℝ) ≤ finrank F V := Nat.cast_nonneg _
  have K_pos : (0 : ℝ) < finrank F V := by exact_mod_cast (pow_pos p.D_pos _).trans_le stable.large
  refine le_of_mul_le_mul_left ?_ K_pos
  linarith [hρ.far, ρ.condEntropy_le_entropy image Prod.snd, p.pow_le_mul_ξ stable.large 11,
    mul_le_mul_of_nonneg_right hG (le_trans (by norm_num) big), mul_le_mul_of_nonneg_left big K_nonneg,
    mul_le_mul_of_nonneg_left p.ξ_le K_nonneg]

/-! ## The difference has few values -/

omit [Finite F] [Finite V] [Finite W] in
/-- The two values together have `B + r` bits, which their difference shares with either of them. -/
theorem FarCopies.value_given_difference {N : Submodule F W} {ρ : Law _} (hρ : FarCopies ζ π N ρ) :
    (π.map Prod.fst).ex (fun v => ρ.condEntropy (·.1 v) fun w => w.1 - w.2) ≤
      valueEntropy ζ π + entropyInside (carry ζ π) N - valueEntropy (ρ.map fun w => w.1 - w.2) π := by
  have one : valueEntropy ζ π = (ρ.prod π).condEntropy (fun w => w.1.1 w.2.1) (·.2.2) := hρ.fst ▸ rfl
  have other : (ρ.prod π).condEntropy (fun w => w.1.2 w.2.1) (fun w => (w.1.1 w.2.1, w.2.2)) ≤
      entropyInside (carry ζ π) N := by
    rw [← hρ.snd]
    refine (ρ.prod π).condEntropy_mono _ _ (fun w => w.1.2 w.2.1) (fun w => (N.mkQ (w.1.2 w.2.1), w.2.2))
      fun w hw w' hw' e => ⟨?_, id⟩
    rw [← hρ.buckets _ (Law.mem_support_prod.1 hw).1, ← hρ.buckets _ (Law.mem_support_prod.1 hw').1,
      (Prod.mk.inj e).1, (Prod.mk.inj e).2]
  have difference : valueEntropy (ρ.map fun w => w.1 - w.2) π =
    (ρ.prod π).condEntropy (fun w => w.1.1 w.2.1 - w.1.2 w.2.1) (·.2.2) := rfl
  have both := (ρ.prod π).condEntropy_comp_le (fun w => (w.1.1 w.2.1, w.1.2 w.2.1)) (·.2.2) fun y => (y.1 - y.2, y.1)
  rw [Law.condEntropy_pair, Law.condEntropy_pair] at both
  calc _ ≤ (π.map Prod.fst).ex (fun v => ρ.condEntropy (·.1 v) fun w => w.1 v - w.2 v) :=
        Law.ex_mono _ fun v => ρ.condEntropy_le_given_comp _ (fun w => w.1 - w.2) (· v)
    _ ≤ _ := ex_condEntropy_le_given_top π ρ (fun w v => w.1 v) fun w v => w.1 v - w.2 v
    _ ≤ _ := by linarith

/-- Describe the pair by its difference and then by the first map. Where the two agree, the difference is free. -/
theorem Stable.entropy_pair_le (stable : Stable p ζ π) {N : Submodule F W} {ρ : Law _} (hρ : FarCopies ζ π N ρ)
    {S : Submodule F V} (agree : ∀ w ∈ ρ.support, ∀ v ∈ S, w.1 v = w.2 v) :
    ρ.entropy ≤ finrank F V * (valueEntropy ζ π + entropyInside (carry ζ π) N + 4 * p.ξ) -
      finrank F S * valueEntropy (ρ.map fun w => w.1 - w.2) π := by
  obtain ⟨flat, large, small, -⟩ := stable
  have difference := condEntropy_le_of_values flat large small ρ (fun w => w.1 - w.2) (fun _ => ())
    (h := valueEntropy (ρ.map fun w => w.1 - w.2) π)
    (by simp only [Law.condEntropy_const]; exact ex_entropy_le_topEntropy (ρ.map fun w => w.1 - w.2) π id)
    S fun w hw w' hw' _ v hv => by simp [agree w hw v hv, agree w' hw' v hv]
  rw [Law.condEntropy_const, codim, Nat.cast_sub S.finrank_le] at difference
  have first := condEntropy_le_of_values flat large small ρ Prod.fst _ hρ.value_given_difference ⊥ (by simp)
  rw [codim, finrank_bot, Nat.sub_zero] at first
  rw [← ρ.entropy_map_of_injective (f := fun w => (w.1 - w.2, w.1)) fun w w' e =>
    Prod.ext (Prod.mk.inj e).2 (by simpa [(Prod.mk.inj e).2] using (Prod.mk.inj e).1), Law.entropy_pair]
  linarith

/-- The buckets of a map cost `B - r` bits per dimension, and its values on `t` dimensions then cost `r` bits each. -/
theorem Stable.exists_shared (stable : Stable p ζ π) (N : Submodule F W) {t : ℕ} (ht : t ≤ finrank F V) :
    ∃ S : Submodule F V, t ≤ finrank F S ∧ (ζ.map fun Z => (N.mkQ ∘ₗ Z, fun v : S => Z v)).entropy ≤
      finrank F V * (valueEntropy ζ π - entropyInside (carry ζ π) N + 4 * p.ξ) + t * entropyInside (carry ζ π) N := by
  obtain ⟨flat, large, small, -⟩ := stable
  have buckets := entropy_le_of_values flat large
    ((finrank_quotient_eq_codim N).trans_le ((Nat.sub_le _ _).trans small)) (ζ.map (N.mkQ ∘ₗ ·))
    (h := valueEntropy ζ π - entropyInside (carry ζ π) N)
    ((ex_entropy_le_topEntropy ζ π N.mkQ).trans (by rw [entropyInside_eq, sub_sub_cancel]))
  obtain ⟨S, hS, values⟩ := exists_cheap_restriction flat large small ζ (fun Z => Z) (N.mkQ ∘ₗ ·)
    ((Law.ex_mono _ fun v => ζ.condEntropy_le_given_comp _ (N.mkQ ∘ₗ ·) (· v)).trans
      (ex_condEntropy_le_entropyInside ζ π N)) ⊥ (by simp) ht
  refine ⟨S, by unfold codim at hS; omega, ?_⟩
  rw [ζ.entropy_pair]
  linarith

/-- **Lemma 9.4, step (c).** Copies that share their buckets and a tenth of their values are far from equal, and the
values of their difference have little more entropy than a bucket. -/
theorem Stable.exists_farCopies (stable : Stable p ζ π) {N : Submodule F W}
    (big : valueEntropy ζ π / 20 ≤ entropyInside (carry ζ π) N) :
    ∃ ρ, FarCopies ζ π N ρ ∧ valueEntropy (ρ.map fun w => w.1 - w.2) π ≤ 3 / 2 * entropyInside (carry ζ π) N := by
  obtain ⟨t, t_le, le_t⟩ : ∃ t, 10 * t ≤ finrank F V ∧ finrank F V < 11 * t :=
    ⟨finrank F V / 10, by have := p.D_large; have := (Nat.le_self_pow (n := 100) (by decide) p.D).trans stable.large; omega⟩
  obtain ⟨S, hS, cheap⟩ := stable.exists_shared N (t := t) (by omega)
  let shared (Z : V →ₗ[F] W) := (N.mkQ ∘ₗ Z, fun v : S => Z v)
  change (ζ.map shared).entropy ≤ _ at cheap
  have pair := entropy_copies ζ shared
  have t_le : 10 * (t : ℝ) ≤ finrank F V := by exact_mod_cast t_le
  have le_t : (finrank F V : ℝ) < 11 * t := by exact_mod_cast le_t
  have r_nonneg : 0 ≤ entropyInside (carry ζ π) N := Law.condEntropy_nonneg _ _ _
  have slack : valueEntropy ζ π / 1000 + 4 * p.ξ ≤ entropyInside (carry ζ π) N / 45 := by
    linarith only [p.ξ_le, stable.moves, big]
  replace slack := mul_le_mul_of_nonneg_left slack (finrank F V).cast_nonneg
  have hρ : FarCopies ζ π N (copies ζ shared) :=
    ⟨copies_map_fst _ _, copies_map_snd _ _, fun w hw v => (congrArg (·.1 v) (eq_of_mem_copies hw) :),
      by linarith only [pair, cheap, slack, stable.crowded, mul_le_mul_of_nonneg_right t_le r_nonneg,
        mul_nonneg t.cast_nonneg r_nonneg]⟩
  refine ⟨_, hρ, le_of_mul_le_mul_left ?_ (by linarith only [t_le, le_t] : (0 : ℝ) < t)⟩
  have described := stable.entropy_pair_le hρ (S := S) fun w hw v hv =>
    (congrArg (·.2 ⟨v, hv⟩) (eq_of_mem_copies hw) :)
  have saved := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hS)
    (topEntropy_nonneg _ _ : 0 ≤ valueEntropy ((copies ζ shared).map fun w => w.1 - w.2) π)
  linarith only [pair, cheap, slack, stable.crowded, described, saved, mul_le_mul_of_nonneg_right le_t.le r_nonneg,
    mul_nonneg t.cast_nonneg r_nonneg]

/-! ## The two uses -/

/-- **Some difference has a much shorter list.** Its values have half the entropy, and the entropy per dimension of its
image is at most three times what it was. -/
theorem Stable.exists_short_difference (stable : Stable p ζ π) (diffuse : Diffuse F ϑ (carry ζ π))
    (G : Submodule F V) (hG : 10 * codim G ≤ finrank F V) :
    ∃ Z ∈ ζ.support, ∃ Z' ∈ ζ.support, topEntropy π ⇑(Z - Z') ≤ valueEntropy ζ π / 2 + 3 * p.a ∧
      topEntropy π ⇑(Z - Z') < 3 * ϑ * finrank F (G.map (Z - Z')) := by
  have moves := stable.moves
  obtain ⟨N, lower, upper⟩ := exists_buckets p (carry ζ π) (r := valueEntropy ζ π / 20) (by linarith) (by linarith)
  obtain ⟨ρ, hρ, short⟩ := stable.exists_farCopies lower
  have rank := stable.rank_of_difference diffuse (by linarith) hρ G hG
  have mean : ρ.ex (fun w => topEntropy π ⇑(w.1 - w.2)) ≤ valueEntropy (ρ.map fun w => w.1 - w.2) π :=
    ex_topEntropy_le id ρ fun w => π.map fun y => ((w.1 - w.2) y.1, y.2)
  obtain ⟨w, hw, good⟩ := ρ.exists_mem_ex_le fun w =>
    min (ϑ * finrank F (G.map (w.1 - w.2))) (entropyInside (carry ζ π) N) - topEntropy π ⇑(w.1 - w.2) / 3
  rw [Law.ex_sub, Law.ex_div_const, le_sub_iff_add_le, le_min_iff] at good
  exact ⟨w.1, hρ.fst ▸ Law.mem_support_map.2 ⟨w, hw, rfl⟩, w.2, hρ.snd ▸ Law.mem_support_map.2 ⟨w, hw, rfl⟩,
    by linarith [good.2], by linarith [good.1]⟩

/-- **Two of the maps agree too often.** If the values had few bits, then two copies that agree at one random row would
be hardly rarer than two independent ones. But their difference has large rank, and so kills almost no rows. -/
theorem Stable.g_le_valueEntropy (stable : Stable p ζ π) (diffuse : Diffuse F ϑ (carry ζ π)) (ϑ_nonneg : 0 ≤ ϑ)
    (thin : 20 * ϑ * p.g ≤ 1) : p.g ≤ 3 * valueEntropy ζ π := by
  classical
  have moves := stable.moves
  have one_bucket (x y : W) : (⊤ : Submodule F W).mkQ x = (⊤ : Submodule F W).mkQ y := (Submodule.Quotient.eq _).2 mem_top
  have all : entropyInside (carry ζ π) (⊤ : Submodule F W) = valueEntropy ζ π := by
    rw [entropyInside_eq, sub_eq_self]
    exact Law.condEntropy_eq_zero_iff.2 fun _ _ _ _ _ => one_bucket _ _
  let LargeRank (w : (V →ₗ[F] W) × (V →ₗ[F] W)) := p.g ≤ finrank F ((⊤ : Submodule F V).map (w.1 - w.2))
  have often (v : V) : 1 / 2 ≤ (copies ζ (· v)).pr LargeRank := by
    have hρ : FarCopies ζ π ⊤ (copies ζ (· v)) := by
      refine ⟨copies_map_fst _ _, copies_map_snd _ _, fun _ _ _ => one_bucket _ _, ?_⟩
      rw [all, entropy_copies]
      linarith [stable.crowded, p.entropy_small_le stable.small (ζ.map (· v)), p.pow_le_mul_ξ stable.large 6,
        mul_le_mul_of_nonneg_left (by linarith [p.ξ_le] : p.ξ ≤ 129 / 1000 * valueEntropy ζ π) (finrank F V).cast_nonneg]
    have rank := stable.rank_of_difference diffuse (by linarith) hρ ⊤ (by simp [codim])
    rw [all] at rank
    have bound (w : (V →ₗ[F] W) × (V →ₗ[F] W)) :
        min (ϑ * finrank F ((⊤ : Submodule F V).map (w.1 - w.2))) (valueEntropy ζ π) ≤
          if LargeRank w then valueEntropy ζ π else valueEntropy ζ π / 2 := by
      split_ifs with h
      · exact min_le_right _ _
      · have := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).2 (not_le.1 h).le) ϑ_nonneg
        exact (min_le_left _ _).trans (by linarith)
    have := rank.trans (Law.ex_mono _ bound)
    rw [Law.ex_ite] at this
    exact le_of_mul_le_mul_left (by linarith) (by linarith : 0 < valueEntropy ζ π)
  have seldom : (π.map Prod.fst).ex (fun v => (ζ.prod ζ).pr fun w => w.2 v = w.1 v ∧ LargeRank w) ≤ 4 * p.β := by
    refine (Law.ex_comm _ _ _).trans_le (Law.ex_le_const _ fun w => ?_)
    change (π.map Prod.fst).pr (fun v => w.2 v = w.1 v ∧ LargeRank w) ≤ _
    by_cases h : LargeRank w
    · refine (Law.pr_mono _ fun v hv => ?_).trans (stable.flat.pr_le_of_le_codim (U := LinearMap.ker (w.1 - w.2)) ?_)
      · exact sub_eq_zero.2 hv.1.symm
      · rw [codim, ← (w.1 - w.2).finrank_range_add_finrank_ker, Nat.add_sub_cancel, LinearMap.range_eq_map]
        exact h
    · exact (Law.pr_eq_zero _ fun v hv => h hv.2).trans_le (by linarith [p.β_pos])
  obtain ⟨k, hk, k_large⟩ : ∃ k, p.g = k + 5 ∧ 100 ≤ k := ⟨p.g - 5, by have := p.sizes; omega⟩
  have half := (π.map Prod.fst).const_le_ex fun v => (often v).trans (pr_copies_le ζ (· v) LargeRank (k := k) (by omega))
  rw [Law.ex_add, Law.ex_div_const, Law.ex_const_mul] at half
  have bias : 2 ^ k * p.β = 1 / 32 := by rw [Params.β, hk, pow_add, ← mul_assoc, ← mul_pow]; norm_num
  have k_large : (100 : ℝ) ≤ k := by exact_mod_cast k_large
  have bits : 3 / 8 * k ≤ (π.map Prod.fst).ex fun v => (ζ.map (· v)).entropy :=
    (le_div_iff₀ (by linarith)).1 (by linarith [mul_le_mul_of_nonneg_left seldom (by positivity : (0 : ℝ) ≤ 2 ^ k)])
  have := bits.trans (ex_entropy_le_topEntropy ζ π id)
  rw [hk]
  push_cast
  linarith

end RandomShortening
