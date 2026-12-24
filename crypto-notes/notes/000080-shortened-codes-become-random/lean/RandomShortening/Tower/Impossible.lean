import RandomShortening.Tower.Stabilize

/-!
# No tower is crowded (Sections 2.4 and 9)

Make the tower coherent, and go down it in the cheapest way, so that every layer is stable. At the bottom the list is short,
so any map of rank `D ^ 5` is a rung. Each difference halves the entropy and moves the rung one layer up, and at the top
this contradicts the small bias.
-/

noncomputable section

namespace RandomShortening

open Module

variable {F : Type} [Field F] [Finite F] {p : Params F} {e : ℕ} {f h s : ℝ}

/-- **The induction of Lemma 9.5.** If the maps are crowded, then `j + 1` layers below the top no rung has as few as
`6 a + 2ʲ` bits and a rank that is `20 g 3ʲ` times larger. -/
theorem Tower.Optimal.no_rung {T : Tower p e ((p.D : ℝ)⁻¹ ^ 40) f h s} {j : ℕ} {π : T.Joint (j + 1)} {c : ℝ}
    (optimal : T.Optimal (j + 1) π c) (coherent : T.Coherent) (crowded : 3 * (2000 * p.m ^ 2 * (f - h + 1) + 1) < s) :
    ∃ G, 10 * codim G ≤ T.dim (j + 1) ∧ ¬HasRung p π (T.Θ (j + 1)) G (1 / (20 * p.g * 3 ^ j)) (6 * p.a + 2 ^ j) := by
  obtain ⟨ℓ_large, ℓ_le, g_large, -⟩ := p.sizes_real
  have a_nonneg : (0 : ℝ) ≤ p.a := Nat.cast_nonneg _
  have g_pos : (0 : ℝ) < p.g := by linarith
  induction j generalizing c with
  | zero =>
    cases optimal.reach with | down reach hj hμ =>
    obtain ⟨G, hG, stable⟩ := optimal.stableLayer coherent reach hj hμ crowded
    refine ⟨G, hG, fun rung => ?_⟩
    have := rung.g_le stable (by positivity) (le_of_eq (by field_simp))
    linarith
  | succ j ih =>
    cases optimal.reach with | down reach hj hμ =>
    obtain ⟨G, hG, stable⟩ := optimal.stableLayer coherent reach hj hμ crowded
    obtain ⟨G₀, hG₀, none⟩ := ih (optimal.above coherent reach hj hμ)
    refine ⟨G, hG, fun rung => none ?_⟩
    convert rung.climb stable (fun ψ hψ => coherent.respects _ hj ψ (hμ hψ)) (G := G₀) (by simpa using hG₀) using 1
    · rw [pow_succ]
      field_simp
    · ring

/-- On every layer there is a rung of rank `D ^ 5` whose values have hardly more entropy than the labels. -/
theorem Tower.Reach.hasRung {T : Tower p e ((p.D : ℝ)⁻¹ ^ 40) f h s} {j : ℕ} {π : T.Joint j} {c ϑ B : ℝ}
    (reach : T.Reach j π c) (coherent : T.Coherent) (hj : j ≤ p.m) {G : Submodule F _} (hG : 10 * codim G ≤ T.dim j)
    (bits : f + 1 ≤ B) (ratio : f + 1 ≤ ϑ * (p.D : ℝ) ^ 5) : HasRung p π (T.Θ j) G ϑ B := by
  have two (k : ℕ) (hk : k ≠ 0) : 2 ≤ p.D ^ k := le_trans (by have := p.D_large; omega) (Nat.le_self_pow hk _)
  obtain ⟨U, hU, rank⟩ := exists_isRung (p := p) (Θ := T.Θ j) (G := G) (by
    have := T.excess j hj
    have := (Nat.mul_le_mul_left e (pow_add p.D 2 2 ▸ Nat.mul_le_mul (two 2 two_ne_zero) (two 2 two_ne_zero))).trans
      (coherent.excess_small j hj)
    have := (Nat.mul_le_mul_left (p.D ^ 5) (two 95 (by decide))).trans ((pow_add p.D 5 95).ge.trans (coherent.large j hj))
    rw [finrank_fin_fun]
    omega)
  have few : topEntropy π U.mkQ ≤ f + 1 :=
    (topEntropy_le_add π U.mkQ (label (T.list j) (T.Θ j))).trans <| add_le_add
      ((topEntropy_le_entropy _ _).trans (T.entropy j hj _ reach.mem_rows))
      ((condEntropy_given_label_le ((finrank_quotient_eq_codim U).trans_le hU.small) (T.misses j hj _ reach.mem_rows)
        (hU.kills.trans U.ker_mkQ.ge)).trans (p.ξ_le.trans (by norm_num)))
  exact ⟨U, hU, few.trans bits, by rw [rank, Nat.cast_pow]; exact few.trans ratio⟩

/-- **No tower is crowded.** The entropy `h` of the maps falls noticeably short of the entropy `f` of the labels. -/
theorem Tower.not_crowded (T : Tower p e ((p.D : ℝ)⁻¹ ^ 50) f h s) (he : 1 ≤ e)
    (large : ∀ j ≤ p.m, e * p.D ^ 100 ≤ T.dim j) (h_le : h ≤ f) (f_le : f ≤ 2 * p.D) :
    s < 10 ^ 4 * p.m ^ 2 * (f - h + 10) := by
  by_contra! crowded
  obtain ⟨T, coherent⟩ := T.exists_coherent he large
  obtain ⟨π, c, optimal⟩ := coherent.exists_optimal (by linarith)
  have m_large : (1 : ℝ) ≤ (p.m : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast (Nat.succ_pos _ : 1 ≤ p.m))
  obtain ⟨G, hG, no_rung⟩ := optimal.no_rung (j := p.ℓ + 3) coherent
    (by linarith [mul_le_mul_of_nonneg_left h_le (zero_le_one.trans m_large)])
  -- The tower is high enough to halve `D` bits down to nothing, and the rank `D ^ 5` outlasts as many divisions by three.
  obtain ⟨ℓ_large, ℓ_le, g_large, g_le, N_le⟩ := p.sizes_real
  have D_large := p.D_large_real
  have g_pos : (0 : ℝ) < p.g := by linarith [(p.a.cast_nonneg : (0 : ℝ) ≤ p.a)]
  have halvings : (2 : ℝ) ^ (p.ℓ + 3) = 8 * p.D := by rw [p.D_eq]; push_cast; ring
  have thirds : (3 : ℝ) ^ (p.ℓ + 3) ≤ (8 * p.D) ^ 2 := by
    rw [← halvings, pow_right_comm]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  refine no_rung (optimal.reach.hasRung coherent le_rfl hG (by linarith [(p.a.cast_nonneg : (0 : ℝ) ≤ p.a)]) ?_)
  rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
  calc (f + 1 + 1) * (20 * p.g * 3 ^ (p.ℓ + 3)) ≤ 3 * p.D * (p.D * (8 * p.D) ^ 2) := by gcongr ?_ * (?_ * ?_) <;> linarith
    _ ≤ (p.D : ℝ) ^ 5 := by linarith [mul_le_mul_of_nonneg_left D_large (pow_pos p.D_pos_real 4).le, pow_pos p.D_pos_real 4]

end RandomShortening
