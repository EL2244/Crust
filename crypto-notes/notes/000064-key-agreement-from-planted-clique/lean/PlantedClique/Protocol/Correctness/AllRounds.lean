import PlantedClique.Protocol.Correctness.OneRound
import PlantedClique.Protocol.Reversal

/-!
# Through all the rounds (Proposition 9.6, Step 2)

Given a state, the mean of Alice's sign is nearly a fixed multiple of the state's value. We call the error the *defect*
of the state. By Step 1, a regular state has hardly more defect than the next state has on average. Irregular states are
rare, because each round leaves a nearly uniform state behind. So the mean defect is small, by induction on the number
of rounds to go.
-/

noncomputable section

namespace PlantedClique.Params

open CliqueToHypergraph Finset Matrix

variable (L : Params) {t : ℕ}

/-! ## Calm messages -/

/-- The message has not much more than the norm of a random matrix. -/
def Calm (B : L.Message t) : Prop := (L.scaled B).opNorm ≤ 1 / (L.ℓ : ℝ) ^ 2

theorem Calm.opNorm_le {L : Params} {B : L.Message t} (h : L.Calm B) : (L.scaled B).opNorm ≤ 1 / 4 :=
  le_trans h (one_div_le_one_div_of_le four_pos (by nlinarith only [L.ℓ_large]))

/-- Before it is scaled, a calm message may have ℓ times the norm that is usual for its width. -/
private theorem calm_of_opNorm_le {B : L.Message t}
    (small : (mat fun q => sgn (B q)).opNorm ≤ (1 + L.ℓ) * √(L.n ^ (t + 1) : ℕ)) : L.Calm B := by
  have root : 0 < √(L.n ^ (t + 1) : ℕ) := by positivity
  rw [Calm, scaled, opNorm_real_smul, L.ν_eq]
  generalize √(L.n ^ (t + 1) : ℕ) = r at root small
  calc _ ≤ ((L.ℓ : ℝ) ^ 4 * r)⁻¹ * ((1 + L.ℓ) * r) := by rw [abs_of_pos (by positivity)]; gcongr
    _ ≤ ((L.ℓ : ℝ) ^ 4 * r)⁻¹ * ((L.ℓ : ℝ) ^ 2 * r) := by gcongr; nlinarith only [L.ℓ_large]
    _ = 1 / (L.ℓ : ℝ) ^ 2 := by field_simp

/-- A matrix with at most m² rows and with entries of at most 1 / m has columns of length at most 1. -/
private theorem opNorm_mean_le (ht : t ≤ L.R) {u : L.Dim t × L.Dim (t + 1) → ℝ} (small : ∀ q, |u q| ≤ 1 / L.m) :
    (mat u).opNorm ≤ √(L.n ^ (t + 1) : ℕ) := by
  grw [opNorm_le_frobeniusNorm, frobeniusNorm_def]
  gcongr
  calc _ ≤ ∑ _i : L.Dim t, ∑ _j : L.Dim (t + 1), (1 / (L.m : ℝ)) ^ 2 := by gcongr; exact small _
    _ ≤ (L.m ^ 2 : ℕ) * ((L.n ^ (t + 1) : ℕ) * (1 / (L.m : ℝ)) ^ 2) := by
        simp only [sum_const, card_fin, nsmul_eq_mul]
        grw [L.n_pow_le (t := t) (by omega)]
    _ = _ := by push_cast; field_simp

/-- Independent signs with small means are almost always calm, by Lemma 13.5. -/
theorem signs_calm (ht : t ≤ L.R) {u : L.Dim t × L.Dim (t + 1) → ℝ} (small : ∀ q, |u q| ≤ 1 / L.m) :
    L.Overwhelming 1 (signs u) L.Calm := by
  have around := around_signs fun q => (small q).trans (div_le_one_of_le₀ L.one_le_m L.m.cast_nonneg)
  have rare := (around.mono (one_pow 2).ge).pr_opNorm_gt_le (t := L.ℓ) (N := L.n ^ (t + 1)) one_pos
    (by linarith [L.ℓ_large]) (by simpa using Nat.pow_le_pow_right L.n_pos t.le_succ) (by simp)
  apply Overwhelming.of_pr_le
  calc (signs u).pr (¬L.Calm ·) ≤ Real.exp (-((L.ℓ : ℝ) ^ 2 / 16)) := by
        refine ((signs u).pr_mono fun B => ?_).trans rare
        contrapose!
        exact fun bounded => L.calm_of_opNorm_le (by linarith [L.opNorm_mean_le ht small])
    _ ≤ L.tiny := by
        linarith [L.two_mul_exp_le_tiny (x := (L.ℓ : ℝ) ^ 2 / 16) (by linarith [sq_nonneg (L.ℓ : ℝ)]), L.tiny_pos]
    _ ≤ _ := by crude

/-! ## The defect of a state -/

/-- The paper's Γᵢ: the fraction of the value that the last `t` rounds keep. -/
def kept (t : ℕ) : ℝ := ∏ i ∈ range t, L.roundGain i

theorem le_kept (ht : t ≤ L.R) : (1 / (L.ν : ℝ) ^ 3) ^ t ≤ L.kept t :=
  calc _ = ∏ _i ∈ range t, 1 / (L.ν : ℝ) ^ 3 := by rw [prod_const, card_range]
    _ ≤ _ := prod_le_prod₀ (fun _ _ => by positivity) fun i mem => L.le_roundGain (by have := mem_range.1 mem; omega)

theorem abs_kept_le (ht : t ≤ L.R) : |L.kept t| ≤ 1 := by
  rw [kept, abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun i mem => L.abs_roundGain_le (by have := mem_range.1 mem; omega)

/-- The mean of Alice's sign, if the conversation goes on from the state `σ`. -/
def meanSign (σ : State L.Message L.Secret t) : ℝ := (takeTurns L.speak t σ).ex fun r => clip (L.value r.2 / L.ν)

/-- The paper's Δᵢ: how far that mean is from Γᵢ / ν times the value of the state. -/
def defect (σ : State L.Message L.Secret t) : ℝ := |L.meanSign σ - L.kept t / L.ν * L.value σ|

theorem defect_nonneg (σ : State L.Message L.Secret t) : 0 ≤ L.defect σ := abs_nonneg _

theorem defect_le (ht : t ≤ L.R) (σ : State L.Message L.Secret t) : L.defect σ ≤ (L.K' : ℝ) ^ 2 := by
  rw [defect, value_eq_sum, meanSign]
  crude [L.abs_kept_le ht]

/-- With modest secrets the defect is at most m⁷. So its mean can be carried from one law of states to another. -/
theorem ex_defect_le_of_below (ht : t ≤ L.R) {c δ : ℝ} {μ μ' : Law (State L.Message L.Secret t)} (h : Below c δ μ μ')
    (nonneg : 0 ≤ c) (modest : L.Overwhelming 2 μ fun σ => L.Modest (rowSum σ.2.1) ∧ L.Modest (rowSum σ.2.2)) :
    μ.ex L.defect ≤ c * μ'.ex L.defect + (L.m : ℝ) ^ 7 * δ + 1 / (L.m : ℝ) ^ 70 := by
  have pos : 0 < (L.m : ℝ) ^ 7 := by positivity
  let capped (σ : State L.Message L.Secret t) := min (L.defect σ) (L.m ^ 7)
  have low (σ) : 0 ≤ capped σ := le_min (L.defect_nonneg σ) pos.le
  calc μ.ex L.defect ≤ μ.ex capped + 1 / (L.m : ℝ) ^ 70 := by
        refine modest.ex_le (fun σ ⟨hx, hy⟩ => le_min le_rfl ?_) (fun σ _ => L.defect_le ht σ) low
        rw [defect, value_eq_sum, meanSign]
        crude [hx, hy, L.abs_kept_le ht]
    _ ≤ c * μ'.ex capped + (L.m : ℝ) ^ 7 * δ + 1 / (L.m : ℝ) ^ 70 := by
        grw [h.ex_le_of_le pos low fun _ => min_le_right _ _]
    _ ≤ _ := by gcongr; exact min_le_left _ _

/-- After the last round, the only error is that Alice clips the value. -/
theorem ex_defect_zero_le {B : L.Message 0} (hB : L.Calm B) {y : L.Secret 0} (hy : L.Modest (rowSum y)) :
    ((unif _).ex fun x => L.defect (B, x, y)) ≤ L.tiny := by
  -- What she clips is a short linear form in Bob's secret.
  let w := rowSum y ᵥ* L.scaled B
  have hy : l2Norm (rowSum y) ≤ L.ℓ := by simpa using l2Norm_le_sqrt_card_mul (v := rowSum y) L.ℓ.cast_nonneg hy
  have narrow : 1 * w ⬝ᵥ w ≤ 1 / (L.ℓ : ℝ) ^ 2 :=
    calc _ = l2Norm w ^ 2 := by rw [one_mul, dotProduct_self_eq_l2Norm_sq]
      _ ≤ (1 / (L.ℓ : ℝ) ^ 2 * L.ℓ) ^ 2 := by grw [l2Norm_vecMul_le, hy]; gcongr; exact hB
      _ = _ := by field_simp
  calc _ = (noise L.K _).ex fun x => |clip (w ⬝ᵥ x) - w ⬝ᵥ x| := Law.ex_congr (unif _) fun x => by
        simp [w, defect, meanSign, takeTurns, kept, value, dotProduct_mulVec, L.ν_pos.ne']
    _ ≤ 2 * Real.exp (-((L.ℓ : ℝ) ^ 2 / 8)) :=
        around_noise.ex_abs_clip_sub_le (by nlinarith only [L.ℓ_large]) narrow (by simp)
    _ ≤ L.tiny := L.two_mul_exp_le_tiny (by linarith [sq_nonneg (L.ℓ : ℝ)])

/-! ## One round earlier -/

section

variable {B : L.Message (t + 1)} {y : L.Secret (t + 1)}

/-- By Step 1, a regular state has hardly more defect than the next state has on average. -/
theorem defect_le_next (ht : t < L.R) (hB : L.Calm B) {x : L.Secret (t + 2)} (hx : L.Modest (L.scaled B *ᵥ rowSum x)) :
    L.defect (B, x, y) ≤ ((L.speak t B x).ex fun s => L.defect (s.1, y, s.2)) + 1 / (L.m : ℝ) ^ 60 := by
  let expected := (L.speak t B x).ex fun s => L.kept t / L.ν * L.value (s.1, y, s.2)
  have later : |L.meanSign (B, x, y) - expected| ≤ (L.speak t B x).ex fun s => L.defect (s.1, y, s.2) :=
    (L.speak t B x).abs_ex_sub_le fun _ => le_rfl
  have now : |expected - L.kept (t + 1) / L.ν * L.value (B, x, y)| ≤ 1 / (L.m : ℝ) ^ 60 := by
    simp only [expected, Law.ex_const_mul]
    rw [show L.kept (t + 1) = L.kept t * L.roundGain t from prod_range_succ _ _, mul_div_right_comm, mul_assoc,
      ← mul_sub]
    crude [L.abs_ex_next_value_sub_le ht hB.opNorm_le hx y, L.abs_kept_le ht.le]
  exact (abs_sub_le _ expected _).trans (add_le_add later now)

/-- If the speaker's secret is uniform, then the next message and secret may be taken to be uniform too. -/
theorem ex_defect_succ_le (ht : t < L.R) (hB : L.Calm B) (hy : L.Modest (rowSum y)) :
    ((unif _).ex fun x => L.defect (B, x, y))
      ≤ (((unif _).prod (unif _)).ex fun s => L.defect (s.1, y, s.2)) + 1 / (L.m : ℝ) ^ 52 := by
  let round := (unif _).bind (L.speak t B)
  -- The state is almost always regular.
  have regular : L.Overwhelming 1 (unif (L.Secret (t + 2))) fun x => L.Modest (L.scaled B *ᵥ rowSum x) := by
    have around := around_mulVec_noise (K := L.K) (hB.opNorm_le.trans (by norm_num))
    exact .of_pr_le ((L.pr_not_modest_le around (by norm_num)).trans (by crude))
  have step : ((unif _).ex fun x => L.defect (B, x, y))
      ≤ (round.ex fun s => L.defect (s.1, y, s.2)) + 1 / (L.m : ℝ) ^ 60 + 1 / (L.m : ℝ) ^ 70 := by
    simpa only [round, Law.ex_bind, Law.ex_add, Law.ex_const] using
      regular.ex_le (fun _ => L.defect_le_next (y := y) ht hB) (fun _ _ => L.defect_le ht _) fun _ =>
        add_nonneg (Law.ex_nonneg _ _ fun _ => L.defect_nonneg _) (by positivity)
  -- By Lemma 9.4(b), the round gives a nearly uniform message and secret.
  have modest : L.Overwhelming 2 round fun s => L.Modest (rowSum y) ∧ L.Modest (rowSum s.2) :=
    (L.modest_of_uniform (x := Prod.snd) (by omega) (Law.ext' fun _ => by simp [round, speak, fresh])).mono
      fun _ new => ⟨hy, new⟩
  have uniform := L.ex_defect_le_of_below ht.le (.of_close ((L.speak_nearly_uniform ht B).map fun s => (s.1, y, s.2)))
    zero_le_one (.map modest)
  have errors : 1 / (L.m : ℝ) ^ 60 + (L.m : ℝ) ^ 7 * (1 / (L.m : ℝ) ^ 60) + 2 * (1 / (L.m : ℝ) ^ 70)
      ≤ 1 / (L.m : ℝ) ^ 52 := by crude
  simp only [Law.ex_map] at uniform
  linarith

end

/-! ## The induction -/

/-- A random message and listener's secret, of which the first is almost always calm and the second is uniform. -/
structure Ready (π : Law (L.Message t × L.Secret t)) : Prop where
  calm : L.Overwhelming 4 π (L.Calm ·.1)
  listener : π.map Prod.snd = unif _

theorem ready_uniform (ht : t ≤ L.R) : L.Ready ((unif (L.Message t)).prod (unif (L.Secret t))) where
  calm := ((L.signs_calm ht (by simp)).of_map ((Law.prod_map_fst _ _).trans signs_zero.symm)).mono fun _ => id
  listener := Law.prod_map_snd _ _

/-- The mean defect, if these two are drawn from `π` and the speaker's secret is uniform and independent of them. -/
def meanDefect (π : Law (L.Message t × L.Secret t)) : ℝ := π.ex fun s => (unif _).ex fun x => L.defect (s.1, x, s.2)

namespace Ready

variable {L}

/-- To bound it, we may assume that the message is calm and the listener's secret is modest. -/
private theorem meanDefect_le_ex {π : Law (L.Message t × L.Secret t)} (h : L.Ready π) (ht : t ≤ L.R)
    {g : L.Secret t → ℝ} (nonneg : ∀ y, 0 ≤ g y)
    (usual : ∀ {B y}, L.Calm B → L.Modest (rowSum y) → ((unif _).ex fun x => L.defect (B, x, y)) ≤ g y) :
    L.meanDefect π ≤ (unif _).ex g + 1 / (L.m : ℝ) ^ 70 := by
  rw [← h.listener]
  exact (h.calm.and (L.modest_of_uniform (by omega) h.listener)).ex_le (fun _ good => usual good.1 good.2)
    (fun _ _ => Law.ex_le_const _ fun _ => L.defect_le ht _) fun _ => nonneg _

/-- The mean defect is hardly larger than that of a uniform state one round later. -/
theorem meanDefect_succ_le {π : Law (L.Message (t + 1) × L.Secret (t + 1))} (h : L.Ready π) (ht : t < L.R) :
    L.meanDefect π ≤ L.meanDefect ((unif (L.Message t)).prod (unif _)) + 1 / (L.m : ℝ) ^ 51 := by
  refine (h.meanDefect_le_ex ht (fun y => ?_) (L.ex_defect_succ_le ht)).trans ?_
  · exact add_nonneg (Law.ex_nonneg _ _ fun _ => L.defect_nonneg _) (by positivity)
  -- The listener's secret is uniform, and becomes the next speaker's.
  rw [Law.ex_add, Law.ex_const, Law.ex_comm, add_assoc]
  exact add_le_add le_rfl (by crude)

/-- **Proposition 9.6, Step 2.** So each round adds at most m⁻⁵¹ to the mean defect. -/
theorem meanDefect_le {π : Law (L.Message t × L.Secret t)} (h : L.Ready π) (ht : t ≤ L.R) :
    L.meanDefect π ≤ (t + 1) * (1 / (L.m : ℝ) ^ 51) := by
  induction t with
  | zero =>
    refine (h.meanDefect_le_ex ht (fun _ => L.tiny_pos.le) fun hB hy => L.ex_defect_zero_le hB hy).trans ?_
    rw [Law.ex_const, Nat.cast_zero, zero_add, one_mul]
    crude
  | succ t ih =>
    rw [Nat.cast_succ]
    linarith [h.meanDefect_succ_le ht, ih (L.ready_uniform (by omega)) (by omega)]

end Ready

end PlantedClique.Params
