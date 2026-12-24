import PlantedClique.TensorPca.Precision.Turns

/-!
# Lemma 14.16, at one node

In both runs the coins of the first two messages can be drawn at the start. We couple them, and discard the rare ones
for which the exact run is unstable. Then, message after message, the run in finite precision sends a rounding of what
the exact run sends.
-/

noncomputable section

namespace PlantedClique.Pca

open Matrix Rounded

variable {C : Type} [Fintype C] {n t w S : ℕ} {Λ δ s : ℝ} {φ φ' ψ ψ' : C → ℝ}

/-! ## The rounding of an exact conversation -/

/-- The exact messages at one node, rounded. -/
def roundMessages (w : ℕ) (o : Outcome n t C) : Law (Transcript n w t C) :=
  (roundedMatrix ((t + 3) * w) o.Y).prod ((roundedMatrix ((t + 2) * w) o.X).prod (roundBases w o.bases))

@[fun_prop] theorem measurable_roundMessages (w : ℕ) : Measurable (roundMessages w : Outcome n t C → _) := by
  unfold roundMessages; fun_prop

/-- The rounded messages, and the signs of the two last numbers. -/
def roundOutcome (w : ℕ) (o : Outcome n t C) : Law (Transcript n w t C × Bool × Bool) :=
  (roundMessages w o).prod (lastSigns t o.α o.β)

@[fun_prop] theorem measurable_roundOutcome (w : ℕ) : Measurable (roundOutcome w : Outcome n t C → _) := by
  unfold roundOutcome; fun_prop

/-! ## Drawing the coins first -/

/-- The rounding of the exact conversation, given the coins of its first two messages. -/
private def idealRest (w : ℕ) (s : ℝ) (φ ψ : C → ℝ) (ω : OpeningCoins n t C) : Law (Transcript n w t C × Bool × Bool) :=
  (roundedMatrix ((t + 3) * w) (ω.Y φ)).bind fun Y => (roundedMatrix ((t + 2) * w) (ω.X s φ ψ)).bind fun X =>
    (idealTurns w (polar (ω.X s φ ψ) *ᵥ ω.c) ω.d).map fun r => ((Y, X, r.1), r.2)

/-- The exact conversation may draw these coins first. -/
private theorem mixture_conversation :
    (conversation n t s φ ψ).mixture (roundOutcome w) = (openingCoins n t C).mixture (idealRest w s φ ψ) := by
  have coins_first : conversation n t s φ ψ = (openingCoins n t C).bind fun ω =>
      (turns (polar (ω.X s φ ψ) *ᵥ ω.c) ω.d).map fun Us =>
        ⟨ω.Y φ, ω.X s φ ψ, Us, (polar (ω.X s φ ψ) *ᵥ ω.c) ⬝ᵥ Us.line, ω.d ⬝ᵥ Us.line⟩ := by
    simp only [conversation, withNoise, openingCoins, OpeningCoins.X, OpeningCoins.Y, Random.prod_eq]
    simp (disch := fun_prop) only [Random.bind_bind, Random.map_bind]
  rw [coins_first, Random.bind_mixture _ (by unfold OpeningCoins.Y; fun_prop)]
  refine congrArg _ (funext fun ω => ?_)
  -- The first two messages can then be rounded before the turns are drawn.
  simp (disch := fun_prop) only [idealRest, idealTurns, ← Random.mixture_map]
  simp (disch := intro; fun_prop) only [← Random.mixture_comm]
  exact Random.map_mixture _

/-- The coins of the first two messages in finite precision: Alice's direction and noise, and then Bob's. -/
private abbrev RoundedCoins (n S t : ℕ) (C : Type) : Type :=
  (Held n S (t + 1) × Digits S (Fin (n ^ (t + 1)) × C)) × Held n S t × Digits S (Fin (n ^ t) × Fin (n ^ (t + 1)))

/-- The distribution of these coins. -/
private def roundedCoins (n S t : ℕ) (C : Type) [Fintype C] : Law (RoundedCoins n S t C) :=
  ((Rounded.sphere S _).prod (roundedGaussian S _)).prod ((Rounded.sphere S _).prod (roundedGaussian S _))

/-- The conversation in finite precision, given the coins of its first two messages. -/
private def roundedRest (w : ℕ) (s : ℝ) (φ ψ : C → ℝ) : RoundedCoins n S t C → Law (Transcript n w t C × Bool × Bool)
  | ((c, G), d, G') =>
    (roundedMatrix ((t + 3) * w) (√((n : ℝ) ^ (t + 1)) • vecMulVec (entries c) φ + mat (entries G))).bind fun Y =>
    (roundedMatrix ((t + 2) * w) (s • vecMulVec (entries d) (mat (entries Y) *ᵥ ψ) + mat (entries G'))).bind fun X =>
    (roundedMatrix ((t + 1) * w) (Rounded.polar (mat (entries X))ᵀ)).bind fun B =>
    (Rounded.turns n w S t (B, c, d)).map fun r => ((Y, X, r.1), r.2)

/-- The conversation in finite precision may draw them first too. -/
private theorem Rounded.conversation_eq :
    Rounded.conversation n w S t s φ ψ = (roundedCoins n S t C).bind (roundedRest w s φ ψ) := by
  simp only [Rounded.conversation, Rounded.withNoise, roundedCoins, roundedRest, Law.prod, Law.bind_bind, Law.map_bind]
  exact Law.bind_congr _ fun c => Law.bind_congr _ fun G =>
    (Law.bind_comm _ _ _).trans (Law.bind_congr _ fun d => Law.bind_comm _ _ _)

/-! ## Coupling the coins -/

/-- The coins `ω'` are near the exact coins `ω`, and these give a stable run. Bob's coins are compared only to the `L`
places of the message that he answers. -/
private structure GoodCoins (Λ : ℝ) (L : ℕ) (s : ℝ) (φ ψ : C → ℝ) (ω : OpeningCoins n t C) (ω' : RoundedCoins n S t C) :
    Prop where
  unit_c : l2Norm ω.c = 1
  unit_d : l2Norm ω.d = 1
  near_c : NearVector Λ S 10 ω.c (entries ω'.1.1)
  near_G : NearMatrix Λ S 2 ω.G (mat (entries ω'.1.2))
  near_d : NearVector Λ L 10 ω.d (entries ω'.2.1)
  near_G' : NearMatrix Λ L 2 ω.G' (mat (entries ω'.2.2))
  conditioned : ω.Conditioned s φ ψ
  innerProduct : Λ⁻¹ ≤ |ω.innerProduct s φ ψ|

/-- The coins can be coupled so that they are nearly always good. -/
private theorem Stable.coupled_coins (stable : Stable n t Λ δ) (large : 24 ≤ Λ) (few : Fintype.card C ≤ Λ) {L : ℕ}
    (fine : L ≤ S) (faint : |s| ≤ 1 / n) (hφ : l2Norm φ ≤ 1) (hψ : l2Norm ψ = 1) :
    Coupled (8 * δ) (GoodCoins Λ L s φ ψ) (openingCoins n t C) (roundedCoins n S t C) := by
  have : NeZero n := ⟨stable.pos.ne'⟩
  have alice := (coupled_sphere large stable.rows (le_refl S)).prod
    (coupled_gaussianMatrix large stable.rows few (le_refl S))
  have bob := (coupled_sphere large stable.columns fine).prod
    (coupled_gaussianMatrix large stable.columns stable.rows fine)
  have coins := alice.prod bob
    |>.and (stable.reply C s φ ψ faint hφ hψ) (by unfold OpeningCoins.Conditioned; fun_prop)
    |>.and (stable.innerProduct C s φ ψ hφ) (by unfold OpeningCoins.innerProduct; fun_prop)
  refine coins.mono (by linarith [stable.small]) ?_
  rintro ω ω' ⟨⟨⟨⟨⟨unit_c, near_c⟩, near_G⟩, ⟨unit_d, near_d⟩, near_G'⟩, conditioned⟩, innerProduct⟩
  exact ⟨unit_c, unit_d, near_c, near_G, near_d, near_G', conditioned, innerProduct⟩

/-! ## Message after message -/

/-- Given good coins, every message is nearly always a rounding of the exact one. -/
private theorem GoodCoins.close {ω : OpeningCoins n t C} {ω' : RoundedCoins n S t C}
    (good : GoodCoins Λ ((t + 3) * w) s φ ψ ω ω') (stable : Stable n t Λ δ) (ample : Ample Λ w) (fine : (t + 4) * w ≤ S)
    (faint : |s| ≤ 1) (hψ : l2Norm ψ = 1) (near_φ : NearVector Λ S 34 φ φ') (near_ψ : NearVector Λ S 34 ψ ψ') :
    Close (5 * t * δ + Λ⁻¹ + Λ⁻¹ + Λ⁻¹) (idealRest w s φ ψ ω) (roundedRest w s φ' ψ' ω') := by
  obtain ⟨⟨c, G⟩, d, G'⟩ := ω'
  rw [idealRest, roundedRest]
  -- Alice's first message.
  have near_Y : NearMatrix Λ S 48 (ω.Y φ) _ :=
    ((good.near_c.vecMulVec near_φ).smul (.sqrt (c := n ^ (t + 1)) (by simpa using stable.rows))).add good.near_G
  refine near_Y.send ample (by linarith) fun Y sent_Y => ?_
  -- Bob's reply.
  have near_ξ : NearVector Λ ((t + 3) * w) 51 (ω.Y φ *ᵥ ψ) (mat (entries Y) *ᵥ ψ') :=
    (near_Y.heard ample (by linarith) sent_Y).mulVec (near_ψ.coarsen hψ.le ample (by linarith))
  have near_X : NearMatrix Λ ((t + 3) * w) 65 (ω.X s φ ψ) _ :=
    ((good.near_d.vecMulVec near_ξ).smul (.of_abs_le_one faint)).add good.near_G'
  refine near_X.send ample (by linarith) fun X sent_X => ?_
  -- Its polar factor, which Alice keeps to herself. The exact run may round it too, and ignore the result.
  have near_F : NearMatrix Λ ((t + 2) * w) 68 (polar (ω.X s φ ψ)ᵀ) (Rounded.polar (mat (entries X))ᵀ) :=
    (near_X.heard ample (by linarith) sent_X).transpose.polar
      (by rw [Fintype.card_fin, Nat.cast_pow]; exact good.conditioned)
  rw [← Law.bind_const (roundedMatrix ((t + 1) * w) (polar (ω.X s φ ψ)ᵀ)) (Law.map _ _)]
  refine near_F.send ample (by linarith) fun B kept => .map ?_ _
  -- The turns.
  have transposed : (polar (ω.X s φ ψ)ᵀ)ᵀ = polar (ω.X s φ ψ) := by rw [polar_transpose, transpose_transpose]
  have tracks : Tracks Λ (polar (ω.X s φ ψ)ᵀ) ω.c ω.d ((B, c, d) : State (Sent n w) (Held n S) t) :=
    .of_polar kept (good.near_c.coarsen good.unit_c.le ample (by linarith))
      (good.near_d.coarsen good.unit_d.le ample (by linarith)) good.unit_c.le good.unit_d.le
      (by rw [transposed]; exact good.innerProduct)
  simpa only [transposed] using tracks.close stable ample (by linarith)

/-- The conversation in finite precision is close to a rounding of the exact one. The parties' tensors `φ'` and `ψ'` may
have the errors that come from computing them out of rounded edge vectors. -/
theorem Stable.close_conversation (stable : Stable n t Λ δ) (ample : Ample Λ w) (fine : (t + 4) * w ≤ S)
    (faint : |s| ≤ 1 / n) (hφ : l2Norm φ ≤ 1) (hψ : l2Norm ψ = 1) (near_φ : NearVector Λ S 34 φ φ')
    (near_ψ : NearVector Λ S 34 ψ ψ') :
    Close ((5 * t + 11) * δ) ((conversation n t s φ ψ).mixture (roundOutcome w))
      (Rounded.conversation n w S t s φ' ψ') := by
  have large := ample.large
  have nonneg := stable.nonneg ample
  have strength : |s| ≤ 1 := faint.trans (div_le_one_of_le₀ (Nat.one_le_cast.2 stable.pos) n.cast_nonneg)
  have coins := stable.coupled_coins (L := (t + 3) * w) (S := S) large near_φ.few (by linarith) faint hφ hψ
  have close := coins.close (by positivity) (fun _ _ good => good.close stable ample fine strength hψ near_φ near_ψ)
    (by unfold idealRest OpeningCoins.Y; fun_prop)
  rw [mixture_conversation, Rounded.conversation_eq]
  exact close.mono (by linarith [stable.small])

end PlantedClique.Pca
