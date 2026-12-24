import RandomShortening.Tower.Cost
import RandomShortening.Tower.Ladder

/-!
# A cheapest tower is stable (Lemma 9.6)

If a short message about a map helped to predict its values, then revealing it would make the tower cheaper. If a small
image `A ψ` of a map were not crowded, then so would revealing `A ψ`, its composition with the map above, and so on up to
the top. That is one condition on each map separately, so the maps stay independent, and it makes the value of `A` a
function of the top row.
-/

noncomputable section

namespace RandomShortening.Tower

open Finset Module Submodule

variable {F W : Type} [Field F] [AddCommGroup W] [Module F W] [Finite W] {p : Params F} {e j : ℕ} {f h s c : ℝ}
variable {T : Tower p e ((p.D : ℝ)⁻¹ ^ 40) f h s} {π : T.Joint j} {μ : T.RandomMap j}

/-- Reveal `A' = A ψ`, and then whatever it takes to know the value of `A'` one layer up. The price is the entropy of
`A ψ`, and the label gives back the entropy of the value of `A`. -/
theorem Coherent.reveal_step (coherent : T.Coherent) (reach : T.Reach j π c) (hj : j < p.m) (hμ : μ.support ⊆ T.maps j)
    (small : finrank F W ≤ p.D ^ 5) {A : _ →ₗ[F] W} (kills : T.Θ (j + 1) ≤ LinearMap.ker A)
    (above : ∀ A' : _ →ₗ[F] W, T.Θ j ≤ LinearMap.ker A' →
      T.Splits j π (topEntropy · A' = 0) (c + j * (p.α * topEntropy π A' + 3 * p.ξ))) :
    T.Splits (j + 1) (carry μ π) (topEntropy · A = 0)
      (c + j * (p.α * topEntropy (carry μ π) A + 3 * p.ξ) +
        (T.cost j μ π + (μ.map (A ∘ₗ ·)).entropy / T.dim j - (1 - p.α) * topEntropy (carry μ π) A + p.ξ)) := by
  have : Nonempty (Law (T.Joint j × ℝ)) := ⟨.pure (π, c)⟩
  choose! Γ parts mix mean using fun ψ (hψ : ψ ∈ μ.support) =>
    above (A ∘ₗ ψ) fun x hx => kills (coherent.respects j hj ψ (hμ hψ) x hx)
  let given (ψ : Map F _ _) : T.RandomMap j := μ.cond (A ∘ₗ · = A ∘ₗ ψ)
  let message := μ.bind fun ψ => (Γ ψ).map (ψ, ·)
  have part (w) (hw : w ∈ message.support) :
      T.Reach j w.2.1 w.2.2 ∧ topEntropy (carry (given w.1) w.2.1) A = 0 := by
    obtain ⟨ψ, hψ, hw⟩ := Law.mem_support_bind.1 hw
    obtain ⟨x, hx, rfl⟩ := Law.mem_support_map.1 hw
    have fixed : (given ψ).map (A ∘ₗ ·) = .pure (A ∘ₗ ψ) := ((given ψ).map_congr_support fun χ hχ =>
      ((Law.mem_support_cond (Law.pr_fiber_pos (A ∘ₗ ·) hψ)).1 hχ).2).trans (Law.map_const _ _)
    exact ⟨(parts ψ hψ x hx).1, (congrArg (valueEntropy · x.1) fixed).trans (parts ψ hψ x hx).2⟩
  have whole : (message.bind fun w => carry (given w.1) w.2.1) = carry μ π :=
    calc _ = μ.bind fun ψ => (Γ ψ).bind fun x => carry (given ψ) x.1 := rfl
      _ = μ.bind fun ψ => carry (given ψ) π := μ.bind_congr_support fun ψ hψ => by rw [bind_carry_right, mix ψ hψ]
      _ = _ := congrArg (carry · π) (μ.map_bind_cond (A ∘ₗ ·))
  refine ⟨message.map fun w => (carry (given w.1) w.2.1, w.2.2 + T.cost j (given w.1) w.2.1), fun y hy => ?_, whole,
    (message.ex_add _ _).trans_le (add_le_add ?upper_layers ?this_layer)⟩
  · obtain ⟨w, hw, rfl⟩ := Law.mem_support_map.1 hy
    exact ⟨(part w hw).1.down hj ((μ.support_cond_subset _).trans hμ), (part w hw).2⟩
  case upper_layers =>
    refine (μ.ex_mono_support mean).trans ?_
    have := p.α_spec.1
    simp only [Law.ex_add, Law.ex_const, Law.ex_const_mul]
    gcongr
    exact ex_topEntropy_le A μ fun ψ => π.map fun w => (ψ w.1, w.2)
  case this_layer =>
    have left : message.ex (fun w => (given w.1).entropy) = μ.condEntropy id (A ∘ₗ ·) :=
      (μ.ex_congr fun ψ => (Γ ψ).ex_const _).trans (μ.condEntropy_eq_ex id (A ∘ₗ ·)).symm
    refine (ex_cost_le reach hj hμ small kills message _ _ whole).trans ?_
    rw [message.ex_congr_support fun w hw => (part w hw).2, Law.ex_const, sub_zero, left]
    gcongr
    exact sub_le_comm.1 (μ.entropy_sub_entropy_le_condEntropy id (A ∘ₗ ·))

variable [Finite F]

/-- **Passing up.** The value of a map of small rank can be made a function of the top row. At each layer the label repays
all of the price except for the discount. -/
theorem Coherent.reveal (coherent : T.Coherent) (reach : T.Reach j π c) (small : finrank F W ≤ p.D ^ 5) (A : _ →ₗ[F] W)
    (kills : T.Θ j ≤ LinearMap.ker A) :
    T.Splits j π (topEntropy · A = 0) (c + j * (p.α * topEntropy π A + 3 * p.ξ)) := by
  induction reach with
  | @top ν hν =>
    refine ⟨.pure (ν.map fun x => (x, x), 0), fun x hx => ?_, rfl, by simp⟩
    obtain rfl : x = _ := by simpa using hx
    exact ⟨.top hν, ν.condEntropy_comp_self id A⟩
  | @down j π c μ reach hj hμ ih =>
    have large := coherent.large j hj.le
    have price := entropy_le_of_values (T.flat j hj.le _ reach.mem_rows) (by simpa using large) small (μ.map (A ∘ₗ ·))
      (ex_entropy_le_topEntropy μ π A)
    rw [finrank_fin_fun, ← div_le_iff₀' (Nat.cast_pos.2 ((pow_pos p.D_pos _).trans_le large))] at price
    refine (coherent.reveal_step reach hj hμ small kills ih).mono ?_
    rw [Nat.cast_succ]
    linarith only [price]

section Layer

variable (optimal : T.Optimal (j + 1) (carry μ π) (c + T.cost j μ π)) (coherent : T.Coherent) (reach : T.Reach j π c)
variable (hj : j < p.m) (hμ : μ.support ⊆ T.maps j)

include optimal coherent reach hj hμ

/-- **(S1)** Every small image of a cheapest random map is crowded. -/
theorem Optimal.crowded (small : finrank F W ≤ p.D ^ 5) {A : _ →ₗ[F] W} (kills : T.Θ (j + 1) ≤ LinearMap.ker A)
    (moves : 1 / 5 ≤ topEntropy (carry μ π) A) :
    T.dim j * (999 / 1000 * topEntropy (carry μ π) A) ≤ (μ.map (A ∘ₗ ·)).entropy := by
  obtain ⟨α_pos, -, total⟩ := p.α_spec
  have no_gain := optimal.least (coherent.reveal_step reach hj hμ small kills (coherent.reveal reach small))
  have le_m : (j + 1 : ℝ) ≤ p.m := by exact_mod_cast hj
  have le_D : (j + 1 : ℝ) ≤ p.D := by exact_mod_cast (by have := p.sizes; unfold Params.m at hj; omega : j + 1 ≤ p.D)
  have discounts := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right le_m α_pos.le).trans_eq total)
    (topEntropy_nonneg (carry μ π) A)
  rw [← le_div_iff₀' (Nat.cast_pos.2 ((pow_pos p.D_pos _).trans_le (coherent.large j hj.le)))]
  linarith only [no_gain, discounts, moves, mul_le_mul_of_nonneg_right le_D p.ξ_pos.le, p.D_mul_ξ_le, p.ξ_pos]

omit [Finite F] in
/-- **(S2)** A short message about a small image of a cheapest random map does not help to predict its values. -/
theorem Optimal.insensitive (small : finrank F W ≤ p.D ^ 5) {A : _ →ₗ[F] W} (kills : T.Θ (j + 1) ≤ LinearMap.ker A)
    {β : Type} (message : Law β) (given : β → Law (_ →ₗ[F] W)) (mix : message.bind given = μ.map (A ∘ₗ ·))
    (short : message.entropy ≤ (p.D : ℝ) ^ 11) :
    topEntropy (carry μ π) A ≤ message.ex (fun b => valueEntropy (given b) π) + 8 * p.ξ := by
  -- Regard the message as one about the whole map.
  let μ' (b : β) : T.RandomMap j := (given b).bind fun Z => μ.cond (A ∘ₗ · = Z)
  have whole : message.bind μ' = μ := by rw [← Law.bind_bind, mix, Law.map_bind_cond]
  have image (b) (hb : b ∈ message.support) : (μ' b).map (A ∘ₗ ·) = given b :=
    (given b).bind_congr_support (g := Law.pure) (f := fun Z => (μ.cond (A ∘ₗ · = Z)).map (A ∘ₗ ·)) fun Z hZ => by
      have possible : Z ∈ (μ.map (A ∘ₗ ·)).support := mix ▸ Law.mem_support_bind.2 ⟨b, hb, hZ⟩
      obtain ⟨ψ, hψ, rfl⟩ := Law.mem_support_map.1 possible
      exact (Law.map_congr_support _ fun χ hχ =>
        ((Law.mem_support_cond (Law.pr_fiber_pos (A ∘ₗ ·) hψ)).1 hχ).2).trans (Law.map_const _ _)
  have rows : (message.bind fun b => carry (μ' b) π) = carry μ π := by rw [bind_carry_left, whole]
  have splits : T.Splits (j + 1) (carry μ π) (fun _ => True) (c + message.ex fun b => T.cost j (μ' b) π) := by
    refine ⟨message.map fun b => (carry (μ' b) π, c + T.cost j (μ' b) π), fun y hy => ?_, rows, by simp [Law.ex_add]⟩
    obtain ⟨b, hb, rfl⟩ := Law.mem_support_map.1 hy
    exact ⟨reach.down hj fun ψ hψ => hμ (whole ▸ Law.mem_support_bind.2 ⟨b, hb, hψ⟩), trivial⟩
  have change := ex_cost_le reach hj hμ small kills message μ' (fun _ => π) rows
  rw [message.ex_congr_support (φ := fun b => topEntropy (carry (μ' b) π) A) fun b hb =>
    congrArg (valueEntropy · π) (image b hb)] at change
  have price : (μ.entropy - message.ex fun b => (μ' b).entropy) / T.dim j ≤ p.ξ := by
    have large := coherent.large j hj.le
    have := message.entropy_bind_le μ'
    rw [whole] at this
    rw [div_le_iff₀' (Nat.cast_pos.2 ((pow_pos p.D_pos _).trans_le large))]
    linarith only [this, short, p.pow_le_mul_ξ large 11]
  have α_le := p.α_spec.2.1
  refine le_of_mul_le_mul_left ?_ (by linarith only [α_le] : 0 < 1 - p.α)
  linarith only [optimal.least splits, change, price, p.ξ_pos, mul_le_mul_of_nonneg_right α_le p.ξ_pos.le]

/-- So every small image that is not nearly constant is stable. -/
theorem Optimal.stable (small : finrank F W ≤ p.D ^ 5) {A : _ →ₗ[F] W} (kills : T.Θ (j + 1) ≤ LinearMap.ker A)
    (moves : 1 / 5 ≤ topEntropy (carry μ π) A) : Stable p (μ.map (A ∘ₗ ·)) π := by
  have value : valueEntropy (μ.map (A ∘ₗ ·)) π = topEntropy (carry μ π) A := topEntropy_carry_comp μ π A id
  refine ⟨T.flat j hj.le _ reach.mem_rows, ?_, small, ?_, ?_, ?_⟩ <;> simp only [value, finrank_fin_fun]
  exacts [coherent.large j hj.le, moves, optimal.crowded coherent reach hj hμ small kills moves,
    optimal.insensitive coherent reach hj hμ small kills]

/-- **A cheapest random map is stable,** if the maps of the tower are crowded. It is nearly uniform, so it moves in a
subspace `G` with nine tenths of the dimension. -/
theorem Optimal.stableLayer (crowded : 3 * (2000 * p.m ^ 2 * (f - h + 1) + 1) < s) :
    ∃ G, 10 * codim G ≤ T.dim (j + 1) ∧ StableLayer p μ π (T.Θ (j + 1)) G := by
  have large := coherent.large j hj.le
  have flat := T.flat j hj.le _ reach.mem_rows
  have K_pos : (0 : ℝ) < T.dim j := Nat.cast_pos.2 ((pow_pos p.D_pos _).trans_le large)
  have shrinks : (T.dim (j + 1) : ℝ) ≤ T.dim j := by
    obtain ⟨ψ, hψ⟩ := (T.spread j hj).nonempty
    simpa using LinearMap.finrank_le_finrank_of_surjective (T.onto j hj ψ hψ)
  have deficit_le : T.deficit j μ ≤ 2000 * p.m ^ 2 * (f - h + 1) := by
    obtain ⟨α_pos, -, total⟩ := p.α_spec
    refine le_of_mul_le_mul_left ?_ α_pos
    rw [show p.α * (2000 * p.m ^ 2 * (f - h + 1)) = 2000 * (p.m * p.α) * (p.m * (f - h + 1)) by ring, total]
    linarith only [coherent.deficit_le_cost reach hj hμ, reach.nonneg coherent, optimal.cheap]
  rw [deficit, div_le_iff₀ K_pos] at deficit_le
  obtain ⟨G, hG, moving⟩ := (T.spread j hj).exists_moving hμ
    (by linarith only [deficit_le, shrinks, mul_lt_mul_of_pos_right crowded K_pos])
  refine ⟨G, hG, fun U hU => ?_⟩
  have small := (finrank_quotient_eq_codim U).trans_le hU.small
  have kills := hU.kills.trans U.ker_mkQ.ge
  exact optimal.stable coherent reach hj hμ small kills (le_topEntropy_of_moving flat moving hU.onto hU.nonzero)

end Layer

end RandomShortening.Tower
