import LubyRackoffSix.Middle.Quantities

/-!
# Each collision cancels against an equation (Section 6.1)

Run the inputs forward to the words `X` and the outputs backward to the words `Y`. The two innermost round functions can
join the ends only if each side satisfies the equations that the collisions of the other impose. Each collision gains a
factor `|G|` and each equation should cost one. So the transcript is as likely as it should be, provided that the equations
hardly affect the collision patterns.
-/

noncomputable section
namespace LubyRackoffSix
open Finset

variable {G H V ι : Type}

/-- The equations that the collisions of `Y` among the queries in `P` impose on `X`. -/
def Equations [Group G] (r : ι → G) (Y : ι → V) (P : Finset ι) (X : ι → G) : Prop :=
  ∀ i ∈ P, ∀ j ∈ P, Y i = Y j → (r i)⁻¹ * X i = (r j)⁻¹ * X j

open Classical in
/-- The number of queries in `P` that collide with an earlier query. Each of them imposes one equation. -/
def repeats [LinearOrder ι] (Y : ι → V) (P : Finset ι) : ℕ := (P.filter fun t => ∃ j < t, Y t = Y j).card

variable [Fintype ι] [LinearOrder ι] [Group G] [Fintype G]

/-- What the collisions of `Y` contribute to the probability: a gain of `|G|` for each, if `X` satisfies their equations. -/
def fit (r : ι → G) (Y : ι → V) (X : ι → G) : ℝ := Fintype.card G ^ repeats Y univ * 𝟙[Equations r Y univ X]

theorem fit_nonneg (r : ι → G) (Y : ι → V) (X : ι → G) : 0 ≤ fit r Y X :=
  mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (ind_nonneg _)

/-- Only the collision pattern of `Y` matters. -/
theorem fit_pattern (r : ι → G) (Y : ι → V) : fit r (Quotient.mk (pattern Y)) = fit r Y := by
  have : repeats (Quotient.mk (pattern Y)) univ = repeats Y univ := congrArg card (by ext; simp [Quotient.eq])
  ext X
  simp only [fit, Equations, Quotient.eq, Setoid.ker_def, this]

theorem card_image_add_repeats [DecidableEq V] (Y : ι → V) : (univ.image Y).card + repeats Y univ = Fintype.card ι := by
  have firsts : (univ.filter fun t => ¬∃ j < t, Y t = Y j).card = (univ.image Y).card := by
    refine card_bij (fun t _ => Y t) (by simp) (fun t ht t' ht' e => ?_) fun y hy => ?_
    · simp only [mem_filter] at ht ht'
      exact le_antisymm (not_lt.1 fun lt => ht.2 ⟨t', lt, e⟩) (not_lt.1 fun lt => ht'.2 ⟨t, lt, e.symm⟩)
    · obtain ⟨i, -, rfl⟩ := mem_image.1 hy
      obtain ⟨t, ht, least⟩ := exists_min_image (univ.filter fun t => Y t = Y i) id ⟨i, by simp⟩
      simp only [mem_filter, mem_univ, true_and] at ht least ⊢
      exact ⟨t, fun ⟨j, lt, e⟩ => not_le.2 lt (least j (e ▸ ht)), ht⟩
  rw [← firsts, add_comm, repeats, ← card_univ, ← card_filter_add_card_filter_not (s := univ) fun t => ∃ j < t, Y t = Y j]
  congr

/-- The probability that a random round gives prescribed words. -/
theorem mass_nextWords [Fintype H] (r : ι → G) (Y : ι → H) (X : ι → G) :
    (nextWords r Y).mass X = fit r Y X / Fintype.card G ^ Fintype.card ι := by
  classical
  have event (f : H → G) : (fun i => r i * f (Y i)) = X ↔ ∀ i, f (Y i) = (r i)⁻¹ * X i := by
    simp only [funext_iff, eq_inv_mul_iff_mul_eq]
  simp only [nextWords, Law.mass_def, pr_law, event, fit]
  by_cases solvable : Equations r Y univ X
  · obtain ⟨f₀, hf₀⟩ : ∃ f₀ : H → G, ∀ i, f₀ (Y i) = (r i)⁻¹ * X i :=
      ⟨_, Function.FactorsThrough.extend_apply (fun i j => solvable i (mem_univ i) j (mem_univ j)) 1⟩
    rw [Law.pr_congr _ (F := fun f => ∀ y ∈ univ.image Y, f y = f₀ y) (by simp [hf₀]), unif_fun,
      Law.pr_pi_forall_mem _ _ fun y x => x = f₀ y, ← card_image_add_repeats Y]
    have : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
    simp only [pr_unif_eq, prod_const, ind_pos solvable, pow_add, div_pow, one_pow]
    field_simp
  · rw [Law.pr_eq_zero _ fun f hf => solvable fun i _ j _ e => by rw [← hf, ← hf, e]]
    simp [solvable]

/-- Weighting `μ` by `u` takes at most `ε` away from any event that concerns only `α`. -/
def LosesAtMost {A S : Type} (μ : Law A) (α : A → S) (u : A → ℝ) (ε : ℝ) : Prop :=
  ∀ E : S → Prop, (μ.pr fun x => E (α x)) - ε ≤ μ.ex fun x => 𝟙[E (α x)] * u x

theorem LosesAtMost.of_one_le {A S : Type} {μ : Law A} {α : A → S} {u : A → ℝ} {ε : ℝ} (nonneg : ∀ x, 0 ≤ u x) (h : 1 ≤ ε) :
    LosesAtMost μ α u ε := fun _ =>
  (sub_nonpos.2 ((μ.pr_le_one _).trans h)).trans (μ.ex_nonneg _ fun x => mul_nonneg (ind_nonneg _) (nonneg x))

section TwoSides
variable {A B S T : Type} [Fintype S] [Fintype T] {μ : Law A} {ν : Law B} {α : A → S} {β : B → T}

private theorem ex_by_fibers (μ : Law A) (α : A → S) (φ : S → A → ℝ) :
    (μ.ex fun x => φ (α x) x) = ∑ s, μ.ex fun x => 𝟙[α x = s] * φ s x := by
  simp only [← Law.ex_sum, sum_ind_eq_mul']

/-- The total shortfall of the weights, for one side. -/
private theorem shortfall_le {u : T → A → ℝ} {ε : B → ℝ} (h : ∀ y, LosesAtMost μ α (u (β y)) (ε y)) :
    ∑ t, ∑ s, ν.pr (β · = t) * max (μ.pr (α · = s) - μ.ex fun x => 𝟙[α x = s] * u t x) 0 ≤ ν.ex ε := by
  simp only [← mul_sum]
  refine ((ν.map β).ex_eq_sum _).ge.trans (ν.ex_mono fun y => ?_)
  let short s := (μ.ex fun x => 𝟙[α x = s] * u (β y) x) ≤ μ.pr (α · = s)
  refine le_trans ?_ (sub_le_comm.1 (h y short))
  rw [← ex_ind, ex_by_fibers μ α fun s _ => 𝟙[short s], ex_by_fibers μ α fun s x => 𝟙[short s] * u (β y) x, ← sum_sub_distrib]
  refine sum_le_sum fun s _ => ?_
  by_cases hs : short s
  · simp only [ind_pos hs, one_mul, mul_one, ex_ind]
    exact max_le le_rfl (sub_nonneg.2 hs)
  · simpa [ind_neg hs] using (not_le.1 hs).le

/-- If each of two independent sides is weighted according to the pattern of the other, then the losses add up. -/
theorem losses_add {u : T → A → ℝ} {v : S → B → ℝ} {ε : B → ℝ} {ε' : A → ℝ} (u0 : ∀ t x, 0 ≤ u t x) (v0 : ∀ s y, 0 ≤ v s y)
    (hu : ∀ y, LosesAtMost μ α (u (β y)) (ε y)) (hv : ∀ x, LosesAtMost ν β (v (α x)) (ε' x)) :
    1 - (μ.ex fun x => ν.ex fun y => u (β y) x * v (α x) y) ≤ ν.ex ε + μ.ex ε' := by
  have split : (μ.ex fun x => ν.ex fun y => u (β y) x * v (α x) y) =
      ∑ s, ∑ t, (μ.ex fun x => 𝟙[α x = s] * u t x) * ν.ex fun y => 𝟙[β y = t] * v s y := by
    simp only [← Law.ex_prod_mul, ← Law.ex_sum]
    simp only [Law.ex_prod, mul_assoc, ← mul_sum, mul_left_comm (u _ _), sum_ind_eq_mul']
  have one : ∑ s, ∑ t, μ.pr (α · = s) * ν.pr (β · = t) = 1 := by
    rw [← sum_mul_sum]
    exact (congrArg₂ _ (μ.map α).sum_pr (ν.map β).sum_pr).trans (one_mul 1)
  have term {p q U V : ℝ} (p0 : 0 ≤ p) (q0 : 0 ≤ q) (U0 : 0 ≤ U) (V0 : 0 ≤ V) :
      p * q - U * V ≤ q * max (p - U) 0 + p * max (q - V) 0 := by
    rcases le_total (p - U) 0 with h | h <;> rcases le_total (q - V) 0 with h' | h' <;>
      simp only [max_eq_left, max_eq_right, h, h'] <;> nlinarith only [p0, q0, U0, V0, h, h']
  refine le_trans ?_ (add_le_add (shortfall_le hu) (shortfall_le hv))
  rw [split, ← one, sum_comm (γ := T)]
  simp only [← sum_sub_distrib, ← sum_add_distrib]
  exact sum_le_sum fun s _ => sum_le_sum fun t _ => term (Law.pr_nonneg _ _) (Law.pr_nonneg _ _)
    (μ.ex_nonneg _ fun _ => mul_nonneg (ind_nonneg _) (u0 _ _)) (ν.ex_nonneg _ fun _ => mul_nonneg (ind_nonneg _) (v0 _ _))

end TwoSides

variable [Group H] [Fintype H] {a r : ι → G} {l b : ι → H}

/-- The transcript, evaluated from both ends. -/
theorem middleRatio_eq :
    middleRatio a l r b = (nextWords a l).ex fun X => (nextWords b r).ex fun Y => fit r Y X * fit l X Y := by
  have join X Y : transcriptProb (randomRound H G ≫ randomRound G H) (fun i => (l i, X i)) (fun i => (Y i, r i)) =
      (nextWords r Y).mass X * (nextWords l X).mass Y := by
    rw [transcriptProb_last_round, Law.mass_def, Law.mass_def, ← Law.pr_prod_and, Law.pr_prod]
    refine Law.ex_congr _ fun X' => (unif (G → H)).pr_congr (E := fun f => ∀ i, (X i, l i * f (X i)) = (X' i, Y i))
      (F := fun f => X' = X ∧ (fun i => l i * f (X i)) = Y) fun f => ?_
    simp only [Prod.mk.injEq, forall_and, funext_iff, eq_comm]
  rw [middleRatio, show Ψ₄ G H = randomRound G H ≫ (randomRound H G ≫ randomRound G H ≫ randomRound H G) from rfl,
    transcriptProb_first_round, ← Law.ex_const_mul]
  refine Law.ex_congr _ fun X => ?_
  rw [transcriptProb_last_round, ← Law.ex_const_mul]
  refine Law.ex_congr _ fun Y => ?_
  have : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  have : (0 : ℝ) < Fintype.card H := Nat.cast_pos.2 Fintype.card_pos
  rw [join, mass_nextWords, mass_nextWords, mul_pow]
  field_simp

/-- **Reduction to collision patterns.** The transcript falls short by no more than the equations take from the two
patterns. -/
theorem one_sub_middleRatio_le {ε : (ι → H) → ℝ} {ε' : (ι → G) → ℝ}
    (left : ∀ Y, LosesAtMost (nextWords a l) pattern (fit r Y) (ε Y))
    (right : ∀ X, LosesAtMost (nextWords b r) pattern (fit l X) (ε' X)) :
    1 - middleRatio a l r b ≤ (nextWords b r).ex ε + (nextWords a l).ex ε' := by
  have : Finite (Setoid ι) := .of_injective (fun p : Setoid ι => ⇑p) fun _ _ => Setoid.eq_iff_rel_eq.2
  have := Fintype.ofFinite (Setoid ι)
  simpa only [middleRatio_eq, fit_pattern] using
    losses_add (α := pattern) (β := pattern) (fun p => fit_nonneg r (Quotient.mk p)) (fun p => fit_nonneg l (Quotient.mk p))
      (fun Y => fit_pattern r Y ▸ left Y) fun X => fit_pattern l X ▸ right X

end LubyRackoffSix
