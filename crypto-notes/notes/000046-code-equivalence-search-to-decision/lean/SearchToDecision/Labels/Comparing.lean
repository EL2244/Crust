import SearchToDecision.Labels.Solver
import SearchToDecision.Labels.Labeling
import SearchToDecision.Labels.Guessing

/-!
# Comparing labels gives a shortlist

The circuit guesses the secret on the marked columns, and estimates the differences between the labels in the two codes. A
column is a candidate for another if some multiples of them have nearly the same labels. True partners have exactly the same
labels, and by the triangle inequality the partners of two rivals are close.
-/

noncomputable section
namespace SearchToDecision
open Complexity Filter Matrix
open Fintype (card)

section
variable {F ρ ι τ : Type} [Field F] [Fintype F] [DecidableEq F] [Bits F] [Fintype ρ] [DecidableEq ρ] [Fintype ι] [DecidableEq ι]
  [Nonempty ι] [Fintype τ] {M : Machine F} {ℓ : τ → ι → Fˣ → Matrix ρ ι F → ℝ} {B : Finset ι} {s θ δ : ℝ}

/-- Half the difference between a label of the column `i` of the first code and that of `c` times the column `j` of the second,
after the guess `h` has been applied to the second. -/
def labelGap (ℓ : τ → ι → Fˣ → Matrix ρ ι F → ℝ) (h : MonomialMap F ι) : ι × ι × Fˣ × τ → Matrix ρ ι F × Matrix ρ ι F → ℝ :=
  fun (i, j, c, t) x => (ℓ t i 1 x.1 - ℓ t (h.perm.symm j) c (x.2 * h.matrix)) / 2

/-- The candidates, given which differences are large. -/
def candidatesOf (far : ι × ι × Fˣ × τ → Bool) (i j : ι) : Bool := ∃ c, ∀ t, ¬far (i, j, c, t)

/-- If the guess and all the comparisons are right, the candidates form a shortlist. -/
theorem isShortlist_candidatesOf (hℓ : ∀ t, M.Labeling (ℓ t) B s) {Y : Matrix ρ ι F}
    (rare : ℙ[x : ι × ι, CloseLabels ℓ θ Y x.1 x.2] ≤ δ) {g h : MonomialMap F ι} (undone : g * h ∈ MonomialMap.fixing F B)
    {S S' : Matrix ρ ρ F} (unit : IsUnit S) (unit' : IsUnit S') {far : ι × ι × Fˣ × τ → Bool}
    (right : ∀ z, (labelGap ℓ h z (S * Y, S' * Y * g.matrix) ^ 2 ≤ θ / 32 - θ / 32 → far z = false) ∧
      (θ / 32 + θ / 32 ≤ labelGap ℓ h z (S * Y, S' * Y * g.matrix) ^ 2 → far z = true)) :
    IsShortlist δ g.perm (candidatesOf far) := by
  obtain ⟨γ, gap⟩ : ∃ γ : ι → Fˣ, ∀ i j c t,
      labelGap ℓ h (i, j, c, t) (S * Y, S' * Y * g.matrix) = (ℓ t i 1 Y - ℓ t (g.perm j) (γ j * c) Y) / 2 := by
    refine ⟨fun j => (g * h).scalar (h.perm.symm j), fun i j c t => ?_⟩
    simp only [labelGap]
    rw [MonomialMap.mul_matrix_mul, (hℓ t).transported _ undone, (hℓ t).rows _ _ S Y unit, (hℓ t).rows _ _ S' Y unit',
      MonomialMap.mul_perm, Equiv.Perm.mul_apply, Equiv.apply_symm_apply]
  have near {i j c t} (passed : ¬far (i, j, c, t)) := lt_of_not_ge (mt (right (i, j, c, t)).2 passed)
  have triangle {x a b : ℝ} (ha : ((x - a) / 2) ^ 2 < θ / 32 + θ / 32) (hb : ((x - b) / 2) ^ 2 < θ / 32 + θ / 32) :
      (a - b) ^ 2 < θ := by linarith only [ha, hb, sq_nonneg (2 * x - a - b)]
  refine .of_relation _ rare (fun j => decide_eq_true ⟨(γ j)⁻¹, fun t => ?_⟩) fun i j j' first second => ?_
  · exact Bool.ne_true_of_eq_false ((right _).1 (by simp [gap]))
  · obtain ⟨c, first⟩ := of_decide_eq_true first
    obtain ⟨c', second⟩ := of_decide_eq_true second
    exact ⟨γ j * c, γ j' * c', fun t => triangle (gap i j c t ▸ near (first t)) (gap i j' c' t ▸ near (second t))⟩

/-- Labels that tell most pairs of columns apart give shortlists. -/
theorem shortlists_of_labels [M.Fits ρ] [M.Fits ι] [M.Fits τ] [M.Fits Fˣ] (hℓ : ∀ t, M.Labeling (ℓ t) B s) (hs : 1 ≤ s)
    (θ_pos : 0 < θ) (θ_le : θ ≤ 1) (δ_pos : 0 < δ) (rare : 𝔼 x : ι × ι, ℙ[Y, CloseLabels ℓ θ Y x.1 x.2] ≤ δ / 2) :
    M.Shortlists ρ ι δ (300 * card (ι × ι × Fˣ × τ) ^ 2 / (θ / 32) ^ 2 * (7 * s) + 1)
      (1 / 2 / (card F * card ι : ℝ) ^ B.card) := by
  have input : M.Computes (fun x : Matrix ρ ι F × Matrix ρ ι F => x) 0 := .id
  have estimates (h : MonomialMap F ι) (z) : M.Estimates (fun x => labelGap ℓ h z x ^ 2) (7 * s) := by
    obtain ⟨i, j, c, t⟩ := z
    have gap := ((((hℓ t).estimates i 1).comp input.fst).mono (t := s + 1 + 0) (by linarith)).half_sub
      ((((hℓ t).estimates (h.perm.symm j) c).mul_right h.matrix).comp input.snd)
    exact ((gap.mul gap).mono (by linarith)).congr fun x => sq _
  choose κ samples right using fun h =>
    Machine.Estimates.compare_all (δ := θ / 32) (estimates h) (by linarith) (fun _ => θ / 32) (by linarith) (by linarith)
  have bits : M.Poly (fun x : (Matrix ρ ι F × Matrix ρ ι F) × (ι × ι × Fˣ × τ → Bool) => x.2) 0 := Machine.Poly.id.snd
  have table := Machine.Poly.pi fun i => Machine.Poly.pi fun j =>
    (Machine.Decides.any fun c => Machine.Decides.all fun t => (bits.apply (i, j, c, t)).isTrue.not).poly
  refine ⟨_, .mix (unif (MonomialMap F ι)) fun h => (samples h).map (fun _ => candidatesOf) table.computes, ?_⟩
  have markov : ℙ[Y, ¬ℙ[x : ι × ι, CloseLabels ℓ θ Y x.1 x.2] ≤ δ] ≤ 1 / 2 := by
    have swap : 𝔼 Y, ℙ[x : ι × ι, CloseLabels ℓ θ Y x.1 x.2] = 𝔼 x : ι × ι, ℙ[Y, CloseLabels ℓ θ Y x.1 x.2] := Law.ex_comm ..
    simp only [not_le]
    exact (Law.pr_gt_le _ (fun _ => Law.pr_nonneg _ _) δ_pos).trans ((div_le_iff₀ δ_pos).2 (by linarith only [swap, rare]))
  rw [Law.pr_not] at markov
  refine le_trans (b := ℙ[Y, ℙ[x : ι × ι, CloseLabels ℓ θ Y x.1 x.2] ≤ δ]) (by linarith only [markov])
    (Law.pr_mono _ fun Y few g S S' unit unit' => ?_)
  simp only [Law.pr_bind, Law.pr_map]
  exact le_mean_of_guess B g⁻¹ (by norm_num) (fun _ => Law.pr_nonneg _ _) fun h fixes => (right (g⁻¹ * h) _).trans <|
    Law.pr_mono _ fun far => isShortlist_candidatesOf hℓ few (by rwa [mul_inv_cancel_left]) unit unit'

end

variable (F : Type) [Field F] [Fintype F] [Bits F] (A : ℕ)

/-- Unless there is a weak solver, any constant number of labelings leave a constant fraction of the pairs of columns close. -/
theorem labels_often_close : ∃ δ > 0, ∀ (τ : Type) [Fintype τ] (h a : ℕ), ∀ᶠ X in hard F A,
    ∀ (ℓ : τ → X.Col → Fˣ → X.Mat → ℝ) (B : Finset X.Col), (∀ t, X.Labeling (ℓ t) B X.s) → B.card ≤ h →
      δ < 𝔼 x : X.Col × X.Col, ℙ[Y, CloseLabels ℓ (1 / X.N ^ a) Y x.1 x.2] := by
  classical
  obtain ⟨δ, pos, none⟩ := no_shortlists F A
  refine ⟨δ / 2, half_pos pos, fun τ _ h a => ?_⟩
  let C : ℝ := 300 * 32 ^ 2 * 7 * card (Fˣ × τ) ^ 2
  filter_upwards [none (2 * a + 2 * h + 5), of_large (large_le_length F A (C + 1)), of_large (large_le_length F A (card F)),
    of_large (large_one_le_s F A), of_large (large_fits F A (card τ + card Fˣ))] with X none hC hq hs fits ℓ B hℓ few
  have := fits τ (by omega)
  have := fits Fˣ (by omega)
  have two : (2 : ℝ) ≤ X.N := two_le_card_field.trans hq
  have one : (1 : ℝ) ≤ X.N := one_le_two.trans two
  refine lt_of_not_ge fun rare => none ((shortlists_of_labels hℓ hs (by positivity)
    (div_le_one_of_le₀ (one_le_pow₀ one) (by positivity)) pos rare).mono ?_ ?_)
  · have large : (1 : ℝ) ≤ X.N ^ (2 * a + 4) * X.s := by bound
    calc 300 * card (X.Col × X.Col × Fˣ × τ) ^ 2 / (1 / X.N ^ a / 32) ^ 2 * (7 * X.s) + 1
        = C * (X.N ^ (2 * a + 4) * X.s) + 1 := by simp only [C, Fintype.card_prod, Nat.cast_mul]; field
      _ ≤ (C + 1) * (X.N ^ (2 * a + 4) * X.s) := by linarith only [large]
      _ ≤ X.N * (X.N ^ (2 * a + 4) * X.s) := by gcongr
      _ = X.N ^ (2 * a + 5) * X.s := by ring
      _ ≤ X.N ^ (2 * a + 2 * h + 5) * X.s := by gcongr _ ^ ?_ * _; omega
  · calc (1 / X.N ^ (2 * a + 2 * h + 5) : ℝ)
        ≤ 1 / X.N ^ (2 * B.card + 1) := by gcongr 1 / _ ^ ?_; omega
      _ = 1 / X.N / (X.N * X.N) ^ B.card := by ring
      _ ≤ 1 / 2 / (card F * X.N) ^ B.card := by gcongr

end SearchToDecision
