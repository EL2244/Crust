import GowersFour.FreimanRuzsa.Exact
import GowersFour.LinearityTest
/-!
# Freiman–Ruzsa in the rank metric (Theorem 2.1)

The map `φ` is additive only rarely, and then only roughly. Applying its matrices to a vector `y` makes rough equations
exact, and Freiman–Ruzsa gives a matrix `N y` with `φ a y = N y a + constant` for many `a`. The map `y ↦ N y` is
additive roughly, but throughout a subspace. The linearity test replaces it by a linear map, and we exchange the
variables back.

We leave entropy behind as soon as the `N y` have been found, so the independent copy of `V` in Step 3 is not needed.
-/

noncomputable section

open Law Module Real

namespace GowersFour

variable {p : ℕ} [Fact p.Prime] {G X W : Type} [AddCommGroup G] [Module (ZMod p) G] [Fintype G]
  [AddCommGroup X] [Module (ZMod p) X] [Fintype X] [AddCommGroup W] [Module (ZMod p) W] [Finite W]

/-- The bounds (6.1). Draw a pair `(a, b)` and then a vector `y`, each of almost full entropy. Then `a` keeps almost all
of its entropy after `y` and the reference `a + b` have been revealed. -/
theorem entropy_retained (ν : Law (G × G)) (next : G × G → Law X) {r t : ℝ}
    (full : (finrank (ZMod p) (G × G) - r) * logb 2 p ≤ ν.entropy)
    (full' : ∀ q ∈ ν.support, (finrank (ZMod p) X - t) * logb 2 p ≤ (next q).entropy) :
    let μ := ν.bind fun q => (next q).map (q, ·)
    (2 * finrank (ZMod p) G - r - t) * logb 2 p ≤ μ.condEntropy (·.1) (·.2) ∧
      (finrank (ZMod p) G - r - t) * logb 2 p ≤ μ.condEntropy (·.1.1) fun w => (w.1.1 + w.1.2, w.2) := by
  intro μ
  have total : μ.entropy = _ := entropy_bind_pair ν next
  have all : μ.entropy ≤ _ := μ.entropy_map_mono (fun w => w) fun w => (w.1.1, w.1.1 + w.1.2, w.2)
  have revealed := entropy_le_finrank p (μ.map fun w => (w.1.1 + w.1.2, w.2))
  rw [finrank_prod, Nat.cast_add] at full revealed
  simp only [condEntropy, Prod.mk.eta, Law.map_id]
  constructor <;> linarith [ν.const_le_ex_support full', entropy_le_finrank p (μ.map (·.2))]

/-- **Rare becomes rough** (Step 2). Let `(a, b)` be a random pair with a subspace `V` of its own, and let `y` be
uniform on `V`. If the residual `φ a y - N y a` has small entropy, then so does the sum of the three residuals at `y`,
`y'` and `y + y'`. In that sum `φ` cancels, and what is left is the discrepancy of `N` applied to `a`. So the
discrepancy has small rank. -/
theorem fits_nearly_additive (φ : G → X →ₗ[ZMod p] W) (N : G → X → G →ₗ[ZMod p] W) (ν : Law (G × G))
    (V : G × G → Submodule (ZMod p) X) {r : ℝ} (full : (finrank (ZMod p) (G × G) - r) * logb 2 p ≤ ν.entropy)
    (big : ∀ q ∈ ν.support, codim (V q) ≤ r) :
    (ν.ex fun q => (uniformOn (V q)).ex fun y => (uniformOn (V q)).ex fun y' =>
        rank (N (q.1 + q.2) y + N (q.1 + q.2) y' - N (q.1 + q.2) (y + y'))) * logb 2 p ≤
      3 * r * logb 2 p + 3 * (ν.bind fun q => (uniformOn (V q)).map (q, ·)).condEntropy
        (fun w => φ w.1.1 w.2 - N (w.1.1 + w.1.2) w.2 w.1.1) fun w => (w.1.1 + w.1.2, w.2) := by
  let U (q : G × G) := uniformOn (V q)
  let μ := ν.bind fun q => ((U q).prod (U q)).map (q, ·)
  let Z (w : (G × G) × X × X) := (w.1.1 + w.1.2, w.2)
  let D (z : G × X × X) := N z.1 z.2.1 + N z.1 z.2.2 - N z.1 (z.2.1 + z.2.2)
  let residual (y : X × X → X) (w : (G × G) × X × X) := φ w.1.1 (y w.2) - N (w.1.1 + w.1.2) (y w.2) w.1.1
  generalize hε : Law.condEntropy _ _ _ = ε
  have small (y : X × X → X) (uniform : ∀ q, ((U q).prod (U q)).map y = U q) : μ.condEntropy (residual y) Z ≤ ε := by
    refine (μ.condEntropy_le_given_comp _ Z fun z => (z.1, y z.2)).trans_eq ?_
    rw [← hε, show (ν.bind fun q => (uniformOn (V q)).map (q, ·)) = μ.map fun w => (w.1, y w.2) from
      Law.bind_congr _ fun q => congrArg (Law.map · (q, ·)) (uniform q).symm, condEntropy_map]
  have first := small Prod.fst fun _ => prod_map_fst _ _
  have second := small Prod.snd fun _ => prod_map_snd _ _
  have third := small (fun y => y.1 + y.2) fun q => ext' fun ψ =>
    (ex_congr (unif (V q)) fun y => ex_unif_comp (law_add_left y) fun y' => ψ y'.1).trans (ex_const _ _)
  have combined := μ.condEntropy_comp_le
    (fun w => (residual (fun y => y.1 + y.2) w, residual Prod.fst w, residual Prod.snd w)) Z fun t => t.1 - t.2.1 - t.2.2
  have cancel (w) : residual (fun y => y.1 + y.2) w - residual Prod.fst w - residual Prod.snd w = D (Z w) w.1.1 := by
    simp only [residual, D, Z, map_add, LinearMap.sub_apply, LinearMap.add_apply]
    abel
  simp only [cancel] at combined
  obtain ⟨-, (retained : _ ≤ μ.condEntropy (·.1.1) Z)⟩ :=
      entropy_retained ν (fun q => (U q).prod (U q)) (t := 2 * r) full fun q hq => by
    rw [entropy_prod, entropy_uniformOn, finrank_prod, Nat.cast_add]
    linarith [mul_le_mul_of_nonneg_right (show finrank (ZMod p) X - dim (V q) ≤ r from big q hq)
      (logb_prime_pos (p := p)).le]
  refine (mul_le_mul_of_nonneg_right (μ.ex_mono fun w => rank_le_misfit (D (Z w))) logb_prime_pos.le).trans ?_
  linarith [ex_misfit_le (p := p) (A := Set.univ) μ (·.1.1) Z (fun z => D z) fun _ _ => trivial,
    μ.condEntropy_pair_le (residual fun y => y.1 + y.2) (fun w => (residual Prod.fst w, residual Prod.snd w)) Z,
    μ.condEntropy_pair_le (residual Prod.fst) (residual Prod.snd) Z]

/-- **The exchange of variables** (Section 2.3). On the kernel `V` of a well-chosen discrepancy there are matrices `N y`
that fit `a ↦ φ a y`, and that are additive in `y` up to small rank on average over all of `V`. -/
theorem exchange {A : Set G} {φ : G → X →ₗ[ZMod p] W} {r : ℝ} (h : Large p r (pairRate A φ (rank · ≤ r))) :
    ∃ (V : Submodule (ZMod p) X) (N : X → G →ₗ[ZMod p] W), codim V ≤ r ∧
      ((uniformOn V).ex fun y => misfit p A fun a => φ a y - N y a) +
        ((uniformOn V).ex fun y => (uniformOn V).ex fun y' => rank (N y + N y' - N (y + y'))) ≤
          (48 * martonConstant p + 5) * r := by
  obtain ⟨ν, good, full⟩ := h.exists_law
  let V (q : G × G) := LinearMap.ker (φ q.1 + φ q.2 - φ (q.1 + q.2))
  have big (q) (hq : q ∈ ν.support) : codim (V q) ≤ r := (codim_ker _).trans_le (good q hq).2
  let μ := ν.bind fun q => (uniformOn (V q)).map (q, ·)
  have support (w) (hw : w ∈ μ.support) : w.1.1 ∈ A ∧ w.2 ∈ V w.1 := by
    obtain ⟨q, hq, hw⟩ := mem_support_bind.1 hw
    obtain ⟨y, hy, rfl⟩ := mem_support_map.1 hw
    exact ⟨(good q hq).1, mem_support_uniformOn.1 hy⟩
  obtain ⟨pair, point⟩ := entropy_retained ν (fun q => uniformOn (V q)) (t := r) full fun q hq => by
    rw [entropy_uniformOn]
    exact mul_le_mul_of_nonneg_right (sub_le_comm.1 (big q hq)) logb_prime_pos.le
  -- Rough becomes rare: for `y` in the kernel, the equation is exact.
  obtain ⟨N, fit⟩ := exists_fits (p := p) μ (·.1.1) (·.1.2) (·.2) (fun y a => φ a y) fun w hw =>
    sub_eq_zero.1 (support w hw).2
  have fits := ex_misfit_le (p := p) μ (·.1.1) (fun w => (w.1.1 + w.1.2, w.2)) (fun z a => φ a z.2 - N z.1 z.2 a)
    fun w hw => (support w hw).1
  have additive := fits_nearly_additive φ N ν V full big
  obtain ⟨q, hq, typical⟩ := ν.exists_mem_le_ex fun q =>
    ((uniformOn (V q)).ex fun y => misfit p A fun a => φ a y - N (q.1 + q.2) y a) + (uniformOn (V q)).ex fun y =>
      (uniformOn (V q)).ex fun y' => rank (N (q.1 + q.2) y + N (q.1 + q.2) y' - N (q.1 + q.2) (y + y'))
  refine ⟨V q, N (q.1 + q.2), big q hq, typical.trans (le_of_mul_le_mul_right ?_ (logb_prime_pos (p := p)))⟩
  simp only [μ, ex_bind, ex_map, Prod.mk.eta] at fits fit
  rw [ex_add]
  linarith [mul_le_mul_of_nonneg_left pair (martonConstant_nonneg p)]

/-- The constant of Theorem 2.1. -/
def rankConstant (p : ℕ) : ℝ := 2 * 10 ^ 7 * (48 * martonConstant p + 5) + 2

theorem rankConstant_nonneg (p : ℕ) : 0 ≤ rankConstant p := by unfold rankConstant; linarith [martonConstant_nonneg p]

/-- **Theorem 2.1.** A map that respects a fraction `p ^ (-r)` of the additive quadruples up to rank `r` is within rank
`O(r)` of an affine map on a fraction `p ^ (-O(r))` of the points. -/
theorem rank_freiman_ruzsa {A : Set G} {φ : G → X →ₗ[ZMod p] W} {r : ℝ} (hr : 1 ≤ r)
    (h : Large p r (quadrupleRate A φ (rank · ≤ r))) : ∃ (L : G →ₗ[ZMod p] X →ₗ[ZMod p] W) (M : X →ₗ[ZMod p] W),
      Large p (rankConstant p * r) Pr[a, a ∈ A ∧ rank (φ a - (L a + M)) ≤ rankConstant p * r] := by
  refine fit_of_pairs (Near := (rank · ≤ rankConstant p * r)) h fun A φ h => ?_
  have hA : A.Nonempty := ⟨_, (exists_of_pr_pos _ h.pos).choose_spec.1⟩
  obtain ⟨V, N, big, small⟩ := exchange h
  have := Fintype.ofFinite V
  obtain ⟨Λ₀, test⟩ := linearity_test_hom fun y : V => N y
  simp only [← ex_unif_eq_expect] at test
  obtain ⟨Λ, rfl⟩ := Λ₀.exists_extend
  have close : ((uniformOn V).ex fun y => rank (N y - Λ y)) ≤
      10 ^ 7 * (uniformOn V).ex fun y => (uniformOn V).ex fun y' => rank (N y + N y' - N (y + y')) := test
  have refit := (uniformOn V).ex_mono fun y => misfit_add_le hA (fun a => φ a y - N y a) (N y - Λ y)
  simp only [LinearMap.sub_apply, sub_add_sub_cancel, ex_add] at refit
  obtain ⟨M, near⟩ := exists_near_constant hA (fun a => φ a - Λ.flip a) V (t := rankConstant p * r - 1) <| by
    simp only [LinearMap.sub_apply, LinearMap.flip_apply, rankConstant]
    linarith [(uniformOn V).ex_nonneg _ fun y => misfit_nonneg (p := p) A fun a => φ a y - N y a]
  exact ⟨Λ.flip, M, by rwa [sub_add_cancel] at near⟩

end GowersFour
