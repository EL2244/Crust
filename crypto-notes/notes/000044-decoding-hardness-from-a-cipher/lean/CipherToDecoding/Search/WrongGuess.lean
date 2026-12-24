import CipherToDecoding.Search.Trial

/-!
# A wrong bit fails

Step 5 of Proposition 9.2. Add a selection `ζ` of the far rows of the last matrix to its row `j`. A trial mixes these
rows at random anyway, so the predictor is shown the same matrix, and the same pairs except where the far positions are
misread. That almost never happens in training. In a test pair of depth `d` it happens at the first `d + 1` far
positions, which exchanges the two ciphertexts if `ζ` selects an odd number of them. So among the `2 ^ (4 ℓ)` last
matrices that differ in this way, at most one has a clearly positive statistic at every depth.
-/

noncomputable section
namespace CipherToDecoding.Search
open Complexity Finset Matrix

/-- An event that holds for at most one of the translates `g z * L` of each `L` is rare. -/
theorem pr_le_of_one_translate {G Z : Type} [Group G] [Finite G] [Fintype Z] [Nonempty Z] (g : Z → G) {A : G → Prop}
    (h : ∀ L z z', A (g z * L) → A (g z' * L) → z' = z) : (unif G).pr A ≤ 1 / Fintype.card Z := by
  have translates : (unif G).pr A = (unif G).ex fun L => (unif Z).pr fun z => A (g z * L) := by
    rw [← Law.pr_prod _ _ fun p : G × Z => A (g p.2 * p.1), Law.pr_prod']
    exact ((Law.ex_congr _ fun z => pr_unif_comp (law_mul_left (g z)) A).trans (Law.ex_const _ _)).symm
  refine translates.trans_le (Law.ex_le_const _ fun L => ?_)
  by_cases some : ∃ z, A (g z * L)
  · obtain ⟨z, hz⟩ := some
    exact (Law.pr_mono _ fun z' => h L z z' hz).trans (pr_unif_eq z).le
  · exact (Law.pr_eq_zero _ (not_exists.1 some)).trans_le (by positivity)

variable {E : Cipher} {q : ℕ}

namespace Site
variable (σ : Site E) (ζ ζ' : Fin (4 * σ.ℓ) → F2)

/-- The sum of the far bits that `ζ` selects. -/
def farSum (u : Block E.n) : F2 := ∑ i, ζ i * u (σ.far i)

/-- The matrix that adds this sum to the position `j`. -/
def flips : Square E := .of fun a b => ∑ i : Fin (4 * σ.ℓ), if a = σ.j ∧ b = σ.far i then ζ i else 0

theorem farSum_add (u v : Block E.n) : σ.farSum ζ (u + v) = σ.farSum ζ u + σ.farSum ζ v := by
  simp only [farSum, Pi.add_apply, mul_add, sum_add_distrib]

theorem flips_add : σ.flips (ζ + ζ') = σ.flips ζ + σ.flips ζ' := by
  ext a b
  simp only [flips, of_apply, Matrix.add_apply, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by split_ifs <;> simp

theorem mix_flips_mulVec (u : Block E.n) : σ.mix (σ.flips ζ) *ᵥ u = Pi.single σ.j (σ.farSum ζ u) := by
  have : σ.mix (σ.flips ζ) = σ.flips ζ := by
    ext a b
    rw [mix, of_apply]
    split_ifs with h
    · rfl
    · rw [flips, of_apply, sum_eq_zero]
      exact fun i _ => ite_eq_right fun e => h (.inr ⟨e.1, i, i.2, e.2⟩)
  rw [this]
  funext a
  simp only [mulVec, dotProduct, flips, of_apply, sum_mul]
  rw [sum_comm]
  by_cases h : a = σ.j <;> simp [h, farSum]

variable {k κ u : Block E.n}

/-- Where the bits around `j` are read right, so is a flip of the bit `j`. -/
theorem reread_add_single (right : AgreeOn (reread k κ u) u σ.j (-1) (14 * σ.ℓ + 2)) (t : F2) :
    reread k κ (u + Pi.single σ.j t) = reread k κ u + Pi.single σ.j t := by
  refine reread_eq (chi_add_congr (chi_reread k κ u) fun i hi => ?_)
  obtain rfl : i = σ.j := by_contra fun ne => hi (Pi.single_eq_of_ne ne _)
  simpa using right.neighbours (x := 0) (by omega) (by omega)

/-- Adding far rows to the last matrix and to the mixing changes the converted ciphertext only by the misread far
bits. -/
theorem convert_flips (right : AgreeOn (reread k κ u) u σ.j (-1) (14 * σ.ℓ + 2)) (c k' : Block E.n) (X : Square E)
    (b β : F2) :
    σ.convert c κ (X + σ.flips ζ) (b + σ.farSum ζ (k' + c) + β)
        (chi (u + Pi.single σ.j (σ.farSum ζ (u + k'))) + k) =
      σ.convert c κ X (b + (β + σ.farSum ζ (u + reread k κ u))) (chi u + k) := by
  change chi (reread k κ _ + σ.shift _ _ _ (reread k κ _)) + κ = chi (reread k κ u + σ.shift _ _ _ (reread k κ u)) + κ
  rw [σ.reread_add_single right]
  generalize reread k κ u = v
  rw [shift, shift, add_right_comm v _ c, mulVec_add _ (v + c), mix_mulVec_single, mix_add, add_mulVec,
    mix_flips_mulVec]
  congr 2
  funext a
  by_cases h : a = σ.j
  · simp only [h, Pi.add_apply, Pi.single_eq_same, farSum_add, Pi.zero_apply]
    linear_combination CharTwo.add_self_eq_zero (σ.farSum ζ k' + σ.farSum ζ c)
  · simp [h]

end Site

namespace Target
variable (T : Target E q) (σ : Site E) (c : Block E.n) {κ : Block E.n}
  (known : AgreeOn κ T.k σ.j (-1) (29 * σ.ℓ)) (below : AgreeOn κ T.k σ.p (-11 * σ.ℓ) 0)

include below in
/-- An error rarely travels as far as the far positions. -/
theorem pr_farSum_ne (ζ : Fin (4 * σ.ℓ) → F2) :
    ((unif _).pr fun u => σ.farSum ζ (u + reread T.k κ u) ≠ 0) ≤ 2 * (1 / 2 ^ σ.ℓ) := by
  have := σ.fits
  rw [mul_one_div]
  refine le_trans (Law.pr_mono _ fun u => mt fun right => sum_eq_zero fun i _ => ?_)
    (pr_not_agreeOn (hi := -2 * σ.ℓ) (below.mono le_rfl (by omega)) (by omega))
  have := i.2
  rw [Pi.add_apply, Site.far, right _ (by omega) (by omega), CharTwo.add_self_eq_zero, mul_zero]

include known below

/-- Add the far rows that `ζ` selects to the last matrix, and change the coins of a trial to match. If the selected test
pairs are nearly always misread by `flip` on these rows, then the result is multiplied by about `(-1) ^ flip`. -/
theorem trial_flips (ζ : Fin (4 * σ.ℓ) → F2) (L : GL (ZMod E.n) F2) (X : Square E) (b flip : F2) {S : Finset (ZMod E.n)}
    (hS : S ⊆ σ.scrambled) {v : Block E.n}
    (rare : ((unif _).pr fun u => Shows S v (reread T.k κ u) ∧ σ.farSum ζ (u + reread T.k κ u) ≠ flip) ≤
      2 * (1 / 2 ^ σ.ℓ * (1 / 2 ^ S.card))) :
    |T.trial σ c κ (σ.mixer (σ.flips ζ) * L) (X + σ.flips ζ) (b + σ.farSum ζ (T.k' + c)) S v -
      bitSign flip * T.trial σ c κ L X b S v| ≤ 8 * (q + 1) * (1 / 2 ^ σ.ℓ) * (1 / 2 ^ S.card) := by
  let right (u : Block E.n) := AgreeOn (reread T.k κ u) u σ.j (-1) (14 * σ.ℓ + 2)
  have moved (P) : T.rounds (σ.mixer (σ.flips ζ) * L) P = _ := (T.rounds_mixer σ L _ P).trans
    (congrArg _ (σ.mix_flips_mulVec ζ _))
  rw [trial, trial, σ.mixer_add, mul_assoc (σ.mixer X), σ.mixer_mul_mixer_mul]
  refine (Predictor.correlation_close _ flip (ε₁ := 4 * (1 / 2 ^ σ.ℓ)) (ε₂ := 4 * (1 / 2 ^ σ.ℓ * (1 / 2 ^ S.card)))
    (fun P => right (T.rounds L P) ∧
      (Shows S v (reread T.k κ (T.rounds L P)) → σ.farSum ζ (T.rounds L P + reread T.k κ (T.rounds L P)) = flip))
    ?_ ?_ ?_).trans_eq (by rw [pr_selected]; ring)
  -- a training pair is rarely misread, either near `j` or at the far positions
  · have near := σ.pr_misread_near_j known (empty_subset _)
    have far := T.pr_farSum_ne σ below ζ
    rw [← T.pr_rounds L] at near far
    refine ((Law.pr_le_add _ fun P differ => ?_).trans (add_le_add near far)).trans_eq (by simp; ring)
    refine not_and_or.1 fun h => differ ?_
    rw [moved, σ.convert_flips ζ h.1, h.2, add_zero 0]
  -- a test pair is rarely bad
  · have near := σ.pr_misread_near_j known hS
    rw [← T.pr_rounds L] at near rare
    refine ((Law.pr_le_add _ fun P bad => ?_).trans (add_le_add near rare)).trans_eq (by ring)
    exact (not_and_or.1 bad).imp_right Classical.not_imp.1
  -- a good test pair keeps its depth, and its two ciphertexts are exchanged if `flip = 1`
  · rintro P ⟨near, far⟩
    rw [moved, σ.reread_add_single near]
    have same (t : F2) (w : Block E.n) : Shows S v (w + Pi.single σ.j t) ↔ Shows S v w := forall₂_congr fun a ha => by
      rw [Pi.add_apply, Pi.single_eq_of_ne (show a ≠ σ.j from fun e => σ.j_notMem_scrambled (e ▸ hS ha)), add_zero]
    exact ⟨same _ _, fun selected β => by rw [σ.convert_flips ζ near, far ((same _ _).1 selected)]⟩

variable (wrong : κ σ.p ≠ T.k σ.p)
include wrong

/-- The statistic changes its sign at the depth of the first far position that `ζ` selects. -/
theorem exists_statistic_flips {ζ : Fin (4 * σ.ℓ) → F2} (nonzero : ζ ≠ 0) (L : GL (ZMod E.n) F2) : ∃ d < 4 * σ.ℓ,
    T.statistic σ c κ (σ.mixer (σ.flips ζ) * L) d + T.statistic σ c κ L d ≤ 16 * (q + 1) * (1 / 2 ^ σ.ℓ) * σ.share := by
  obtain ⟨d, hd, first⟩ := exists_minimal_of_wellFoundedLT (ζ · ≠ 0) (Function.ne_iff.1 nonzero)
  have odd (u) (depth : Shows σ.scrambled (σ.pattern d) (reread T.k κ u)) : σ.farSum ζ (u + reread T.k κ u) = 1 := by
    simp only [Site.farSum, Pi.add_apply, fun i : Fin _ => σ.error_at_far below wrong d.2 i.2 depth]
    refine (sum_eq_single d (fun i _ ne => ?_) (by simp)).trans (by simp [F2.eq_one_of_ne_zero hd])
    by_cases h : ζ i = 0
    · rw [h, zero_mul]
    · have : i ≤ d → d ≤ i := first h
      rw [ite_eq_right (by omega), mul_zero]
  refine ⟨d, d.2, ?_⟩
  rw [statistic, ← ex_unif_comp (law_add_right (σ.flips ζ, σ.farSum ζ (T.k' + c))), statistic, ← Law.ex_add]
  refine Law.ex_le_const _ fun θ => ?_
  have all := T.trial_flips σ c known below ζ L θ.1 θ.2 0 (empty_subset _) (v := 0)
    ((Law.pr_mono _ fun _ => And.right).trans (by simpa using T.pr_farSum_ne σ below ζ))
  have deep := T.trial_flips σ c known below ζ L θ.1 θ.2 1 subset_rfl (v := σ.pattern d)
    ((Law.pr_eq_zero _ fun u h => h.2 (odd u h.1)).trans_le (by positivity))
  simp only [bitSign_zero, one_mul, card_empty, pow_zero, div_one, mul_one] at all
  rw [bitSign_one, neg_one_mul, ← Site.share] at deep
  rw [← sub_neg_eq_add, ← mul_neg]
  refine (le_abs_self _).trans <| (abs_mul_sub_mul_le (π := σ.share) ((T.abs_trial_le ..).trans (by simp))
    ((abs_neg _).trans_le (T.abs_trial_le ..))).trans ?_
  exact (add_le_add (mul_le_mul_of_nonneg_left all σ.share_pos.le) deep).trans_eq (by ring)

/-- **A guess with a wrong bit is unlikely to have a clearly positive statistic at every depth.** -/
theorem pr_wrong_guess_passes :
    ((unif (GL (ZMod E.n) F2)).pr fun L =>
      ∀ d < 4 * σ.ℓ, 8 * (q + 1) * (1 / 2 ^ σ.ℓ) * σ.share < T.statistic σ c κ L d) ≤ 1 / 2 ^ (4 * σ.ℓ) := by
  refine le_trans (pr_le_of_one_translate (fun ζ => σ.mixer (σ.flips ζ)) fun L ζ ζ' passes passes' => ?_) (by simp)
  by_contra ne
  obtain ⟨d, hd, opposite⟩ := T.exists_statistic_flips σ c known below wrong (sub_ne_zero.2 ne)
    (σ.mixer (σ.flips ζ) * L)
  have moved : σ.mixer (σ.flips (ζ' - ζ)) * (σ.mixer (σ.flips ζ) * L) = σ.mixer (σ.flips ζ') * L := by
    rw [← mul_assoc, ← σ.mixer_add, ← σ.flips_add, sub_add_cancel]
  refine absurd (add_lt_add ((passes' d hd).trans_eq (congrArg (T.statistic σ c κ · d) moved.symm)) (passes d hd))
    (not_lt.2 (opposite.trans_eq ?_))
  ring

end Target

end CipherToDecoding.Search
