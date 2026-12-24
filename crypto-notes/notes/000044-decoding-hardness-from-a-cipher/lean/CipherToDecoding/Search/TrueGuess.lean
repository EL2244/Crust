import CipherToDecoding.Search.Trial
import CipherToDecoding.Search.Hashing

/-!
# The true guess passes

Steps 3 and 4 of Proposition 9.2. Under a guess that is right for some way above `p`, a trial shows true pairs for the
mixed matrix. The depth of a pair is read before the mixing, and the scrambling hides it from anyone who knows only the
mixed matrix. So the predictor does equally well at every depth, and the statistic is its squared correlation, averaged
over the mixings. The mixed matrix is as random as the first, so this average is rarely much below the squared
correlation for the true matrix.
-/

noncomputable section
namespace CipherToDecoding.Search
open Complexity Finset Matrix

variable {E : Cipher} {q : ℕ} {S : Finset (ZMod E.n)}

namespace Site
variable (σ : Site E) {c k k' κ u : Block E.n}

/-- If the block is read right near `j` and near `p`, the converted ciphertext is a true one. -/
theorem convert_eq (guessed : AgreeOn c k' σ.j 1 (14 * σ.ℓ + 2))
    (nearJ : AgreeOn (reread k κ u) u σ.j (-1) (14 * σ.ℓ + 2))
    (nearP : AgreeOn (reread k κ u) u σ.p (-11 * σ.ℓ) 3) (X : Square E) (b β : F2) :
    σ.convert c κ X (b + β) (chi u + k) =
      chi (u + σ.mix X *ᵥ (u + k') + Pi.single σ.j (b + (σ.mix X *ᵥ (k' + c)) σ.j + β)) + k := by
  have := σ.three_le
  have read : σ.shift c X (b + β) (reread k κ u) = σ.shift c X (b + β) u := by
    refine congrArg (· + _) (funext fun a => σ.mix_mulVec_congr X fun x h => congrArg (· + c x) ?_)
    rcases h with ⟨-, h⟩ | ⟨-, i, hi, rfl⟩
    · obtain ⟨y, rfl, hy⟩ := σ.of_mem_hashed h
      exact nearJ y (by omega) (by omega)
    · exact nearP _ (by omega) (by omega)
  have offset : σ.mix X *ᵥ (k' + c) = Pi.single σ.j ((σ.mix X *ᵥ (k' + c)) σ.j) := by
    funext a
    by_cases ha : a = σ.j
    · rw [ha, Pi.single_eq_same]
    refine (σ.mix_mulVec_eq_zero X fun x h => ?_).trans (Pi.single_eq_of_ne (M := fun _ => F2) ha _).symm
    obtain ⟨y, rfl, hy⟩ := σ.of_mem_hashed (h.resolve_right fun h => ha h.1).2
    rw [Pi.add_apply, guessed y hy.1 (by omega), CharTwo.add_self_eq_zero]
  change chi (reread k κ u + σ.shift c X (b + β) (reread k κ u)) + κ = _
  rw [read, chi_add_congr (chi_reread k κ u) fun a changed => ?_]
  · rw [shift, show u + c = u + k' + (k' + c) by rw [← add_assoc, add_add_cancel_right], mulVec_add _ (u + k')]
    simp only [Pi.single_add, ← offset]
    congr 2
    abel
  by_cases ha : a = σ.j
  · simpa [ha] using nearJ.neighbours (x := 0) (by omega) (by omega)
  obtain ⟨x, rfl, hx⟩ := σ.of_mem_scrambled (a := a) <| by_contra fun outside => changed <| by
    rw [shift, Pi.add_apply, Pi.single_eq_of_ne ha, add_zero]
    exact σ.mix_mulVec_eq_zero X fun _ h => (h.elim (outside ·.1) (ha ·.1)).elim
  exact nearP.neighbours (by omega) (by omega)

/-- Whether the chains above `p` are long is independent of the depth. -/
theorem pr_shows_not_blocks (hS : S ⊆ σ.scrambled) (v : Block E.n) :
    ((unif _).pr fun u => Shows S v u ∧ ¬Blocks (chi u) (σ.near 3) σ.ℓ) ≤ 2 * (1 / 2 ^ σ.ℓ * (1 / 2 ^ S.card)) := by
  have := σ.fits
  have := σ.three_le
  suffices ignores : ∀ u u' : Block E.n, (∀ a, a ∉ S → u a = u' a) →
      ¬Blocks (chi u) (σ.near 3) σ.ℓ → ¬Blocks (chi u') (σ.near 3) σ.ℓ by
    rw [pr_shows_and S v ignores]
    exact (div_le_div_of_nonneg_right (pr_not_blocks_chi _ (by omega)) (by positivity)).trans_eq (by ring)
  refine fun u u' same => mt fun blocks parity h => ?_
  obtain ⟨i, hi, one⟩ := blocks parity h
  have above (m : ℕ) (hm : m ≤ 2 * σ.ℓ + 2) : u (σ.near 3 + m) = u' (σ.near 3 + m) := same _ fun mem => by
    obtain ⟨x, e, hx⟩ := σ.of_mem_scrambled (hS mem)
    have := (σ.near_inj (x := 3 + m) (y := x) (by omega)).1 (by rw [← e]; simp only [near]; push_cast; ring)
    omega
  have next := above (2 * i + parity + 1) (by omega)
  have after := above (2 * i + parity + 2) (by omega)
  rw [Nat.cast_add (2 * i + parity), ← add_assoc] at next after
  rw [Nat.cast_one] at next
  rw [Nat.cast_ofNat] at after
  exact ⟨i, hi, by rw [chi, above _ (by omega), next, after]; exact one⟩

/-- The mixed matrix, and a random bit with any offset, are independent of the mixing. -/
theorem ex_mixed_le (f : Square E → F2 → GL (ZMod E.n) F2 → ℝ) (offset : Square E → F2) {p : ℝ}
    (h : ∀ L b, ((unif _).ex fun X => f X b L) ≤ p) :
    ((unif (GL (ZMod E.n) F2)).ex fun L =>
      (unif (Square E × F2)).ex fun θ => f θ.1 (θ.2 + offset θ.1) (σ.mixer θ.1 * L)) ≤ p := by
  have matrix (X b) := ex_unif_comp (law_mul_left (σ.mixer X)) fun L => f X b L
  have bit (X) := ex_unif_comp (law_add_right (offset X)) fun b => (unif _).ex fun L => f X b L
  rw [Law.ex_comm, ex_unif_pair]
  simp only [matrix, bit]
  rw [Law.ex_comm]
  exact Law.ex_le_const _ fun b => by rw [Law.ex_comm]; exact Law.ex_le_const _ fun L => h L b

/-- By Markov's inequality, a function of the last matrix is rarely much above its mean over the mixings. -/
theorem pr_mean_over_mixings_le {Ψ : GL (ZMod E.n) F2 → ℝ} (nonneg : ∀ L, 0 ≤ Ψ L) {ε η : ℝ} (hε : 0 < ε) (hη : 0 ≤ η) :
    ((unif _).pr fun L => ε ≤ Ψ L ∧ ((unif _).ex fun X => Ψ (σ.mixer X * L)) ≤ η) ≤ η / ε := by
  let mean (L : GL (ZMod E.n) F2) := (unif _).ex fun X => Ψ (σ.mixer X * L)
  let low (L : GL (ZMod E.n) F2) : ℝ := if mean L ≤ η then 1 else 0
  have invariant (Y L) : low (σ.mixer Y * L) = low L := by
    have : mean (σ.mixer Y * L) = mean L := by
      simpa only [mean, mixer_add, mul_assoc] using ex_unif_comp (law_add_right Y) fun X => Ψ (σ.mixer X * L)
    simp only [low, this]
  have average : ((unif _).ex fun L => Ψ L * low L) = (unif _).ex fun L => mean L * low L := by
    simp only [mean, ← Law.ex_mul_const]
    rw [Law.ex_comm]
    refine (Law.ex_const (unif (Square E)) _).symm.trans (Law.ex_congr _ fun Y => ?_)
    simpa only [invariant] using (ex_unif_comp (law_mul_left (σ.mixer Y)) fun L => Ψ L * low L).symm
  refine le_trans (Law.pr_mono _ fun L h => ?_) <| (Law.pr_ge_le _ (φ := fun L => Ψ L * low L)
    (fun L => mul_nonneg (nonneg L) (by simp only [low]; split_ifs <;> norm_num)) hε).trans ?_
  · rw [show low L = 1 from ite_eq_left h.2, mul_one]
    exact h.1
  · refine div_le_div_of_nonneg_right (average.trans_le (Law.ex_le_const _ fun L => ?_)) hε.le
    simp only [low]
    split_ifs <;> simpa

end Site

namespace Target
variable (T : Target E q) (σ : Site E) {c κ : Block E.n}

/-- **The scrambling hides the depth.** For a given mixed matrix `L`, the pairs that showed a pattern before the mixing
are a fair sample of all pairs. -/
theorem scrambling (hS : S ⊆ σ.scrambled) (v : Block E.n) (L : GL (ZMod E.n) F2) (b : F2) :
    ((unif _).ex fun X => |(T.ideal σ.j L b fun P => Shows S v (T.rounds (σ.mixer X * L) P)) -
      1 / 2 ^ S.card * T.ideal σ.j L b|) ≤ 1 / 2 ^ (7 * σ.ℓ) := by
  classical
  let gap := (T.predictor L).gap fun β => flipped (T.rounds L) T.k σ.j (b + β)
  let hash (P : Block E.n) : Block E.n := fun a => if a ∈ σ.hashed then (T.rounds L P + T.k') a else 0
  let g (P w : Block E.n) : ℝ := gap P * ((if Shows S v (T.rounds L P + w) then 1 else 0) - 1 / 2 ^ S.card)
  have low : (0 : ℝ) ≤ 1 / 2 ^ S.card := by positivity
  have high : (1 / 2 ^ S.card : ℝ) ≤ 1 := (pr_shows S v).ge.trans (Law.pr_le_one _ _)
  have square := ex_sq_hash_le (unif _) hash (g := g) (p := 1 / 2 ^ σ.hashed.card)
    (fun P w => (abs_mul _ _).trans_le <| mul_le_one₀ (Predictor.abs_gap_le _ _ _) (abs_nonneg _) <|
      abs_le.2 (by split_ifs <;> constructor <;> linarith))
    (fun P => by
      simp only [g]
      rw [Law.ex_const_mul, Law.ex_sub, ← Law.pr_eq, pr_unif_comp (law_add_left _) (Shows S v), pr_shows, Law.ex_const,
        sub_self, mul_zero])
    fun x => by
      rw [← pr_shows σ.hashed (x + T.k'), ← T.pr_rounds L (Shows _ _)]
      refine Law.pr_mono _ fun P e a (ha : a ∈ σ.hashed) => ?_
      simp only [← e, hash, Pi.add_apply, ha, ite_true, add_add_cancel_right]
  have difference (X) : (T.ideal σ.j L b fun P => Shows S v (T.rounds (σ.mixer X * L) P)) -
      1 / 2 ^ S.card * T.ideal σ.j L b = (unif _).ex fun P => g P (X *ᵥ hash P) := by
    rw [ideal, ideal, Predictor.correlation, Predictor.correlation, ← Law.ex_const_mul, ← Law.ex_sub]
    refine Law.ex_congr _ fun P => ?_
    have : Shows S v (T.rounds (σ.mixer X * L) P) ↔ Shows S v (T.rounds L P + X *ᵥ hash P) :=
      forall₂_congr fun a ha => by rw [rounds_mixer, Pi.add_apply, σ.mix_mulVec_scrambled X (hS ha)]; rfl
    by_cases h : Shows S v (T.rounds L P + X *ᵥ hash P) <;> simp only [g, gap, this, h, ite_true, ite_false] <;> ring
  simp only [difference]
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ((Law.ex_sq_le _ _).trans ?_)
  simp only [sq_abs]
  exact square.trans_eq (by rw [σ.card_hashed]; field_simp; ring)

/-- The correlation on the true pairs that a trial with the coins `θ` is meant to show. -/
def simulated (c : Block E.n) (L : GL (ZMod E.n) F2) (θ : Square E × F2) : ℝ :=
  T.ideal σ.j (σ.mixer θ.1 * L) (θ.2 + (σ.mix θ.1 *ᵥ (T.k' + c)) σ.j)

/-- Half of the time the random bit is the right one, and the last round key is unchanged. -/
theorem half_le_ex_simulated_sq (c : Block E.n) (L : GL (ZMod E.n) F2) :
    ((unif _).ex fun X => T.ideal σ.j (σ.mixer X * L) 0 ^ 2) / 2 ≤ (unif _).ex fun θ => T.simulated σ c L θ ^ 2 := by
  rw [ex_unif_pair, ← Law.ex_div_const]
  simp only [simulated]
  refine Law.ex_mono _ fun X => le_of_le_of_eq ?_
    (ex_unif_comp (law_add_right ((σ.mix X *ᵥ (T.k' + c)) σ.j)) fun b => T.ideal σ.j (σ.mixer X * L) b ^ 2).symm
  rw [ex_unif_F2]
  linarith [sq_nonneg (T.ideal σ.j (σ.mixer X * L) 1)]

variable (guessed : AgreeOn c T.k' σ.j 1 (14 * σ.ℓ + 2)) (known : AgreeOn κ T.k σ.j (-1) (29 * σ.ℓ))
  (right : AgreeOn κ T.k σ.p (-11 * σ.ℓ) (3 + 2 * σ.ℓ))
include guessed known right

/-- **A trial simulates the instance with the mixed matrix.** -/
theorem trial_simulates (hS : S ⊆ σ.scrambled) (v : Block E.n) (L : GL (ZMod E.n) F2) (X : Square E) (b : F2) :
    |T.trial σ c κ L X b S v -
      T.ideal σ.j (σ.mixer X * L) (b + (σ.mix X *ᵥ (T.k' + c)) σ.j) fun P => Shows S v (T.rounds L P)| ≤
        (8 * q + 12) * (1 / 2 ^ σ.ℓ * (1 / 2 ^ S.card)) := by
  let good (u : Block E.n) := AgreeOn (reread T.k κ u) u σ.j (-1) (14 * σ.ℓ + 2) ∧ Blocks (chi u) (σ.near 3) σ.ℓ
  have same (P) (h : good (T.rounds L P)) (β) : σ.convert c κ X (b + β) (chi (T.rounds L P) + T.k) =
      flipped (T.rounds (σ.mixer X * L)) T.k σ.j (b + (σ.mix X *ᵥ (T.k' + c)) σ.j + β) P := by
    rw [σ.convert_eq guessed h.1 (reread_agreeOn right h.2), flipped, rounds_mixer]
  rw [← one_mul (T.ideal _ _ _ _), ← bitSign_zero]
  refine (Predictor.correlation_close _ 0 (ε₁ := 4 * (1 / 2 ^ σ.ℓ)) (ε₂ := 6 * (1 / 2 ^ σ.ℓ * (1 / 2 ^ S.card)))
    (fun P => Shows S v (reread T.k κ (T.rounds L P)) ∨ Shows S v (T.rounds L P) → good (T.rounds L P))
    ?_ ?_ ?_).trans_eq (by rw [pr_selected, bitSign_zero]; ring)
  -- a training pair is rarely converted wrongly
  · have nearJ := σ.pr_misread_near_j known (empty_subset _)
    have nearP := pr_not_blocks_chi (ℓ := σ.ℓ) (σ.near 3) (by have := σ.fits; omega)
    rw [← T.pr_rounds L] at nearJ nearP
    refine ((Law.pr_le_add _ fun P differ => ?_).trans (add_le_add nearJ nearP)).trans_eq (by simp; ring)
    exact not_and_or.1 fun h => differ (same P h 0)
  -- a test pair is rarely bad, even among those that are selected
  · have nearJ := σ.pr_misread_near_j known hS
    have deep := σ.pr_shows_not_blocks hS v
    have seemsDeep := (pr_unif_comp (law_bijective (reread_bijective T.k κ)) _).trans_le deep
    refine (T.pr_rounds L fun u => ¬(Shows S v (reread T.k κ u) ∨ Shows S v u → good u)).trans_le <|
      ((Law.pr_le_add _ fun u bad => ?_).trans
        (add_le_add nearJ ((Law.pr_or_le _ _ _).trans (add_le_add deep seemsDeep)))).trans_eq (by ring)
    have : Blocks (chi (reread T.k κ u)) (σ.near 3) σ.ℓ → Blocks (chi u) (σ.near 3) σ.ℓ := fun blocks parity h => by
      obtain ⟨i, hi, one⟩ := blocks parity h
      have := right (3 + (2 * i + parity : ℕ)) (by omega) (by omega)
      rw [Int.cast_add, Int.cast_natCast, ← add_assoc] at this
      exact ⟨i, hi, (chi_reread_apply u this).symm.trans one⟩
    simp only [good] at bad
    tauto
  -- a good test pair is read with its true depth
  · refine fun P h => ⟨?_, fun selected β => by rw [add_zero, same P (h (.inl selected))]⟩
    have (h : good (T.rounds L P)) : Shows S v (reread T.k κ (T.rounds L P)) ↔ Shows S v (T.rounds L P) :=
      forall₂_congr fun a ha => by
        obtain ⟨x, rfl, hx⟩ := σ.of_mem_scrambled (hS ha)
        rw [reread_agreeOn right h.2 x (by omega) (by omega)]
    exact ⟨fun shows => (this (h (.inl shows))).1 shows, fun shows => (this (h (.inr shows))).2 shows⟩

/-- On average over the last matrix, a trial gives the correlation for the mixed matrix, times the share of test pairs
that it selects. -/
theorem ex_abs_trial_sub_le (hS : S ⊆ σ.scrambled) (v : Block E.n) :
    ((unif (GL (ZMod E.n) F2)).ex fun L => (unif (Square E × F2)).ex fun θ =>
      |T.trial σ c κ L θ.1 θ.2 S v - 1 / 2 ^ S.card * T.simulated σ c L θ|) ≤
        (8 * q + 13) * (1 / 2 ^ σ.ℓ * (1 / 2 ^ S.card)) := by
  have fair := σ.ex_mixed_le (fun X b L => |(T.ideal σ.j L b fun P => Shows S v (T.rounds (σ.mixer X * L) P)) -
    1 / 2 ^ S.card * T.ideal σ.j L b|) (fun X => (σ.mix X *ᵥ (T.k' + c)) σ.j) (T.scrambling σ hS v)
  have total := (unif (GL (ZMod E.n) F2)).ex_mono fun L => (unif (Square E × F2)).ex_mono fun θ =>
    (abs_sub_le _ _ (1 / 2 ^ S.card * T.ideal σ.j (σ.mixer θ.1 * L) (θ.2 + (σ.mix θ.1 *ᵥ (T.k' + c)) σ.j))).trans
      (add_le_add (T.trial_simulates σ guessed known right hS v L θ.1 θ.2) le_rfl)
  simp only [σ.mixer_mul_mixer_mul] at fair
  simp only [Law.ex_add, Law.ex_const] at total
  simp only [simulated]
  exact (total.trans (add_le_add le_rfl (fair.trans (σ.tiny_le hS)))).trans_eq (by ring)

/-- **At every depth, the statistic of the true guess is the mean squared correlation,** times the share of that depth,
up to an error that is small on average over the last matrix. -/
theorem ex_abs_statistic_sub_le (d : ℕ) :
    ((unif _).ex fun L => |T.statistic σ c κ L d - σ.share * (unif _).ex fun θ => T.simulated σ c L θ ^ 2|) ≤
      2 * (8 * q + 13) * (1 / 2 ^ σ.ℓ) * σ.share := by
  have all := T.ex_abs_trial_sub_le σ guessed known right (empty_subset _) 0
  have deep := T.ex_abs_trial_sub_le σ guessed known right subset_rfl (σ.pattern d)
  simp only [card_empty, pow_zero, div_one, one_mul, mul_one] at all
  rw [← Site.share] at deep
  have product (L) : |T.statistic σ c κ L d - σ.share * (unif _).ex fun θ => T.simulated σ c L θ ^ 2| ≤
      (unif (Square E × F2)).ex fun θ => σ.share * |T.trial σ c κ L θ.1 θ.2 ∅ 0 - T.simulated σ c L θ| +
        |T.trial σ c κ L θ.1 θ.2 σ.scrambled (σ.pattern d) - σ.share * T.simulated σ c L θ| := by
    rw [statistic, ← Law.ex_const_mul]
    refine Law.abs_ex_sub_le _ fun θ => ?_
    rw [sq, mul_left_comm]
    refine abs_mul_sub_mul_le ((T.abs_trial_le ..).trans (by simp)) ?_
    rw [abs_mul, abs_of_pos σ.share_pos]
    exact mul_le_of_le_one_right σ.share_pos.le ((Predictor.abs_correlation_le _ _ _).trans (Law.pr_le_one _ _))
  refine (Law.ex_mono _ product).trans ?_
  simp only [Law.ex_add, Law.ex_const_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_left all σ.share_pos.le) deep).trans_eq (by ring)

/-- **If the predictor has a correlation, the true guess is unlikely to have a low statistic.** Either the mean over the
mixings would be low, or the statistic would be far from it. -/
theorem pr_true_guess_fails (d : ℕ) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ((unif (GL (ZMod E.n) F2)).pr fun L => ε ≤ T.ideal σ.j L 0 ∧ T.statistic σ c κ L d < η / 4 * σ.share) ≤
      η / ε ^ 2 + 8 * (8 * q + 13) * (1 / 2 ^ σ.ℓ) / η := by
  have share := σ.share_pos
  have low := σ.pr_mean_over_mixings_le (Ψ := fun L => T.ideal σ.j L 0 ^ 2) (fun _ => sq_nonneg _) (pow_pos hε 2) hη.le
  have far := ((unif _).pr_ge_le (fun _ => abs_nonneg _) (c := η / 4 * σ.share) (by positivity)).trans
    (div_le_div_of_nonneg_right (T.ex_abs_statistic_sub_le σ guessed known right d) (by positivity))
  refine ((Law.pr_le_add _ fun L h => ?_).trans (add_le_add low far)).trans_eq (by field_simp; ring)
  refine (le_or_gt _ η).imp (fun mean => ⟨pow_le_pow_left₀ hε.le h.1 2, mean⟩) fun mean => le_abs.2 (.inr ?_)
  have := (div_le_div_of_nonneg_right mean.le zero_le_two).trans (T.half_le_ex_simulated_sq σ c L)
  linarith [mul_le_mul_of_nonneg_left this share.le, h.2]

end Target

end CipherToDecoding.Search
