import CipherToDecoding.Search.Guess
import CipherToDecoding.Search.Correlation
import Shared.Probability.Distance
import Shared.Probability.Part

/-!
# A predictor for one bit before the last step

Step 1 of Proposition 9.2. Redrawing the bits of `u` one at a time leads from a known pair to a uniform pair, so a
predictor that tells these apart notices some bit `u j` after the bits below it have been redrawn.

The redrawing needs only a few bits of the key. A block and its redrawn copy are uniform among the pairs of blocks that
agree from `j` on. Apart from the top two positions, whether they agree can be read off the two ciphertexts.
-/

noncomputable section
namespace CipherToDecoding.Search
open Complexity Function

variable {E : Cipher} {k κ : Block E.n} {q ℓ : ℕ}

/-- Replace the bits of `u` below the position `j` by those of `r`. -/
def redraw (j : ℕ) (r u : Block E.n) : Block E.n := fun x => if x.val < j then r x else u x

/-- Blocks that agree from `j` on still do when they are reread, provided that their top two bits are read right. -/
theorem reread_kept {j : ℕ} {u u' : Block E.n} (kept : ∀ x, j ≤ x.val → u x = u' x)
    (top : AgreeOn (reread k κ u) u 0 (-2) 0) (top' : AgreeOn (reread k κ u') u' 0 (-2) 0) (x : ZMod E.n)
    (hx : j ≤ x.val) : reread k κ u x = reread k κ u' x := by
  have kept (i : ℕ) (left : j ≤ i) (right : i < E.n) : u i = u' i := kept i (by rwa [ZMod.val_natCast_of_lt right])
  suffices ∀ m i : ℕ, i + m + 1 = E.n → j ≤ i → reread k κ u i = reread k κ u' i by
    simpa only [ZMod.natCast_zmod_val] using this (E.n - 1 - x.val) x.val (by have := ZMod.val_lt x; omega) hx
  intro m
  induction m using Nat.strong_induction_on with | _ m ih => ?_
  intro i total hi
  by_cases near : m < 2
  · have position : (i : ZMod E.n) = 0 + ((-1 - m : ℤ) : ZMod E.n) := by
      have := congrArg (Nat.cast : ℕ → ZMod E.n) total
      rw [ZMod.natCast_self] at this
      push_cast at this ⊢
      linear_combination this
    rw [position, top _ (by omega) (by omega), top' _ (by omega) (by omega), ← position, kept i hi (by omega)]
  · have here := congrFun (chi_reread k κ u) i
    have here' := congrFun (chi_reread k κ u') i
    have one := ih (m - 1) (by omega) (i + 1) (by omega) (by omega)
    have two := ih (m - 2) (by omega) (i + 2) (by omega) (by omega)
    have one' := kept (i + 1) (by omega) (by omega)
    have two' := kept (i + 2) (by omega) (by omega)
    push_cast at one two one' two'
    simp only [chi, Pi.add_apply, one, two, one', two', kept i hi (by omega)] at here here'
    linear_combination here - here'

/-- A bijection that rarely lowers the probability of an outcome nearly preserves the law. -/
theorem close_map_of_mass_le {Ω : Type} [Fintype Ω] (μ : Law Ω) (T : Ω ≃ Ω) (good : Ω → Prop)
    (h : ∀ a, good a → μ.mass a ≤ μ.mass (T a)) : Close (μ.pr (¬good ·)) (μ.map T) μ := by
  classical
  refine close_of_pr_le fun A => ?_
  rw [Law.pr_map, Law.pr_eq, Law.pr_eq, Law.pr_eq]
  simp only [Law.ex_eq_sum_mass]
  rw [← T.sum_comp fun a => μ.mass a * if A a then 1 else 0, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases hA : A (T a) <;> by_cases ha : good a <;> simp [hA, ha, h a, μ.mass_nonneg]

/-- The joint law of a block and its redrawn copy. -/
def redrawLaw (E : Cipher) (j : ℕ) : Law (Block E.n × Block E.n) :=
  law fun p : Block E.n × Block E.n => (p.1, redraw j p.2 p.1)

/-- This law is uniform on the pairs of blocks that agree from `j` on. -/
theorem mass_redrawLaw (j : ℕ) : ∃ c ≥ (0 : ℝ), ∀ u u' : Block E.n,
    (redrawLaw E j).mass (u, u') = if ∀ x, j ≤ x.val → u x = u' x then c else 0 := by
  let S := Finset.univ.filter fun x : ZMod E.n => x.val < j
  refine ⟨1 / Fintype.card (Block E.n) * (1 / 2 ^ S.card), by positivity, fun u u' => ?_⟩
  rw [redrawLaw, Law.mass_def, pr_law]
  split_ifs with kept
  · rw [← pr_unif_eq u, ← pr_shows S u', ← Law.pr_prod_and, unif_prod_unif]
    refine Law.pr_congr _ fun p => Prod.ext_iff.trans (and_congr_right fun h => funext_iff.trans ?_)
    refine forall_congr' fun x => ?_
    by_cases hx : x.val < j
    · simp [redraw, S, hx]
    · simp [redraw, S, hx, show p.1 = u from h, kept x (by omega)]
  · refine Law.pr_eq_zero _ fun p h => kept fun x hx => ?_
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact (ite_eq_right (by omega)).symm

/-- The mean of `F` on the pairs of *type* `j`. These are made like known pairs for the rounds `U` and the final key
`k`, except that the bits below `j` are redrawn before the last step. -/
def meanOnType (F : Block E.n × Block E.n → ℝ) (U : Block E.n → Block E.n) (k : Block E.n) (j : ℕ) : ℝ :=
  (unif _).ex fun P => (unif _).ex fun r => F (P, chi (redraw j r (U P)) + k)

/-- Redrawing under a guess that is right near the position 0 is as good as redrawing under the key. -/
theorem redraw_under_guess (keys : AgreeOn κ k 0 (-2) (0 + 2 * ℓ)) (fits : 2 * ℓ ≤ E.n) (j : ℕ)
    {V : Block E.n → Block E.n} (hV : Bijective V) {F : Block E.n × Block E.n → ℝ} (bounded : ∀ p, |F p| ≤ 1) :
    |meanOnType F V k j -
      (unif _).ex fun P => (unif _).ex fun r => F (P, chi (redraw j r (reread k κ (V P))) + κ)| ≤ 8 / 2 ^ ℓ := by
  let τ := Equiv.ofBijective _ (reread_bijective k κ)
  let top (u : Block E.n) := AgreeOn (reread k κ u) u 0 (-2) 0
  obtain ⟨c, nonneg, mass⟩ := mass_redrawLaw (E := E) j
  have close := close_map_of_mass_le (redrawLaw E j) (τ.prodCongr τ) (fun p => top p.1 ∧ top p.2) (by
    rintro ⟨u, u'⟩ ⟨h, h'⟩
    change _ ≤ (redrawLaw E j).mass (reread k κ u, reread k κ u')
    rw [mass, mass]
    split_ifs with kept kept'
    exacts [le_rfl, (kept' (reread_kept kept h h')).elim, nonneg, le_rfl])
  have rare : ((redrawLaw E j).pr fun p => ¬(top p.1 ∧ top p.2)) ≤ 2 / 2 ^ ℓ + 2 / 2 ^ ℓ := by
    rw [redrawLaw, pr_law]
    exact (Law.pr_le_add _ fun _ => not_and_or.1).trans <| add_le_add
      ((pr_unif_fst (¬top ·)).trans_le (pr_not_agreeOn keys fits))
      ((pr_unif_comp (law_piecewise fun x : ZMod E.n => x.val < j) (¬top ·)).trans_le (pr_not_agreeOn keys fits))
  obtain ⟨plain, back⟩ := ((reread_bijective k κ).1.comp hV.1).hasLeftInverse
  have back (P) : plain (reread k κ (V P)) = P := back P
  have mean := (close.mono rare).abs_ex_sub_le_mul (φ := fun p => F (plain p.1, chi p.2 + κ))
    (fun _ => (abs_le.1 (bounded _)).1) fun _ => (abs_le.1 (bounded _)).2
  rw [Law.ex_map, redrawLaw, ex_law, ex_law, ex_unif_pair, ex_unif_pair] at mean
  rw [meanOnType]
  refine le_trans (le_of_eq (congrArg₂ (|· - ·|) ?_ ?_)) (mean.trans_eq (by ring))
  · conv_rhs => rw [← ex_unif_comp (law_bijective hV)]
    exact Law.ex_congr _ fun P => Law.ex_congr _ fun r => congrArg F (Prod.ext (back P).symm (chi_reread k κ _).symm)
  · conv_rhs => rw [← ex_unif_comp (law_bijective ((reread_bijective k κ).comp hV))]
    exact Law.ex_congr _ fun P => Law.ex_congr _ fun r => congrArg F (Prod.ext (back P).symm rfl)

/-- Redrawing one more bit is flipping it at random. -/
theorem ex_redraw_succ (j : ZMod E.n) (u : Block E.n) (φ : Block E.n → ℝ) :
    ((unif _).ex fun r => φ (redraw (j.val + 1) r u)) =
      (unif F2).ex fun b => (unif _).ex fun r => φ (redraw j.val r (u + Pi.single j b)) := by
  rw [Law.ex_comm (unif F2), unif_fun, Law.iid, Law.ex_pi_update _ j]
  refine Law.ex_congr _ fun r => (ex_unif_comp (law_add_left (u j)) _).symm.trans <|
    Law.ex_congr _ fun b => congrArg φ (funext fun x => ?_)
  by_cases h : x = j
  · simp [redraw, h]
  · have : x.val < j.val + 1 ↔ x.val < j.val := by have := (ZMod.val_injective E.n).ne h; omega
    simp only [redraw, this, update_of_ne h, Pi.add_apply, Pi.single_eq_of_ne h, add_zero]

/-- Type 0 is a known pair and type `n` is a uniform pair, so some step makes up `1 / n` of the difference. -/
theorem exists_step_of_types (F : Block E.n × Block E.n → ℝ) (U : Block E.n → Block E.n) (k : Block E.n) :
    ∃ j : ZMod E.n, (((unif _).ex fun P => F (P, chi (U P) + k)) - (unif _).ex F) / E.n ≤
      meanOnType F U k j.val - meanOnType F U k (j.val + 1) := by
  have known : meanOnType F U k 0 = (unif _).ex fun P => F (P, chi (U P) + k) := by
    have kept (r u : Block E.n) : redraw 0 r u = u := funext fun _ => ite_eq_right (by omega)
    simp only [meanOnType, kept, Law.ex_const]
  have uniform : meanOnType F U k E.n = (unif _).ex F := by
    have fresh (r u : Block E.n) : redraw E.n r u = r := funext fun x => ite_eq_left (ZMod.val_lt x)
    simp only [meanOnType, fresh]
    rw [ex_unif_pair]
    exact Law.ex_congr _ fun P => (ex_unif_comp (law_bijective E.chi_bijective) fun z => F (P, z + k)).trans
      (ex_unif_comp (law_add_right k) fun C => F (P, C))
  generalize meanOnType F U k = h at known uniform
  obtain ⟨i, hi⟩ := (unif (Fin E.n)).exists_ex_le fun i => h i - h (i + 1)
  rw [ex_unif, Fin.sum_univ_eq_sum_range (fun i => h i - h (i + 1)), Finset.sum_range_sub', Fintype.card_fin, known,
    uniform] at hi
  exact ⟨i.val, by rwa [ZMod.val_natCast_of_lt i.2]⟩

/-- The predictor that first redraws the bits below `j` in its test pair, under the guess `κ`. -/
def Predictor.redrawn (s : Predictor (Block E.n) q) (j : ℕ) (κ : Block E.n) : Predictor (Block E.n) q where
  score train test := (unif _).ex fun r => s.score train (test.1, chi (redraw j r (undo κ test.2)) + κ)
  abs_le _ _ := Law.abs_ex_le_const _ fun _ => s.abs_le _ _

/-- Encryption by the rounds `U` and the final key `k`, with `b` added to the bit `j` before the last step. -/
def flipped (U : Block E.n → Block E.n) (k : Block E.n) (j : ZMod E.n) (b : F2) (P : Block E.n) : Block E.n :=
  chi (U P + Pi.single j b) + k

/-- A predictor that tells a known test pair from a uniform one gives a predictor for some bit `u j`. -/
theorem Predictor.exists_correlation (s : Predictor (Block E.n) q) {U : Block E.n → Block E.n} (hU : Bijective U)
    (keys : AgreeOn κ k 0 (-2) (0 + 2 * ℓ)) (fits : 2 * ℓ ≤ E.n) :
    ∃ j : ZMod E.n, (((unif _).ex fun P => s.trained (fun P => chi (U P) + k) (P, chi (U P) + k)) -
      (unif _).ex (s.trained fun P => chi (U P) + k)) / E.n - 8 / 2 ^ ℓ ≤
        (s.redrawn j.val κ).correlation (flipped U k j) fun _ => True := by
  set F := s.trained fun P => chi (U P) + k
  obtain ⟨j, step⟩ := exists_step_of_types F U k
  -- the mean score when `b` is added to the bit `j`, with the redrawing done under the key and under the guess
  let ideal (b : F2) : ℝ := meanOnType F (fun P => U P + Pi.single j b) k j.val
  let real (b : F2) : ℝ :=
    (unif _).ex fun P => (unif _).ex fun r => F (P, chi (redraw j.val r (reread k κ (U P + Pi.single j b))) + κ)
  have near (b) : |ideal b - real b| ≤ 8 / 2 ^ ℓ := redraw_under_guess keys fits _
    (Finite.injective_iff_bijective.1 fun _ _ e => hU.1 (add_right_cancel e)) (s.abs_trained_le _)
  have before : meanOnType F U k j.val = ideal 0 := by simp only [ideal, Pi.single_zero, add_zero]
  have after : meanOnType F U k (j.val + 1) = (unif F2).ex ideal := by
    simp only [ideal, meanOnType]
    exact (Law.ex_congr _ fun P => ex_redraw_succ j (U P) fun u => F (P, chi u + k)).trans (Law.ex_comm _ _ _)
  have total : ((s.redrawn j.val κ).correlation (flipped U k j) fun _ => True) =
      (unif F2).ex fun b => bitSign b * real b := by
    have plain : flipped U k j 0 = fun P => chi (U P) + k := funext fun P => by simp [flipped]
    simp only [correlation, ite_true, gap, plain]
    refine (Law.ex_comm _ _ _).trans (Law.ex_congr _ fun b => (Law.ex_const_mul _ _ _).trans (congrArg _ ?_))
    exact Law.ex_congr _ fun P => Law.ex_comm _ _ _
  refine ⟨j, ?_⟩
  rw [before, after, ex_unif_F2] at step
  rw [total, ex_unif_F2, bitSign_zero, bitSign_one]
  linarith [(_root_.abs_le.1 (near 0)).2, (_root_.abs_le.1 (near 1)).1]

end CipherToDecoding.Search
