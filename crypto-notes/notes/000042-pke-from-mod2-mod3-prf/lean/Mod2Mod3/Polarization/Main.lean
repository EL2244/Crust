import Mod2Mod3.Polarization.Decoder
import Mod2Mod3.Polarization.Path

/-! # From a gap to all or nothing

If the source of a transform has a small bias, then its hash is hidden from the key holder, and if it has a small overlap,
then she decodes the hash. So a sequence of steps that pulls two sources apart gives a code that hides the hash for one
distribution of patterns and reveals it for the other. -/

noncomputable section
namespace Mod2Mod3
open Complexity Finset

/-- A bit is within its bias of a uniform bit, given a view. -/
theorem close_of_bias {Ω View : Type} [Finite Ω] [Nonempty Ω] [Fintype View] (X : Ω → View × F2) :
    Close (∑ v, Weights.bias ((law X).mass (v, 0)) ((law X).mass (v, 1)))
      (law X) (law fun ω : Ω × F2 => ((X ω.1).1, ω.2)) := by
  classical
  intro E
  have fresh : (law fun ω : Ω × F2 => ((X ω.1).1, ω.2)).pr E =
      (law X).ex fun x => ((if E (x.1, 0) then 1 else 0) + if E (x.1, 1) then 1 else 0) / 2 := by
    rw [pr_law, pr_unif_prod]
    exact Law.ex_congr _ fun _ => (Law.pr_eq ..).trans (ex_unif_F2 _)
  rw [fresh, Law.pr_eq _ E, ← Law.ex_sub, Law.ex_eq_sum_mass, Fintype.sum_prod_type]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun v _ => ?_)
  rw [F2.sum_univ]
  generalize (law X).mass (v, 0) = a, (law X).mass (v, 1) = b
  obtain ⟨lower, upper⟩ := abs_le.1 (le_refl |a - b|)
  dsimp only [Weights.bias]
  split_ifs <;> exact abs_le.2 ⟨by linarith, by linarith⟩

namespace Transform
variable {Corner : Type} [Fintype Corner] [Nonempty Corner] (A : Transform) {P : Law (Corner → F2)} {η : ℝ}

/-- For fixed patterns, the decoder errs only if the hash has its less likely value. -/
theorem decoding_error_le (U : A.Pos → Corner → F2) :
    ((law (A.run U)).pr fun x => (A.toCode Corner).decode (U, x.1) ≠ x.2) ≤
      ∑ c, Weights.overlap (A.chance U c 0) (A.chance U c 1) := by
  rw [Law.pr_eq, Law.ex_eq_sum_mass, Fintype.sum_prod_type]
  refine sum_le_sum fun c _ => le_trans ?_ (Weights.min_le_overlap (Law.mass_nonneg ..) (Law.mass_nonneg ..))
  have mono {h h' : F2} (le : A.count U c h ≤ A.count U c h') : A.chance U c h ≤ A.chance U c h' := by
    rw [chance_eq, chance_eq]
    gcongr
  rw [F2.sum_univ]
  by_cases likelier : A.count U c 0 < A.count U c 1
  · simpa [likelier, chance] using mono likelier.le
  · simpa [likelier, chance] using mono (not_lt.1 likelier)

variable [DecidableEq Corner]

/-- A measure of the source is also its mean over any independent coins from which the patterns are made. -/
theorem ex_sum_chance {Ω : Type} [Finite Ω] [Nonempty Ω] {U : A.Pos → Ω → Corner → F2} (laws : ∀ p, law (U p) = P)
    {φ : ℝ → ℝ → ℝ} (homogeneous : Weights.Homogeneous φ) :
    ((unif (A.Pos → Ω)).ex fun ω => ∑ c, φ (A.chance (fun p => U p (ω p)) c 0) (A.chance (fun p => U p (ω p)) c 1)) =
      (A.source P).sum φ := by
  rw [A.sum_source P homogeneous, Law.iid, ← funext laws, ← law_pi_eq_pi, ex_law]

/-- **A small bias hides the hash.** -/
theorem hides_of_bias (small : (A.source P).bias ≤ η) : (A.toCode Corner).Hides P η := by
  intro Ω _ _ U laws
  have close := Close.bind_ex (unif (A.Pos → Ω)) fun ω =>
    (close_of_bias (A.run fun p => U p (ω p))).map fun x => ((ω, x.1), x.2)
  replace close := close.mono ((A.ex_sum_chance laws Weights.homogeneous_bias).trans_le small)
  intro E
  simpa only [Law.pr_bind, Law.pr_map, pr_law, pr_unif_prod, ex_unif_pair, run] using close E

/-- **A small overlap reveals the hash.** -/
theorem reveals_of_overlap (small : (A.source P).overlap ≤ η) : (A.toCode Corner).Reveals P η := by
  intro Ω _ _ U laws
  have mean := (A.ex_sum_chance laws Weights.homogeneous_overlap).trans_le small
  rw [pr_unif_prod]
  exact le_trans (Law.ex_mono _ fun ω => A.decoding_error_le fun p => U p (ω p)) mean

end Transform

/-- Logarithmically many steps bring the potential down to 1/T². -/
theorem exists_enough_steps : ∃ c, ∀ T : ℕ, 2 ≤ T → ∃ l : ℕ, 2 ^ l ≤ T ^ (c + 1) ∧ 2 * (99 / 100 : ℝ) ^ l < (1 / T / 2) ^ 2 := by
  obtain ⟨r, halves⟩ : ∃ r : ℕ, (99 / 100 : ℝ) ^ r * 2 ≤ 1 := ⟨70, by norm_num⟩
  refine ⟨6 * r, fun T two => ?_⟩
  have T_pos : 0 < T := by omega
  obtain ⟨k, above, below⟩ : ∃ k, 8 * T ^ 2 < 2 ^ k ∧ 2 ^ k ≤ 8 * T ^ 2 * 2 :=
    ⟨_, Nat.lt_log2_self, Nat.mul_le_mul_right 2 (Nat.log2_self_le (by positivity))⟩
  refine ⟨k * r, ?_, ?_⟩
  · rw [pow_mul]
    exact (pow_le_pow_mul (k := 6) (below.trans (by monomial_bound two)) r).trans (Nat.pow_le_pow_right T_pos (Nat.le_succ _))
  · have halved : (99 / 100 : ℝ) ^ (k * r) * 2 ^ k ≤ 1 := by
      rw [mul_comm k, pow_mul, ← mul_pow]
      exact pow_le_one₀ (by positivity) halves
    have large : (99 / 100 : ℝ) ^ (k * r) * (8 * T ^ 2) < (99 / 100) ^ (k * r) * 2 ^ k :=
      mul_lt_mul_of_pos_left (by exact_mod_cast above) (by positivity)
    generalize (99 / 100 : ℝ) ^ (k * r) = x at *
    rw [div_div, div_pow, one_pow, lt_div_iff₀ (by positivity)]
    linarith

open Transform in
/-- **Lemma 9.2.** Suppose that our bit has more entropy to the key holder for the patterns P than for the patterns P', by
1/T. Then some code of size polynomial in T hides its hash from her in the first case and reveals it in the second. -/
theorem polarization : ∃ c, ∀ {Corner : Type} [Fintype Corner] [Nonempty Corner] (P P' : Law (Corner → F2)) (T : ℕ),
    2 ≤ T → Fintype.card Corner ≤ T → 1 / (T : ℝ) ≤ uncertainty P - uncertainty P' →
    ∃ C : Code Corner, C.Small (T ^ c) ∧ C.Hides P (1 / T) ∧ C.Reveals P' (1 / T) := by
  classical
  obtain ⟨c, steps⟩ := exists_enough_steps
  obtain ⟨c', small⟩ := small_ofPath
  refine ⟨(c + 1) * c', fun {Corner} _ _ P P' T two corners gap => ?_⟩
  obtain ⟨l, few, enough⟩ := steps T two
  have pos : 0 < 1 / (T : ℝ) := by positivity
  have half : 1 / (T : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by exact_mod_cast two)
  have tree (P : Law (Corner → F2)) : IsTree fun path => (ofPath path).source P :=
    fun s path => (ofPath path).isStep_source P s
  rw [← entropy_source_single, ← entropy_source_single] at gap
  have slack := half_le_self pos.le
  obtain ⟨path, rfl, uniform, determined⟩ :=
    exists_polarizing_path (tree P) (tree P') (half_pos pos) (by linarith) (slack.trans gap) enough
  have T_le : T ≤ T ^ (c + 1) := Nat.le_self_pow c.succ_ne_zero T
  exact ⟨(ofPath path).toCode Corner, pow_mul T .. ▸ small path (two.trans T_le) (corners.trans T_le) few,
    hides_of_bias _ (uniform.trans slack), reveals_of_overlap _ (determined.trans slack)⟩

end Mod2Mod3
