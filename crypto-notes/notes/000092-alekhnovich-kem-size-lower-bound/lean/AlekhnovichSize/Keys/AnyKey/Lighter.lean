import AlekhnovichSize.Keys.HiddenWord
import AlekhnovichSize.Keys.Dual

/-!
# One of the two sparse vectors is light

The hidden word `ξ` and the sender's error `f` meet in at most `a` positions on average, so one of them has weight `O(√(a n))`.
Both are hard to find. So no small circuit can find every vector of that weight from its syndrome. These are the two cases in
the proof of Theorem B.3.
-/

noncomputable section
namespace AlekhnovichSize
open Complexity Cryptography Matrix Real

variable {k t S W : ℕ} {η φ ε p δ α lam : ℝ}

/-- For all but a fraction `φ` of the matrices, the circuit finds every error of weight at most `t` with probability `η`. -/
def FindsEveryError (R : Randomized (Words k k × Str k) (Str (2 * k))) (t : ℕ) (η φ : ℝ) : Prop :=
  ((unif (Words k k)).pr fun H => ∃ e, hammingNorm e ≤ t ∧ (R.pr fun f => f (H, H *ᵥ e) = e) < η) ≤ φ

variable {R : Randomized (Words k k × Str k) (Str (2 * k))}

/-- The first case: the sender's error is light, and so it is found. -/
theorem FindsEveryError.error_found (finds : FindsEveryError R t η φ) (gates : HasGates R S) (η0 : 0 ≤ η) (p0 : 0 ≤ p)
    (p1 : p ≤ 1) (pos : 0 < t) (light : 2 * (p * (2 * k)) ≤ t)
    (hard : Unpredictable (syndromeDecoding k (bernoulliBits (Fin (2 * k)) p)) S ε) : η * (1 / 2 - φ) ≤ ε := by
  classical
  have t0 : (0 : ℝ) < t := mod_cast pos
  have heavy : (bernoulliBits (Fin (2 * k)) p).pr (fun e => (t : ℝ) < hammingNorm e) ≤ 1 / 2 := by
    rw [pr_bernoulli_hammingNorm p0 p1 fun w => (t : ℝ) < w]
    refine (Law.pr_gt_le _ (fun w => Nat.cast_nonneg w) t0).trans ?_
    rw [ex_binomial_cast p0 p1, div_le_iff₀ t0, Fintype.card_fin]
    push_cast
    linarith
  generalize bernoulliBits (Fin (2 * k)) p = χ at heavy hard
  let Bad (H : Words k k) := ∃ e, hammingNorm e ≤ t ∧ (R.pr fun f => f (H, H *ᵥ e) = e) < η
  calc _ ≤ η * (1 - (unif _).pr Bad - χ.pr fun e => (t : ℝ) < hammingNorm e) :=
        mul_le_mul_of_nonneg_left (by linarith [show (unif _).pr Bad ≤ φ from finds]) η0
    _ ≤ (unif _).ex fun H => χ.ex fun e => R.pr fun f => f (H, H *ᵥ e) = e := by
        refine le_trans (le_of_eq ?_) ((unif _).ex_mono fun H => χ.ex_mono fun e =>
          show η * (1 - (if Bad H then 1 else 0) - if (t : ℝ) < hammingNorm e then 1 else 0) ≤ _ from ?_)
        · simp only [Law.ex_const_mul, Law.ex_sub, Law.ex_const, Law.pr_eq]
        have := R.pr_nonneg fun f => f (H, H *ᵥ e) = e
        split_ifs with good _ light <;> try linarith
        exact le_trans (by linarith) (not_lt.1 fun fails => good ⟨e, Nat.cast_le.1 (not_lt.1 light), fails⟩)
    _ = R.ex fun f => (syndromeDecoding k χ).pr fun x => f x.1 = x.2 := by
        simp only [syndromeDecoding, Law.pr_eq, Law.ex_bind, Law.ex_map, Law.ex_comm R]
    _ ≤ ε := R.ex_le_const_support fun f hf => hard f (gates f hf)

/-- The second case: the hidden word is light. Its syndrome under parity checks `H` for the rows of `B` is `H y`, so it is
found. It does not matter that the recipient chose it after seeing `B`, since the circuit finds every light vector. -/
theorem FindsEveryError.word_found (finds : FindsEveryError R t η φ) (gates : HasGates R S) (η0 : 0 ≤ η)
    {key : Randomized (Words k k) (Str (2 * k))} (light : ∀ (B : Words k k) y ξ, IsHiddenWord p δ B y ξ → hammingNorm ξ ≤ t)
    (hard : ∀ find : Words k k × Str (2 * k) → Str (2 * k), HasCirc find (33 * ((2 * k) ^ 5 + S)) →
      (key.ex fun y => (unif _).pr fun B => IsHiddenWord p δ B (y B) (find (B, y B))) ≤ ε) :
    η * (((key.ex fun y => (unif _).pr fun B => ∃ ξ, IsHiddenWord p δ B (y B) ξ) - exp (-k / 400)) / 4 - φ) ≤ ε := by
  classical
  let Bad (H : Words k k) := ∃ e, hammingNorm e ≤ t ∧ (R.pr fun f => f (H, H *ᵥ e) = e) < η
  let lost (B : Words k k) := (unif _).pr fun K => FullRank B ∧ FullRank (dual B K) ∧ Bad (dual B K)
  let success (B K : Words k k) (y : Str (2 * k)) := R.pr fun f => IsHiddenWord p δ B y (f (dual B K, dual B K *ᵥ y))
  have singular : ((unif (Words k k)).pr fun B => ¬FullRank B) ≤ exp (-k / 400) := by
    refine le_trans (Law.pr_mono _ fun B => Not.imp_symm fun far => fullRank_iff.2 fun z zero => ?_) (HiddenWord.pr_hasLightSum_le k)
    exact not_not.1 fun ne => far ⟨z, ne, by simp [zero]⟩
  have each (B y) : η * (((if ∃ ξ, IsHiddenWord p δ B y ξ then 1 else 0) - if ¬FullRank B then 1 else 0) / 4 - lost B) ≤
      (unif _).ex (success B · y) := by
    by_cases good : (∃ ξ, IsHiddenWord p δ B y ξ) ∧ FullRank B
    swap
    · have : 0 ≤ lost B := Law.pr_nonneg _ _
      refine (mul_nonpos_of_nonneg_of_nonpos η0 ?_).trans (Law.ex_nonneg _ _ fun _ => Law.pr_nonneg _ _)
      split_ifs <;> first | linarith | exact absurd ⟨‹_›, ‹_›⟩ good
    rw [ite_eq_left good.1, ite_eq_right (not_not.2 good.2), sub_zero]
    obtain ⟨⟨ξ, hidden⟩, full⟩ := good
    refine (mul_le_mul_of_nonneg_left (sub_le_sub_right (quarter_le_pr_fullRank_dual full) _) η0).trans ?_
    simp only [lost, Law.pr_eq (unif _), ← Law.ex_sub, ← Law.ex_const_mul, full, true_and]
    refine Law.ex_mono _ fun K => ?_
    have : 0 ≤ success B K y := Law.pr_nonneg _ _
    by_cases bad : Bad (dual B K)
    · simpa only [bad, and_true, sub_self, mul_zero] using this
    have syndrome : dual B K *ᵥ y = dual B K *ᵥ ξ := by
      obtain ⟨z, rfl⟩ := hidden.1
      rw [mulVec_add, dual_mulVec_vecMul, zero_add]
    have : η ≤ success B K y := (not_lt.1 fun fails => bad ⟨ξ, light B y ξ hidden, fails⟩).trans
      (R.pr_mono fun f found => by rwa [syndrome, found])
    split_ifs <;> linarith
  calc _ ≤ η * (((key.ex fun y => (unif _).pr fun B => ∃ ξ, IsHiddenWord p δ B (y B) ξ) -
        (unif (Words k k)).pr fun B => ¬FullRank B) / 4 - (unif _).ex lost) :=
        mul_le_mul_of_nonneg_left (by linarith [show (unif _).ex lost ≤ φ from (pr_dual_le Bad).trans finds]) η0
    _ ≤ key.ex fun y => (unif _).ex fun B => (unif _).ex (success B · (y B)) :=
        le_trans (by simp only [Law.ex_const_mul, Law.ex_sub, Law.ex_div_const, Law.ex_const, Law.pr_eq, le_refl])
          (key.ex_mono fun y => (unif _).ex_mono fun B => each B (y B))
    _ = (unif _).ex fun K => R.ex fun f => key.ex fun y => (unif _).pr fun B =>
          IsHiddenWord p δ B (y B) (f (dual B K, dual B K *ᵥ y B)) := by
        simp only [success, Law.pr_eq]
        exact Law.ex_comm (key.prod (unif _)) ((unif _).prod R) fun (y, B) (K, f) =>
          if IsHiddenWord p δ B (y B) (f (dual B K, dual B K *ᵥ y B)) then 1 else 0
    _ ≤ ε := Law.ex_le_const _ fun K => R.ex_le_const_support fun f hf => by
        have small : HasCirc f S := gates f hf
        have call : HasCirc (fun x : Words k k × Str (2 * k) => f (x.1, x.1 *ᵥ x.2)) (3 * ((2 * k) ^ 5 + S)) := by
          circuit [small]
        exact hard _ ((call.comp (((hasCirc_dual K).comp_proj IsProj.id.fst).prodMk (IsProj.id.snd.hasCirc (s := 0)))).mono
          (by omega))

/-- If some one-bit scheme is secure, then no small circuit finds every error of weight `√(a n)`. -/
theorem OneBitScheme.Secure.findsEveryError_le {E : OneBitScheme k} (h : E.Secure W α lam)
    (finds : FindsEveryError R t η (exp (-E.overlap α) / 10)) (gates : HasGates R S) (η0 : 0 ≤ η)
    (weight : E.overlap α * (2 * k) ≤ t ^ 2) :
    η * exp (-E.overlap α) ^ 2 / 8 ≤ 40000 * ((2 * k) ^ 5 + S) / 2 ^ lam + 2 * exp (-k / 400) := by
  have a1 := h.one_le_overlap
  have k0 : (0 : ℝ) < k := mod_cast h.k_pos
  have t0 : (0 : ℝ) < t := lt_of_pow_lt_pow_left₀ 2 t.cast_nonneg (by nlinarith)
  have δ0 := exp_pos (-E.overlap α)
  have n0 : (0 : ℝ) ≤ (2 * k) ^ 5 := by positivity
  have S0 := S.cast_nonneg (α := ℝ)
  rcases le_total (2 * (E.p * (2 * k))) t with few | many
  · have found := finds.error_found gates η0 E.p_nonneg (by linarith [E.p_le]) (mod_cast t0) few (h.error_hard S)
    have δ1 : exp (-E.overlap α) ≤ 1 := exp_le_one_iff.2 (by linarith)
    refine le_trans ?_ (found.trans (by gcongr; norm_num))
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith only [δ0, δ1]) η0
  obtain ⟨v, carries, often⟩ := h.exists_hidden_word
  have light (B : Words k k) (y ξ) (hidden : IsHiddenWord E.p (exp (-E.overlap α)) B y ξ) : hammingNorm ξ ≤ t := by
    have := mul_le_mul_of_nonneg_right (hidden.overlap_le E.p_le) k0.le
    have := mul_le_mul_of_nonneg_left many (hammingNorm ξ).cast_nonneg
    exact_mod_cast le_of_mul_le_mul_right (show (hammingNorm ξ * t : ℝ) ≤ t * t by linarith) t0
  have found := (le_div_iff₀ δ0).1 (finds.word_found gates η0 light fun _ => h.word_hard carries)
  have long : 10 * exp (-k / 400) ≤ exp (-E.overlap α) :=
    calc _ ≤ exp 9 * exp (-k / 400) := by gcongr; linarith [add_one_le_exp 9]
      _ ≤ _ := by rw [← exp_add, exp_le_exp]; linarith [h.overlap_le_length]
  refine le_add_of_le_of_nonneg (le_trans ?_ (found.trans (div_le_div_of_nonneg_right ?_ (by positivity)))) (by positivity)
  · calc _ = η * (exp (-E.overlap α) / 8) * exp (-E.overlap α) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) η0) δ0.le
  · push_cast
    linarith

end AlekhnovichSize
