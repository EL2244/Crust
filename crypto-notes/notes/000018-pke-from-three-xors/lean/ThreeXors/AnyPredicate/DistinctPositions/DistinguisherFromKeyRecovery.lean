import ThreeXors.AnyPredicate.DistinctPositions.ScoreOfCandidate
import ThreeXors.AnyPredicate.ToParities.PseudorandomnessHidesKey

/-! # Pseudorandom samples hide the key, with distinct positions

With distinct positions and enough samples, pseudorandomness of the outputs of a randomized predicate with non-constant
mean implies that the key is hard to find (`pseudorandomness_hides_key_distinct`). The distinguisher is `scoreTest`
again. It runs the circuit that finds keys, and compares the score of its answer with a random threshold.

The main theorem does not need this file. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace DistinctPositions
open Pke KeySearch Finset Classical NoisyPredicate
open AnyPredicate (Hyperedge)

section
variable {u k M : ℕ} {T W : Type} [Finite T] [Nonempty T] [Finite W] [Nonempty W] [Nonempty (DistinctTuple u k)]

/-- For a key of bias at most 1/2, a sample with distinct positions counts against the key itself with probability
noticeably below 1/4. -/
theorem key_scores_below_quarter_distinct (P : V k → T → F2) (h : Reads P) (hu : 4 * k + 1 ≤ u) (x : Key u)
    (hx : |AnyPredicate.bias x| ≤ 1 / 2) :
    (unif ((DistinctTuple u k × T) × T × T)).pr (CountsAgainstVia Subtype.val P x x) ≤
      1 / 4 - 1 / ((2 * 4 ^ k * Nat.card T ^ 2 : ℕ) : ℝ) / 4 := by
  have c0 : (0 : ℝ) < Nat.card T := Nat.cast_pos.2 Nat.card_pos
  -- Two means are at least 1/|T| apart, so on some input w the mean is far from 1/2.
  obtain ⟨w, hw⟩ : ∃ w, 1 / (Nat.card T : ℝ) ^ 2 / 4 ≤ (mean P w - 1 / 2) ^ 2 := by
    obtain ⟨z, z', hz⟩ := h
    have g := pt_gap P hz
    by_contra n
    have n0 := not_le.1 fun q => n ⟨z, q⟩
    have n1 := not_le.1 fun q => n ⟨z', q⟩
    have := sq_nonneg (mean P z + mean P z' - 1)
    have e : (mean P z - mean P z') ^ 2 =
        2 * (mean P z - 1 / 2) ^ 2 + 2 * (mean P z' - 1 / 2) ^ 2 - (mean P z + mean P z' - 1) ^ 2 := by ring
    linarith
  -- Repetitions are rare, so that input still occurs with probability at least half of 4^-k.
  have sh : 1 / 4 ^ k / 2 ≤ (unif (DistinctTuple u k)).pr fun a => (fun i => x (a.1 i)) = w := by
    have a := AnyPredicate.bias_bounds.2.2 u k x w hx
    have c := pr_and_le_pr_subtype (fun a : Hyperedge u k => Function.Injective a) fun a => (fun i => x (a i)) = w
    have d := (Law.pr_mono (unif (Hyperedge u k)) (E := fun a => (fun i => x (a i)) = w)
      (E' := fun a => (Function.Injective a ∧ (fun i => x (a i)) = w) ∨ ¬Function.Injective a) fun a g =>
        (Classical.em (Function.Injective a)).imp (fun q => ⟨q, g⟩) id).trans (Law.pr_or_le _ _ _)
    have e := birthday_bound_le_half (u := u) (k := k) (e := 2 * k) (by omega)
    rw [pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num] at e
    have f := a.trans (d.trans (add_le_add c (pr_repeated_position_le.trans e)))
    linarith
  -- There the variance of the output is below 1/4.
  rw [pr_countsAgainstVia]
  refine le_trans
    (Law.ex_mono (ψ := fun a => 1 / 4 - 1 / (Nat.card T : ℝ) ^ 2 / 4 * if (fun i => x (a.1 i)) = w then (1 : ℝ) else 0)
      _ fun a => ?_) ?_
  · have z : (meanAt P x a.1 - meanAt P x a.1) ^ 2 = 0 := by ring
    by_cases q : (fun i => x (a.1 i)) = w
    · have e : meanAt P x a.1 = mean P w := congrArg (mean P) q
      rw [ite_eq_left q, z, e]; linarith
    · have := sq_nonneg (meanAt P x a.1 - 1 / 2)
      rw [ite_eq_right q, z]; linarith
  · rw [Law.ex_sub, Law.ex_const, Law.ex_const_mul, ← Law.pr_eq]
    have m := mul_le_mul_of_nonneg_left sh (show (0 : ℝ) ≤ 1 / (Nat.card T : ℝ) ^ 2 / 4 by positivity)
    have e : 1 / ((2 * 4 ^ k * Nat.card T ^ 2 : ℕ) : ℝ) / 4 = 1 / (Nat.card T : ℝ) ^ 2 / 4 * (1 / 4 ^ k / 2) := by
      push_cast
      field_simp
    linarith

/-- On uniform outputs the test accepts with probability at most 1/32, by a union bound over all keys. -/
theorem scoreTest_rejects_uniform_distinct (P : V k → T → F2) (J : W → Prop) (A : View u k M → Key u) (η : ℝ)
    (η0 : 0 ≤ η) (hJ : (unif W).pr J = 1 / 4 - 2 * η) (hM : ((2 ^ u + 5 : ℕ) : ℝ) ≤ M * (η ^ 2 * 1)) :
    ((unif (Fin M → (T × T) × W)).ex fun ξ => (unif ((Fin M → DistinctTuple u k) × V M)).pr fun vw =>
      scoreTest P J A ξ (fun i => (vw.1 i).1, vw.2) = 1) ≤ 1 / 32 := by
  -- Regroup the randomness by sample.
  let E : (Fin M → ((DistinctTuple u k × F2) × T × T) × W) ≃
      (Fin M → (T × T) × W) × (Fin M → DistinctTuple u k) × V M :=
    ⟨fun ω => (fun r => ((ω r).1.2, (ω r).2), fun r => (ω r).1.1.1, fun r => (ω r).1.1.2),
      fun p r => (((p.2.1 r, p.2.2 r), (p.1 r).1), (p.1 r).2), fun _ => rfl, fun _ => rfl⟩
  refine (pr_unif_prod fun p : (Fin M → (T × T) × W) × (Fin M → DistinctTuple u k) × V M =>
    scoreTest P J A p.1 (fun i => (p.2.1 i).1, p.2.2) = 1).ge.trans ?_
  rw [← law_bijective E.bijective, pr_law]
  -- A fixed candidate scores below the threshold with probability at most 2^-(2^u + 5).
  have each (x : Key u) := pt_tail (Ω := ((DistinctTuple u k × F2) × T × T) × W) M (2 ^ u + 5)
    (fun o => ptSc P (meanAt P x o.1.1.1.1) o.1.1.2 o.1.2) (fun o => J o.2)
    η 1 η0 (Law.pr_le_one _ _) (by
      have a := pr_unif_fst (Ξ := W) fun o : (DistinctTuple u k × F2) × T × T => ptSc P (meanAt P x o.1.1.1) o.1.2 o.2
      have b := pr_unif_snd (Ξ := (DistinctTuple u k × F2) × T × T) J
      have c := uniform_output_counts_against_via (R := DistinctTuple u k) Subtype.val P x
      linarith) hM
  -- Take a union bound over the 2^(2^u) candidates.
  have un := Law.pr_exists_le_card_mul_const _ each
  have ck : Fintype.card (Key u) = 2 ^ 2 ^ u := by simp
  rw [ck] at un
  refine le_trans (Law.pr_mono _ fun ω q => ⟨A (fun i => ((E ω).2.1 i).1, (E ω).2.2), ?_⟩) (un.trans (le_of_eq ?_))
  rotate_left
  · unfold scoreTest at q
    split at q
    · next c => exact le_of_lt c
    · exact absurd q (by decide)
  · push_cast
    rw [pow_add]
    field_simp
    norm_num

/-- On true samples the test accepts when A finds the key, unless the key is too biased or scores too high. Each of
these has probability at most 1/32. -/
theorem scoreTest_accepts_real_distinct (P : V k → T → F2) (J : W → Prop) (A : View u k M → Key u) (η : ℝ) (η0 : 0 ≤ η)
    (hJ : (unif W).pr J = 1 / 4 - 2 * η)
    (hI : ∀ x : Key u, |AnyPredicate.bias x| ≤ 1 / 2 →
      (unif ((DistinctTuple u k × T) × T × T)).pr (CountsAgainstVia (R := DistinctTuple u k) Subtype.val P x x) ≤
        1 / 4 - 4 * η)
    (hM : ((5 : ℕ) : ℝ) ≤ M * (η ^ 2 * 1)) (hu : 7 ≤ u) :
    ((unif ((Fin M → DistinctTuple u k × T) × Key u)).pr fun ω => Found P (A (distinctView P ω.2 ω.1)) ω.2) ≤
    ((unif (Fin M → (T × T) × W)).ex fun ξ => (unif ((Fin M → DistinctTuple u k × T) × Key u)).pr fun ω =>
      scoreTest P J A ξ (distinctView P ω.2 ω.1) = 1) + (1 / 32 + 1 / 32) := by
  -- Regroup the randomness by sample.
  let E : Key u × (Fin M → ((DistinctTuple u k × T) × T × T) × W) ≃
      (Fin M → (T × T) × W) × (Fin M → DistinctTuple u k × T) × Key u :=
    ⟨fun ω => (fun r => ((ω.2 r).1.2, (ω.2 r).2), fun r => (ω.2 r).1.1, ω.1),
      fun p => (p.2.2, fun r => ((p.2.1 r, (p.1 r).1), (p.1 r).2)), fun _ => rfl, fun _ => rfl⟩
  have e1 := pr_unif_prod fun p : (Fin M → (T × T) × W) × (Fin M → DistinctTuple u k × T) × Key u =>
    scoreTest P J A p.1 (distinctView P p.2.2 p.2.1) = 1
  have e2 := pr_unif_snd (Ξ := Fin M → (T × T) × W) fun ω : (Fin M → DistinctTuple u k × T) × Key u =>
    Found P (A (distinctView P ω.2 ω.1)) ω.2
  refine e2.ge.trans (le_trans ?_ (add_le_add e1.le le_rfl))
  rw [← law_bijective E.bijective, pr_law, pr_law]
  -- The key is rarely too biased.
  have b1 : ((unif (Key u × (Fin M → ((DistinctTuple u k × T) × T × T) × W))).pr fun ω =>
      1 / 2 < |AnyPredicate.bias ω.1|) ≤ 1 / 32 := by
    refine (pr_unif_fst fun x : Key u => 1 / 2 < |AnyPredicate.bias x|).le.trans
      ((AnyPredicate.bias_bounds.1 u (1 / 2) (by norm_num)).trans ?_)
    have : (2 : ℝ) ^ 7 ≤ 2 ^ u := pow_le_pow_right₀ (by norm_num) hu
    refine one_div_le_one_div_of_le (by norm_num) ?_
    have e : (2 : ℝ) ^ u * (1 / 2) ^ 2 = 2 ^ u / 4 := by ring
    have e' : (2 : ℝ) ^ 7 = 128 := by norm_num
    linarith
  -- A key of small bias rarely reaches the threshold.
  have b2 : ((unif (Key u × (Fin M → ((DistinctTuple u k × T) × T × T) × W))).pr fun ω =>
      |AnyPredicate.bias ω.1| ≤ 1 / 2 ∧
      ptNum (fun r => J (ω.2 r).2) ≤ ptNum fun r => CountsAgainstVia Subtype.val P ω.1 ω.1 (ω.2 r).1) ≤ 1 / 32 := by
    rw [pr_unif_prod]
    refine Law.ex_le_const _ fun x => ?_
    by_cases g : |AnyPredicate.bias x| ≤ 1 / 2
    · have t := pt_tail (Ω := ((DistinctTuple u k × T) × T × T) × W) M 5 (fun o => J o.2)
          (fun o => CountsAgainstVia Subtype.val P x x o.1) η 1 η0 (Law.pr_le_one _ _) (by
        have a := pr_unif_fst (Ξ := W) (CountsAgainstVia (R := DistinctTuple u k) Subtype.val P x x)
        have b := pr_unif_snd (Ξ := (DistinctTuple u k × T) × T × T) J
        have c := hI x g
        linarith) hM
      exact (Law.pr_mono _ fun ω q => q.2).trans (t.trans (by norm_num))
    · rw [Law.pr_eq]
      refine Law.ex_le_const _ fun ω => ?_
      rw [ite_eq_right fun q => g q.1]
      norm_num
  -- Otherwise the test accepts whenever A finds the key.
  refine le_trans (Law.pr_mono _ fun ω q => ?_)
    ((Law.pr_or_le _ _ _).trans (add_le_add le_rfl ((Law.pr_or_le _ _ _).trans (add_le_add b1 b2))))
  by_cases g : |AnyPredicate.bias ω.1| ≤ 1 / 2
  · by_cases c : ptNum (fun r => J (ω.2 r).2) ≤ ptNum fun r => CountsAgainstVia Subtype.val P ω.1 ω.1 (ω.2 r).1
    · exact .inr (.inr ⟨g, c⟩)
    · refine .inl (ite_eq_left ?_)
      unfold candidateScore
      rw [meanAt_eq_of_found P q]
      exact not_le.1 c
  · exact .inr (.inl (not_le.1 g))

end

/-- If A found the key with probability above 7/8, then `scoreTest` would have an advantage above 3/4. -/
theorem pseudorandomness_hides_key_distinct : PseudorandomnessHidesKeyDistinct :=
  ⟨10, fun u k M s τ _ T _ _ P hR u7 hu hM big dec A hA => by
  have hk : k ≤ τ := by omega
  have c0 : 0 < Nat.card T := Nat.card_pos
  -- Put R = 2 · 4^k |T|². The threshold coin lies halfway between the rate 1/4 - 1/(4R) of the key and 1/4.
  have R0 : 0 < 2 * 4 ^ k * Nat.card T ^ 2 :=
    Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) (Nat.pow_pos c0)
  have sq : 256 * (2 * 4 ^ k * Nat.card T ^ 2) ^ 2 * (2 ^ u + 5) ≤ M := by
    have p := Nat.two_pow_pos u
    refine le_trans ((Nat.mul_le_mul_left _ (show 2 ^ u + 5 ≤ 16 * 2 ^ u by omega)).trans (le_of_eq ?_)) big
    rw [show 4 ^ k = 2 ^ (2 * k) from (Nat.pow_mul 2 2 k).symm]
    ring
  obtain ⟨W, _, _, J, hJ⟩ := exists_threshold_coin _ R0
  have low := fun x : Key u => key_scores_below_quarter_distinct P hR (by omega) x
  generalize 2 * 4 ^ k * Nat.card T ^ 2 = R at *
  -- There are enough samples for the Chernoff bounds on both sides.
  have r0 : (0 : ℝ) < R := Nat.cast_pos.2 R0
  have m1 : ((2 ^ u + 5 : ℕ) : ℝ) ≤ M * ((1 / (R : ℝ) / 16) ^ 2 * 1) := by
    generalize 2 ^ u + 5 = X at *
    have sq' : 256 * (R : ℝ) ^ 2 * X ≤ M := by exact_mod_cast sq
    have e : (X : ℝ) = 256 * (R : ℝ) ^ 2 * X * ((1 / (R : ℝ) / 16) ^ 2 * 1) := by
      field_simp
      ring
    exact e.trans_le (mul_le_mul_of_nonneg_right sq' (by positivity))
  have m2 : ((5 : ℕ) : ℝ) ≤ M * ((1 / (R : ℝ) / 16) ^ 2 * 1) := le_trans (Nat.cast_le.2 (Nat.le_add_left _ _)) m1
  have η0 : (0 : ℝ) ≤ 1 / (R : ℝ) / 16 := by positivity
  have hJ' : (unif W).pr J = 1 / 4 - 2 * (1 / (R : ℝ) / 16) := by linarith
  -- So the test rarely accepts uniform outputs, and accepts true ones almost whenever A finds the key.
  have nl := scoreTest_rejects_uniform_distinct P J A _ η0 hJ' m1
  have rl := scoreTest_accepts_real_distinct P J A _ η0 hJ' (fun x g => by have := low x g; linarith) m2 (by omega)
  -- But it is a small circuit, so its advantage is at most 3/4.
  have circ (ξ : Fin M → (T × T) × W) : HasCirc (scoreTest P J A ξ) (s + 2 ^ (10 * τ + 10)) :=
    ((HasCirc.share hA (hasCirc_fun_of_candidateScore hu hk hM P (fun r => (ξ r).1) fun z =>
      if z < ptNum fun r => J (ξ r).2 then 1 else 0)).mono
      (Nat.add_le_add_left (raise_exponent _ le_rfl) s)).congr fun _ => rfl
  have d := Law.ex_le_const (unif (Fin M → (T × T) × W)) fun ξ => dec _ (circ ξ)
  rw [Law.ex_sub] at d
  linarith⟩

end DistinctPositions
