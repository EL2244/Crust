import ThreeXors.AnyPredicate.ToParities.BestCandidateCircuit
import ThreeXors.ThreeObjects.InvertingToDistinguishing.BiasOfKey
import ThreeXors.ThreeObjects.InvertingToDistinguishing.ReadingKeysAndSamples

/-! # Pseudorandom samples hide the key

For a randomized predicate with non-constant mean and enough samples, pseudorandomness makes the key hard to find
(`testSt`). Noticeably less than a quarter of the true samples count against the key, while on uniform outputs no
candidate does much better than a quarter. So the distinguisher runs the circuit that finds keys, and compares the score
of its answer with a random threshold between the two.

The main theorem does not need this file. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace NoisyPredicate
open Pke KeySearch Finset Classical
open AnyPredicate (Hyperedge)

/-- A coin whose probability is a little below 1/4. The threshold is the number of times that it comes up in M
tosses. -/
theorem exists_threshold_coin (R : ℕ) (h : 0 < R) :
    ∃ (W : Type) (_ : Finite W) (_ : Nonempty W) (J : W → Prop), (unif W).pr J = 1 / 4 - 1 / (R : ℝ) / 8 := by
  obtain ⟨N, hN⟩ : ∃ N, N + 1 = 2 * R := ⟨2 * R - 1, by omega⟩
  refine ⟨Fin 4 × Fin (N + 1), inferInstance, inferInstance, fun w => w.1 = 0 ∧ ¬w.2 = 0, ?_⟩
  have r0 : (0 : ℝ) < R := Nat.cast_pos.2 h
  rw [pr_unif_and (fun a : Fin 4 => a = 0) fun b : Fin (N + 1) => ¬b = 0, Law.pr_not, pr_unif_eq, pr_unif_eq,
    Fintype.card_fin, Fintype.card_fin, hN]
  push_cast
  field_simp
  ring

section
variable {u k M : ℕ} {T W : Type} [Finite T] [Nonempty T] [Finite W] [Nonempty W]

/-- For a key of bias at most 1/2, a sample counts against the key itself with probability noticeably below 1/4. The
reason is that on some input the mean of P is far from 1/2, and that input occurs often. -/
theorem key_scores_below_quarter (P : V k → T → F2) (h : Reads P) (x : Key u) (hx : |AnyPredicate.bias x| ≤ 1 / 2) :
    (unif ((Hyperedge u k × T) × T × T)).pr (CountsAgainst P x x) ≤
      1 / 4 - 1 / ((4 ^ k * Nat.card T ^ 2 : ℕ) : ℝ) / 4 := by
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
  -- That input occurs with probability at least 4^-k, and there the variance of the output is below 1/4.
  have sh := AnyPredicate.bias_bounds.2.2 u k x w hx
  rw [pr_countsAgainst]
  refine le_trans
    (Law.ex_mono (ψ := fun a => 1 / 4 - 1 / (Nat.card T : ℝ) ^ 2 / 4 * if (fun i => x (a i)) = w then (1 : ℝ) else 0) _
      fun a => ?_) ?_
  · have z : (meanAt P x a - meanAt P x a) ^ 2 = 0 := by ring
    by_cases q : (fun i => x (a i)) = w
    · have e : meanAt P x a = mean P w := congrArg (mean P) q
      rw [ite_eq_left q, z, e]; linarith
    · have := sq_nonneg (meanAt P x a - 1 / 2)
      rw [ite_eq_right q, z]; linarith
  · rw [Law.ex_sub, Law.ex_const, Law.ex_const_mul, ← Law.pr_eq]
    have m := mul_le_mul_of_nonneg_left sh (show (0 : ℝ) ≤ 1 / (Nat.card T : ℝ) ^ 2 / 4 by positivity)
    have e : 1 / ((4 ^ k * Nat.card T ^ 2 : ℕ) : ℝ) / 4 = 1 / (Nat.card T : ℝ) ^ 2 / 4 * (1 / 4 ^ k) := by
      push_cast
      field_simp
    linarith

/-- A candidate that counts as the key predicts the same means. -/
theorem meanAt_eq_of_found (P : V k → T → F2) {x' x : Key u} (h : Found P x' x) : meanAt P x' = meanAt P x := by
  rcases h with rfl | ⟨e, rfl⟩
  · rfl
  · exact funext fun a => e fun l => x (a l)

/-- The distinguisher. It accepts if the key that A finds scores below the number of tosses in which the coin J comes
up. The argument ξ holds the coins for the score and those tosses. -/
def scoreTest (P : V k → T → F2) (J : W → Prop) (A : View u k M → Key u) (ξ : Fin M → (T × T) × W) (vw : View u k M) :
    F2 :=
  if candidateScore P (fun r => (ξ r).1) vw (A vw) < ptNum fun r => J (ξ r).2 then 1 else 0

/-- On uniform outputs the test accepts with probability at most 1/32, by a union bound over all keys. -/
theorem scoreTest_rejects_uniform (P : V k → T → F2) (J : W → Prop) (A : View u k M → Key u) (η : ℝ) (η0 : 0 ≤ η)
    (hJ : (unif W).pr J = 1 / 4 - 2 * η) (hM : ((2 ^ u + 5 : ℕ) : ℝ) ≤ M * (η ^ 2 * 1)) :
    ((unif (Fin M → (T × T) × W)).ex fun ξ => (unif (View u k M)).pr fun vw => scoreTest P J A ξ vw = 1) ≤ 1 / 32 := by
  -- Regroup the randomness by sample.
  let E : (Fin M → ((Hyperedge u k × F2) × T × T) × W) ≃ (Fin M → (T × T) × W) × View u k M :=
    ⟨fun ω => (fun r => ((ω r).1.2, (ω r).2), fun r => (ω r).1.1.1, fun r => (ω r).1.1.2),
      fun p r => (((p.2.1 r, p.2.2 r), (p.1 r).1), (p.1 r).2), fun _ => rfl, fun _ => rfl⟩
  refine (pr_unif_prod fun p : (Fin M → (T × T) × W) × View u k M => scoreTest P J A p.1 p.2 = 1).ge.trans ?_
  rw [← law_bijective E.bijective, pr_law]
  -- A fixed candidate scores below the threshold with probability at most 2^-(2^u + 5).
  have each (x : Key u) := pt_tail (Ω := ((Hyperedge u k × F2) × T × T) × W) M (2 ^ u + 5)
    (fun o => ptSc P (meanAt P x o.1.1.1) o.1.1.2 o.1.2) (fun o => J o.2)
    η 1 η0 (Law.pr_le_one _ _) (by
      have a := pr_unif_fst (Ξ := W) fun o : (Hyperedge u k × F2) × T × T => ptSc P (meanAt P x o.1.1) o.1.2 o.2
      have b := pr_unif_snd (Ξ := (Hyperedge u k × F2) × T × T) J
      have c := uniform_output_counts_against P x
      linarith) hM
  -- Take a union bound over the 2^(2^u) candidates.
  have un := Law.pr_exists_le_card_mul_const _ each
  have ck : Fintype.card (Key u) = 2 ^ 2 ^ u := by simp
  rw [ck] at un
  refine le_trans (Law.pr_mono _ fun ω q => ⟨A (E ω).2, ?_⟩) (un.trans (le_of_eq ?_))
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
theorem scoreTest_accepts_real (P : V k → T → F2) (J : W → Prop) (A : View u k M → Key u) (η : ℝ) (η0 : 0 ≤ η)
    (hJ : (unif W).pr J = 1 / 4 - 2 * η)
    (hI : ∀ x : Key u, |AnyPredicate.bias x| ≤ 1 / 2 →
      (unif ((Hyperedge u k × T) × T × T)).pr (CountsAgainst P x x) ≤ 1 / 4 - 4 * η)
    (hM : ((5 : ℕ) : ℝ) ≤ M * (η ^ 2 * 1)) (hu : 7 ≤ u) :
    ((unif ((Fin M → Hyperedge u k × T) × Key u)).pr fun ω => Found P (A (view P ω.2 ω.1)) ω.2) ≤
    ((unif (Fin M → (T × T) × W)).ex fun ξ => (unif ((Fin M → Hyperedge u k × T) × Key u)).pr fun ω =>
      scoreTest P J A ξ (view P ω.2 ω.1) = 1) + (1 / 32 + 1 / 32) := by
  -- Regroup the randomness by sample.
  let E : Key u × (Fin M → ((Hyperedge u k × T) × T × T) × W) ≃
      (Fin M → (T × T) × W) × (Fin M → Hyperedge u k × T) × Key u :=
    ⟨fun ω => (fun r => ((ω.2 r).1.2, (ω.2 r).2), fun r => (ω.2 r).1.1, ω.1),
      fun p => (p.2.2, fun r => ((p.2.1 r, (p.1 r).1), (p.1 r).2)), fun _ => rfl, fun _ => rfl⟩
  have e1 := pr_unif_prod fun p : (Fin M → (T × T) × W) × (Fin M → Hyperedge u k × T) × Key u =>
    scoreTest P J A p.1 (view P p.2.2 p.2.1) = 1
  have e2 := pr_unif_snd (Ξ := Fin M → (T × T) × W) fun ω : (Fin M → Hyperedge u k × T) × Key u =>
    Found P (A (view P ω.2 ω.1)) ω.2
  refine e2.ge.trans (le_trans ?_ (add_le_add e1.le le_rfl))
  rw [← law_bijective E.bijective, pr_law, pr_law]
  -- The key is rarely too biased.
  have b1 : ((unif (Key u × (Fin M → ((Hyperedge u k × T) × T × T) × W))).pr fun ω => 1 / 2 < |AnyPredicate.bias ω.1|) ≤
      1 / 32 := by
    refine (pr_unif_fst fun x : Key u => 1 / 2 < |AnyPredicate.bias x|).le.trans
      ((AnyPredicate.bias_bounds.1 u (1 / 2) (by norm_num)).trans ?_)
    have : (2 : ℝ) ^ 7 ≤ 2 ^ u := pow_le_pow_right₀ (by norm_num) hu
    refine one_div_le_one_div_of_le (by norm_num) ?_
    have e : (2 : ℝ) ^ u * (1 / 2) ^ 2 = 2 ^ u / 4 := by ring
    have e' : (2 : ℝ) ^ 7 = 128 := by norm_num
    linarith
  -- A key of small bias rarely reaches the threshold.
  have b2 : ((unif (Key u × (Fin M → ((Hyperedge u k × T) × T × T) × W))).pr fun ω => |AnyPredicate.bias ω.1| ≤ 1 / 2 ∧
      ptNum (fun r => J (ω.2 r).2) ≤ ptNum fun r => CountsAgainst P ω.1 ω.1 (ω.2 r).1) ≤ 1 / 32 := by
    rw [pr_unif_prod]
    refine Law.ex_le_const _ fun x => ?_
    by_cases g : |AnyPredicate.bias x| ≤ 1 / 2
    · have t := pt_tail (Ω := ((Hyperedge u k × T) × T × T) × W) M 5 (fun o => J o.2)
          (fun o => CountsAgainst P x x o.1) η 1 η0 (Law.pr_le_one _ _) (by
        have a := pr_unif_fst (Ξ := W) (CountsAgainst P x x)
        have b := pr_unif_snd (Ξ := (Hyperedge u k × T) × T × T) J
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
  · by_cases c : ptNum (fun r => J (ω.2 r).2) ≤ ptNum fun r => CountsAgainst P ω.1 ω.1 (ω.2 r).1
    · exact .inr (.inr ⟨g, c⟩)
    · refine .inl (ite_eq_left ?_)
      unfold candidateScore
      rw [meanAt_eq_of_found P q]
      exact not_le.1 c
  · exact .inr (.inl (not_le.1 g))

end

/-- If A found the key with probability above 7/8, then `scoreTest` would have an advantage above 3/4. -/
theorem testSt : PseudorandomnessHidesKey := ⟨10, fun u k M s τ T _ _ P hR u7 hu hk hM big dec A hA => by
  -- Put R = 4^k |T|². The threshold coin lies halfway between the rate 1/4 - 1/(4R) of the key and 1/4.
  have c0 : 0 < Nat.card T := Nat.card_pos
  have R0 : 0 < 4 ^ k * Nat.card T ^ 2 := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos c0)
  have sq : 256 * (4 ^ k * Nat.card T ^ 2) ^ 2 * (2 ^ u + 5) ≤ M := by
    have p := Nat.two_pow_pos u
    refine le_trans ((Nat.mul_le_mul_left _ (show 2 ^ u + 5 ≤ 16 * 2 ^ u by omega)).trans (le_of_eq ?_)) big
    rw [show 4 ^ k = 2 ^ (2 * k) from (Nat.pow_mul 2 2 k).symm]
    ring
  obtain ⟨W, _, _, J, hJ⟩ := exists_threshold_coin _ R0
  have low := fun x : Key u => key_scores_below_quarter P hR x
  generalize 4 ^ k * Nat.card T ^ 2 = R at *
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
  have nl := scoreTest_rejects_uniform P J A _ η0 hJ' m1
  have rl := scoreTest_accepts_real P J A _ η0 hJ' (fun x g => by have := low x g; linarith) m2 u7
  -- But it is a small circuit, so its advantage is at most 3/4.
  have circ (ξ : Fin M → (T × T) × W) : HasCirc (scoreTest P J A ξ) (s + 2 ^ (10 * τ + 10)) :=
    ((HasCirc.share hA (hasCirc_fun_of_candidateScore hu hk hM P (fun r => (ξ r).1) fun z =>
      if z < ptNum fun r => J (ξ r).2 then 1 else 0)).mono
      (Nat.add_le_add_left (raise_exponent _ le_rfl) s)).congr fun _ => rfl
  have d : ((unif (Fin M → (T × T) × W)).ex fun ξ => (unif ((Fin M → Hyperedge u k × T) × Key u)).pr fun ω =>
        scoreTest P J A ξ (view P ω.2 ω.1) = 1) -
      ((unif (Fin M → (T × T) × W)).ex fun ξ => (unif (View u k M)).pr fun vw => scoreTest P J A ξ vw = 1) ≤ 3 / 4 :=
    (abs_le.1 (Indist.prob dec (unif (Fin M → (T × T) × W)) circ)).2
  linarith⟩

end NoisyPredicate
