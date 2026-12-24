import Homomorphic.Construction
import Homomorphic.Decision
import Shared.Cryptography.Noise.Elimination

/-! # Checks on the definitions -/

noncomputable section
namespace Homomorphic.Sanity
open Complexity Cryptography Filter Finset Matrix Real Shared

/-- A guess that ignores the secret almost never recovers it. -/
theorem blind_guess_fails {n : ℕ} (k : ℕ) (guess : Str n) : (unif (Str n)).pr (Recovers k guess) ≤ 2 / 2 ^ n := by
  refine (Law.pr_le_add _ (F := (· = guess)) (G := (· = guess + 1)) fun s found => ?_).trans_eq (by simp [pr_unif_eq]; ring)
  exact found.imp Eq.symm fun h => by rw [h.2, add_add_cancel_right]

/-- At the noise rate `1/2` the label is a fair coin. -/
theorem sample_noise_half {n : ℕ} (k : ℕ) (s : Str n) : sample k (1 / 2) s = (fixedWeight n k).prod (unif F2) := by
  rw [sample, bernoulliBit_half]
  exact Law.bind_congr (fixedWeight n k) fun a => law_comp (law_add_left (a ⬝ᵥ s)) fun y => (a, y)

theorem hardToRecover_noise_half {n : ℕ} (two : 2 ≤ n) (k q S : ℕ) : HardToRecover k n q (1 / 2) S (1 / 2) := by
  intro A _
  simp only [sample_noise_half]
  refine (Law.ex_comm _ _ _).trans_le (Law.ex_le_const _ fun x => (blind_guess_fails k (A x)).trans ?_)
  rw [div_le_iff₀ (by positivity)]
  linarith [pow_le_pow_right₀ (one_le_two (α := ℝ)) two]

/-- The three definitions of hardness can be met: they hold when the labels are pure noise. -/
theorem hard_at_noise_half (k : ℕ) (q : ℕ → ℕ) :
    SparseLPN k q (fun _ => 1 / 2) ∧ SubexponentialSparseLPN k q (fun _ => 1 / 2) ∧ DecisionSparseLPN k q fun _ => 1 / 2 := by
  refine ⟨⟨1 / 2, by norm_num, fun _ => (eventually_ge_powersOfTwo 2).mono fun n two => hardToRecover_noise_half two _ _ _⟩,
    ⟨1 / 2, by norm_num, 1, one_pos, (eventually_ge_powersOfTwo 2).mono fun n two => hardToRecover_noise_half two _ _ _⟩,
    0, one_pos, fun _ => .of_forall fun n => ?_⟩
  simp only [sample_noise_half, Law.bind_const]
  exact .refl _

/-- Look for the row among the samples, and copy its label. -/
def lookUp {n q : ℕ} (x : (Fin q → Str n × F2) × Str n) : F2 := if ∃ i, x.1 i = (x.2, 1) then 1 else 0

/-- With `L` times as many samples as there are rows, this errs only if the row is missing or has a noisy label. -/
theorem predictionError_lookUp {k n : ℕ} {η c : ℝ} (fits : k ≤ n) (quiet : η ≤ c) (nonneg : 0 ≤ c) (L : ℕ) :
    predictionError k η (lookUp (n := n) (q := L * n.choose k)) ≤ exp (-L) + L * c := by
  have rows : (1 : ℝ) ≤ n.choose k := by exact_mod_cast Nat.choose_pos fits
  simp only [predictionError, withSamples, Law.ex_bind, Law.ex_map]
  refine Law.ex_le_const _ fun s => (Law.ex_comm _ _ _).trans_le (Law.ex_le_const_support _ fun a mem => ?_)
  have mass : (fixedWeight n k).pr (· = a) = 1 / n.choose k :=
    (mass_fixedWeight fits a).trans (ite_eq_left ((mem_support_fixedWeight fits).1 mem))
  refine (Law.pr_le_add ((sample k η s).iid _) (E := fun x => lookUp (x, a) ≠ a ⬝ᵥ s) (F := fun x => ∀ i, (x i).1 ≠ a)
    (G := fun x => ∃ i, (x i).1 = a ∧ (x i).2 ≠ a ⬝ᵥ s) fun x wrong => ?_).trans (add_le_add ?_ ?_)
  · by_contra right
    push Not at right
    obtain ⟨⟨i, found⟩, exact⟩ := right
    refine wrong ?_
    unfold lookUp
    split_ifs with one
    · obtain ⟨j, hj⟩ := one
      exact (congrArg Prod.snd hj).symm.trans (exact j (congrArg Prod.fst hj))
    · rw [← exact i found]
      exact ((F2.eq_zero_or_one (x i).2).resolve_right fun h => one ⟨i, Prod.ext found h⟩).symm
  · have missed : ((sample k η s).pr fun y => y.1 ≠ a) = 1 - 1 / n.choose k := by
      rw [← mass, ← Law.pr_not, sample, Law.pr_bind, Law.pr]
      exact Law.ex_congr _ fun a' => by by_cases same : a' = a <;> simp [same]
    rw [(sample k η s).pr_iid_forall fun y => y.1 ≠ a, missed, Fintype.card_fin]
    calc _ ≤ exp (-(1 / n.choose k)) ^ (L * n.choose k) :=
          pow_le_pow_left₀ (sub_nonneg.2 (div_le_one_of_le₀ rows (by positivity))) (by linarith [add_one_le_exp (-(1 / n.choose k : ℝ))]) _
      _ = _ := by rw [← exp_nat_mul]; push_cast; congr 1; field_simp
  · have noisy : ((sample k η s).pr fun y => y.1 = a ∧ y.2 ≠ a ⬝ᵥ s) ≤ 1 / n.choose k * c := by
      rw [← mass, sample, Law.pr_bind, Law.pr, ← Law.ex_mul_const]
      refine Law.ex_mono _ fun a' => ?_
      by_cases same : a' = a
      · simpa [same] using pr_noisy_le quiet nonneg
      · simp [same]
    refine (Law.pr_exists_le_card_mul_const _ fun i =>
      (Law.pr_pi_apply (fun _ => sample k η s) i fun y => y.1 = a ∧ y.2 ≠ a ⬝ᵥ s).trans_le noisy).trans_eq ?_
    rw [Fintype.card_fin]
    push_cast
    field_simp

/-- The definition of hardness can fail: `n ^ (k + 1)` samples give the secret away at any noise rate that tends to 0. -/
theorem easy_with_many_samples {k : ℕ} {η : ℕ → ℝ} (three : 3 ≤ k) (quiet : Tendsto η powersOfTwo (nhds 0)) :
    ¬SparseLPN k (· ^ (k + 1)) η := by
  rintro ⟨σ, below, hard⟩
  have gap : 0 < (1 - σ) / 10 := by linarith
  obtain ⟨L, found⟩ := ((tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds gap)).exists
  obtain ⟨p, poly, size⟩ := exists_size_secretOfPredictor
  obtain ⟨p', poly', look⟩ := exists_circuit_size (fun a (x : (Fin a.2 → Str a.1 × F2) × Str a.1) => lookUp x) (by unfold lookUp; ptime)
  obtain ⟨c, bound⟩ := (poly.comp (show PolyBounded fun n => n ^ (k + 1) + p' (n ^ (k + 1)) from
    .add (by fun_prop) (poly'.comp (by fun_prop)))).exists_le_pow
  have votes := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds gap)
  have rate : 0 < min (1 / 16) ((1 - σ) / 10 / (L + 1)) := lt_min (by norm_num) (by positivity)
  have : powersOfTwo.NeBot := map_neBot
  obtain ⟨n, hard, quiet, votes, large⟩ := ((hard c).and <| (quiet.eventually (gt_mem_nhds rate)).and <|
    (votes.filter_mono powersOfTwo_le_atTop).and (eventually_ge_powersOfTwo (5 * k + L + 40))).exists
  have few : L * n.choose k + n ^ 3 ≤ n ^ (k + 1) := by
    have := Nat.mul_le_mul_left L (Nat.choose_le_pow n k)
    have := Nat.pow_le_pow_right (show 0 < n by omega) three
    have := Nat.mul_le_mul_right (n ^ k) (show L + 1 ≤ n by omega)
    rw [pow_succ' n k]
    linarith
  have wide : n ≤ n ^ (k + 1) := Nat.le_self_pow k.succ_ne_zero n
  obtain ⟨i, success⟩ := exists_position (Q := n ^ 3) three (by omega) (quiet.le.trans (min_le_left _ _))
    (lookUp (n := n) (q := L * n.choose k))
  have := hard.fewer (by simpa using few) ((size n (n ^ 3) _ _ _ i (by omega) (by omega)
    ((look n (L * n.choose k) _ wide (by omega)).mono (Nat.le_add_left _ _))).mono (bound n (by omega)))
  have error := predictionError_lookUp (k := k) (n := n) (by omega) (quiet.le.trans (min_le_right _ _)) (by positivity) L
  have : L * ((1 - σ) / 10 / (L + 1)) ≤ (1 - σ) / 10 := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    linarith
  have : n * exp (-((n ^ 3 : ℕ) * (k / n / 40))) ≤ (n : ℝ) ^ 1 * exp (-n) := by
    have : (40 : ℝ) ≤ n := by exact_mod_cast (by omega : 40 ≤ n)
    have : (3 : ℝ) ≤ k := by exact_mod_cast three
    rw [pow_one]
    gcongr
    push_cast
    field_simp
    nlinarith
  simp only [Function.comp] at found votes
  linarith

/-- The number of labels that disagree with a guess. -/
def misses {n q : ℕ} (x : Fin q → Str n × F2) (guess : Str n) : ℕ := #{i | (x i).2 ≠ (x i).1 ⬝ᵥ guess}

/-- A guess that fits the samples at least as well as the secret predicts new labels. -/
theorem predictionError_of_fits {k n q : ℕ} {η α : ℝ} (nonneg : 0 ≤ α) (quiet : η ≤ α / 4) {G : (Fin q → Str n × F2) → Str n}
    (fits : ∀ s, ∀ x ∈ ((sample k η s).iid (Fin q)).support, misses x (G x) ≤ misses x s) :
    predictionError k η (fun y : (Fin q → Str n × F2) × Str n => y.2 ⬝ᵥ G y.1) ≤ α + (2 ^ n + 1) * exp (-(2 * q * (α / 4) ^ 2)) := by
  simp only [predictionError, withSamples, Law.ex_bind, Law.ex_map]
  refine Law.ex_le_const _ fun s => ?_
  let error (g : Str n) := (fixedWeight n k).pr fun a => a ⬝ᵥ g ≠ a ⬝ᵥ s
  have noise : ((sample k η s).pr fun y => y.2 ≠ y.1 ⬝ᵥ s) ≤ α / 4 := by simpa [sample] using pr_noisy_le quiet (by positivity)
  have noisy := Law.hoeffding_count_upper (fun _ : Fin q => sample k η s) univ (fun _ y => y.2 ≠ y.1 ⬝ᵥ s) (ε := α / 4)
    (fun _ _ => noise) (by positivity)
  have lucky (g : Str n) : (((sample k η s).iid (Fin q)).pr fun x => α < error g ∧ (misses x g : ℝ) ≤ q * (3 * α / 4 - α / 4)) ≤
      exp (-(2 * q * (α / 4) ^ 2)) := by
    by_cases far : α < error g
    · have split : error g ≤ ((sample k η s).pr fun y => y.2 ≠ y.1 ⬝ᵥ g) + (sample k η s).pr fun y => y.2 ≠ y.1 ⬝ᵥ s := by
        refine le_of_eq_of_le ?_ (Law.pr_le_add _ (E := fun y => y.1 ⬝ᵥ g ≠ y.1 ⬝ᵥ s) fun y differ => ?_)
        · simp only [error, sample, Law.pr_eq, Law.ex_bind, Law.ex_map]
          exact Law.ex_congr _ fun a => (Law.ex_const _ _).symm
        · exact (ne_or_eq y.2 (y.1 ⬝ᵥ g)).imp_right fun (same : y.2 = y.1 ⬝ᵥ g) => by rwa [same]
      have := Law.hoeffding_count_lower (fun _ : Fin q => sample k η s) univ (fun _ y => y.2 ≠ y.1 ⬝ᵥ g) (p := 3 * α / 4) (ε := α / 4)
        (fun _ _ => by linarith) (by positivity)
      rw [card_fin] at this
      exact (Law.pr_mono _ fun x h => h.2).trans this
    · simp [far, exp_nonneg]
  rw [card_fin] at noisy
  refine (Law.ex_le_add_pr _ (bad := fun x => α < error (G x)) nonneg (fun _ => Law.pr_le_one _ _) fun x => not_lt.1).trans
    (add_le_add le_rfl ?_)
  refine (Law.pr_mono_support _ fun x mem bad => ?_).trans ((Law.pr_or_le _ _ _).trans
    ((add_le_add (Law.pr_exists_le_card_mul_const _ lucky) noisy).trans_eq (by simp; ring)))
  refine (le_total (misses x s : ℝ) (q * (α / 4 + α / 4))).imp (fun few => ⟨G x, bad, ?_⟩) id
  have : (misses x (G x) : ℝ) ≤ misses x s := by exact_mod_cast fits s x mem
  linarith

/-- With `2 ⌊n ^ b⌋` samples, `b > 1` and a noise rate that tends to 0, such a guess leads to the secret by Lemma 9.1. -/
theorem recovers_of_fits : ∃ p, PolyBounded p ∧ ∀ {k : ℕ} {b σ : ℝ} {η : ℕ → ℝ}, 3 ≤ k → 1 < b → σ < 1 →
    Tendsto η powersOfTwo (nhds 0) → ∀ᶠ n : ℕ in powersOfTwo, ∀ (G : (Fin ⌊(n : ℝ) ^ b⌋₊ → Str n × F2) → Str n) (S : ℕ),
      (∀ s, ∀ x ∈ ((sample k (η n) s).iid _).support, misses x (G x) ≤ misses x s) → n ≤ S → ⌊(n : ℝ) ^ b⌋₊ ≤ S → HasCirc G S →
        ¬HardToRecover k n (2 * ⌊(n : ℝ) ^ b⌋₊) (η n) (p S) σ := by
  obtain ⟨p, poly, size⟩ := exists_size_secretOfPredictor
  refine ⟨fun S => p (S + 2 * S), poly.comp (by fun_prop), fun {k b σ η} three superlinear below quiet => ?_⟩
  obtain ⟨α, pos, small, gap⟩ : ∃ α : ℝ, 0 < α ∧ α ≤ 1 / 4 ∧ 10 * α ≤ 1 - σ :=
    ⟨min (1 / 4) ((1 - σ) / 10), lt_min (by norm_num) (by linarith), min_le_left _ _, by linarith [min_le_right (1 / 4) ((1 - σ) / 10)]⟩
  have hk : (0 : ℝ) < k := by positivity
  have votes : ∀ᶠ n : ℕ in atTop, n * exp (-(⌊(n : ℝ) ^ b⌋₊ * (k / n / 40))) ≤ α := by growth
  have guesses : ∀ᶠ n : ℕ in atTop, (2 ^ n + 1) * exp (-(2 * ⌊(n : ℝ) ^ b⌋₊ * (α / 4) ^ 2)) ≤ α := by growth
  filter_upwards [quiet.eventually (gt_mem_nhds (show 0 < α / 4 by positivity)), votes.filter_mono powersOfTwo_le_atTop,
    guesses.filter_mono powersOfTwo_le_atTop, eventually_ge_powersOfTwo (5 * k)] with n quiet votes guesses wide G S fits hn hm circ hard
  obtain ⟨i, success⟩ := exists_position (Q := ⌊(n : ℝ) ^ b⌋₊) three wide (η := η n) (by linarith)
    fun y : (Fin ⌊(n : ℝ) ^ b⌋₊ → Str n × F2) × Str n => y.2 ⬝ᵥ G y.1
  have := hard.fewer (by simp [two_mul]) (size n ⌊(n : ℝ) ^ b⌋₊ (S + 2 * S) _ _ i (by omega) (by omega)
    ((ringCirc_F2.dotProduct (IsProj.id.snd.hasCirc (s := 0)) (circ.comp_proj IsProj.id.fst)).mono (by simp; omega)))
  linarith [predictionError_of_fits pos.le quiet.le fits]

/-- The assumption is about computation: at the parameters of Theorem 3.1, a large enough circuit recovers the secret. -/
theorem samples_determine_secret {k : ℕ} {μ : ℚ} {σ : ℝ} (three : 3 ≤ k) (pos : 0 < μ) (lt : μ < 1) (below : σ < 1) :
    ∀ᶠ n : ℕ in powersOfTwo, ∃ S,
      ¬HardToRecover k n (2 * ⌊(n : ℝ) ^ sampleExponent k μ⌋₊) ((n : ℝ) ^ (-μ : ℝ) / logb 2 n ^ 16) S σ := by
  obtain ⟨p, -, recovers⟩ := recovers_of_fits
  have pos : (0 : ℝ) < μ := by exact_mod_cast pos
  have quiet : Tendsto (fun n : ℕ => (n : ℝ) ^ (-μ : ℝ) / logb 2 n ^ 16) atTop (nhds 0) := by growth
  refine (recovers three (one_lt_sampleExponent three lt) below (quiet.mono_left powersOfTwo_le_atTop)).mono fun n recovers => ?_
  choose G _ best using fun x : Fin ⌊(n : ℝ) ^ sampleExponent k μ⌋₊ → Str n × F2 => exists_min_image univ (misses x) univ_nonempty
  exact ⟨_, recovers G _ (fun s x _ => best x s (mem_univ s)) (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
    ((HasCirc.table G).mono ((le_max_right _ _).trans (le_max_right _ _)))⟩

/-- Without noise, Gaussian elimination finds a guess that fits all the samples. -/
theorem elimination_recovers {k : ℕ} {μ : ℚ} (three : 3 ≤ k) (lt : μ < 1) :
    ¬SparseLPN k (fun n => 2 * ⌊(n : ℝ) ^ sampleExponent k μ⌋₊) fun _ => 0 := by
  rintro ⟨σ, below, hard⟩
  obtain ⟨p, poly, recovers⟩ := recovers_of_fits
  have superlinear := one_lt_sampleExponent three lt
  generalize sampleExponent k μ = b at *
  obtain ⟨a, above⟩ := exists_nat_gt b
  obtain ⟨c, bound⟩ := (poly.comp (show PolyBounded fun n => 21 * (n ^ a) ^ 5 + 2 * n * n ^ a from by fun_prop)).exists_le_pow
  have rows : ∀ᶠ n : ℕ in atTop, ⌊(n : ℝ) ^ b⌋₊ ≤ n ^ a ∧ n ≤ n ^ a := by growth
  have : powersOfTwo.NeBot := map_neBot
  obtain ⟨n, hard, recovers, ⟨rows, columns⟩, two⟩ := ((hard c).and <| (recovers three superlinear below tendsto_const_nhds).and <|
    (rows.filter_mono powersOfTwo_le_atTop).and (eventually_ge_powersOfTwo 2)).exists
  let A (x : Fin ⌊(n : ℝ) ^ b⌋₊ → Str n × F2) : Matrix _ _ F2 := .of fun i => (x i).1
  refine recovers (fun x => Noise.generalizedInverse (A x) *ᵥ fun i => (x i).2) _ (fun s x mem => ?_) ?_ ?_ ?_
    (hard.smaller (bound n two))
  · have exact : (fun i => (x i).2) = A x *ᵥ s := funext fun i => by
      obtain ⟨row, -, label⟩ := Law.mem_support_bind.1 (Law.mem_support_pi.1 mem i)
      rw [bernoulliBit, coin_zero] at label
      simp at label
      simp [A, mulVec, label]
    have solves : A x *ᵥ Noise.generalizedInverse (A x) *ᵥ A x *ᵥ s = A x *ᵥ s := by
      rw [mulVec_mulVec, mulVec_mulVec, Noise.mul_generalizedInverse_mul]
    refine card_le_card fun i wrong => ?_
    rw [exact] at wrong
    simp only [mem_filter, mem_univ, true_and] at wrong ⊢
    exact fun right => wrong (right.trans (congrFun solves i).symm)
  · nlinarith [Nat.le_self_pow (n := 5) (by norm_num) (n ^ a)]
  · nlinarith [Nat.le_self_pow (n := 5) (by norm_num) (n ^ a)]
  · refine (ringCirc_F2.mulVec ((Noise.hasCirc_generalizedInverse (n := n ^ a) ringCirc_F2 (IsProj.op (fun x _ => x⁻¹) .id .id)
      (by simpa) (by simpa)).comp_proj (Noise.isProj_matrix fun i j => by simp only [A, of_apply]; fun_prop))
      (IsProj.hasCirc (s := 0) (by fun_prop))).mono ?_
    simp only [Fintype.card_fin]
    nlinarith

/-- The three definitions of hardness fail without noise, at the number of samples of Theorem 3.1. -/
theorem easy_without_noise {k : ℕ} {μ : ℚ} (three : 3 ≤ k) (lt : μ < 1) :
    let q (n : ℕ) := 2 * ⌊(n : ℝ) ^ sampleExponent k μ⌋₊
    ¬SparseLPN k q (fun _ => 0) ∧ ¬SubexponentialSparseLPN k q (fun _ => 0) ∧ ¬DecisionSparseLPN k q fun _ => 0 := by
  have easy := elimination_recovers three lt
  have superlinear := one_lt_sampleExponent three lt
  generalize sampleExponent k μ = b at *
  obtain ⟨a, above⟩ := exists_nat_gt b
  refine ⟨easy, fun ⟨σ, below, ζ, pos, hard⟩ => easy ⟨σ, below, fun c => ?_⟩, fun hard => easy (decision_suffices k _ _ three
    (fun C => .filter_mono powersOfTwo_le_atTop (by growth)) ⟨a, .filter_mono powersOfTwo_le_atTop (by growth)⟩
    (.of_forall fun _ => by norm_num) hard)⟩
  have small : ∀ᶠ n : ℕ in atTop, n ^ c ≤ 2 ^ ⌊(n : ℝ) ^ ζ⌋₊ := by growth
  exact (hard.and (small.filter_mono powersOfTwo_le_atTop)).mono fun n h => h.1.smaller h.2

/-- Every circuit has a depth, so correctness covers every circuit of polynomial size. -/
theorem depth_le_gates {m : ℕ} (C : Program m) : C.DepthAtMost C.1 := ⟨id, fun _ _ earlier _ => earlier⟩

/-- Depth is not size: a circuit has depth 1 exactly if no gate reads another, however many gates there are. -/
theorem depth_one_iff {m : ℕ} (C : Program m) :
    C.DepthAtMost 1 ↔ ∀ g, ∀ g' < g, C.2.left g ≠ .inr (.inr g') ∧ C.2.right g ≠ .inr (.inr g') :=
  ⟨fun ⟨_, higher⟩ g g' earlier => not_or.1 fun reads => (higher g g' earlier reads).ne (Subsingleton.elim _ _),
    fun flat => ⟨0, fun g g' earlier reads => (not_or.2 (flat g g' earlier) reads).elim⟩⟩

/-- The circuit without gates that outputs an input or a constant. -/
def wire {m : ℕ} (v : Fin m ⊕ F2) : Program m := ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun _ => v.map id .inl⟩

section
variable {PK SK Ct : Type} {E : Scheme PK SK Ct} {d S : ℕ} {ε : ℝ}

/-- An evaluation that ignores the circuit is not correct. -/
theorem ignoring_the_circuit_fails (blind : ∀ pk m C C' c, E.eval pk m C c = E.eval pk m C' c) (works : E.Evaluates d S ε) :
    1 / 2 ≤ ε := by
  have both (b : F2) := works 0 (wire (.inr b)) ⟨Fin.elim0, fun g => g.elim0⟩ (Nat.zero_le S) 0
  have sum := add_le_add (both 0) (both 1)
  rw [← Law.ex_add] at sum
  refine le_of_not_gt fun small => absurd ((Law.const_le_ex (c := 1) _ fun k => ?_).trans sum) (by linarith)
  refine (Law.pr_true _).ge.trans (Law.pr_le_add _ fun c _ => ?_)
  rw [blind _ _ (wire (.inr 1)) (wire (.inr 0))]
  exact (ne_or_eq _ _).imp_right fun same => by rw [same]; decide

/-- Nor is an evaluation that ignores the ciphertexts. -/
theorem ignoring_the_inputs_fails (blind : ∀ pk m C c c', E.eval pk m C c = E.eval pk m C c') (one : 1 ≤ S)
    (works : E.Evaluates d S ε) : 1 / 2 ≤ ε := by
  have both (b : F2) := works 1 (wire (.inl 0)) ⟨Fin.elim0, fun g => g.elim0⟩ one fun _ => b
  have sum := add_le_add (both 0) (both 1)
  rw [← Law.ex_add] at sum
  refine le_of_not_gt fun small => absurd ((Law.const_le_ex (c := 1) _ fun k => ?_).trans sum) (by linarith)
  obtain ⟨c⟩ := (E.enc k.1 0).nonempty
  by_cases zero : E.dec k.2 (E.eval k.1 1 (wire (.inl 0)) fun _ => c) = some 0
  · refine le_add_of_nonneg_of_le (Law.pr_nonneg _ _) (Law.pr_eq_one _ fun c' => ?_).ge
    rw [blind _ _ _ c' fun _ => c, zero]
    decide
  · refine le_add_of_le_of_nonneg (Law.pr_eq_one _ fun c' => ?_).ge (Law.pr_nonneg _ _)
    rwa [blind _ _ _ c' fun _ => c]

/-- A correct scheme is not secure if a small circuit decrypts with the public key, which includes the key for evaluation. -/
theorem public_decryption_fails [Bits PK] [Bits Ct] {D : PK × Ct → F2} (circ : HasCirc D S)
    (leak : ∀ k ∈ E.gen.support, ∀ c, E.dec k.2 c = some (D (k.1, c))) (correct : E.Correct ε) (secure : E.Hides S ε) :
    1 / 3 ≤ ε := by
  have advantage := (abs_le.1 (secure 1 0 D circ)).2
  have errors (x : F2) : (E.gen.ex fun k => (E.enc k.1 x).pr fun c => D (k.1, c) ≠ x) ≤ ε :=
    (E.gen.ex_mono_support fun k mem => by simp [Encryption.error, leak k mem]).trans (correct x)
  have zero := errors 0
  have one := errors 1
  simp only [Encryption.view, Law.pr_bind, Law.pr_map] at advantage
  simp only [ne_eq, show ∀ b : F2, ¬b = 0 ↔ b = 1 by decide] at zero
  simp only [ne_eq, Law.pr_not, Law.ex_sub, Law.ex_const] at one
  linarith

end

/-- Definition 5.3 asks that the secret key and the ciphertexts have lengths polynomial in `n` alone. This follows from the running
times at the depth 0. -/
theorem compact (E : LeveledScheme) : PolyBounded E.secretLength ∧ PolyBounded E.cipherLength := by
  have depth : PTime enc fun n : ℕ => (n, 0) := by ptime
  have := E.gen_efficient.call depth
  have secretKey : PSample enc fun n : ℕ => (E.scheme n 0).gen.map fun k => k.2 := by ptime
  have publicKey : PSample enc fun n : ℕ => (E.scheme n 0).gen.map fun k => k.1 := by ptime
  have := publicKey.length
  have input : PTime enc fun n : ℕ => ((0 : Str (E.publicLength n 0)), (0 : F2)) := by ptime
  exact ⟨polyBounded_of_pbound secretKey.length.pbound,
    polyBounded_of_pbound (E.enc_efficient.call (n := fun n : ℕ => (n, 0)) depth input).length.pbound⟩

/-- The conclusion cannot be had cheaply: it includes public-key encryption, as the shared library defines it. -/
theorem gives_encryption {E : LeveledScheme} (works : Polynomially E.CorrectAndSecure) : EncryptionExists Polynomially := by
  have depth : PTime enc fun n : ℕ => (n, 0) := by ptime
  refine ⟨_, _, _, fun n => (E.scheme n 0).toEncryption, ⟨samplable_iff.2 (E.gen_efficient.call depth),
    ppt_iff.2 (E.enc_efficient.call (n := fun p : Σ n, Str (E.publicLength n 0) × F2 => (p.1, 0)) depth.weaken .var), E.dec_efficient⟩,
    fun c => (works c).mono fun n h => ⟨(h.1 0 (Nat.zero_le _)).1, h.2 0 (Nat.zero_le _)⟩⟩

/-- The scheme of Theorem 10.1 is a scheme in the sense of Definition 5.3. -/
theorem subexponential_suffices {E : LeveledScheme} (works : Subexponentially E.CorrectAndSecure) :
    Polynomially E.CorrectAndSecure :=
  works.polynomially (E.monotonic_correct.and E.monotonic_secure)

end Homomorphic.Sanity
