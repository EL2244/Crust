import Shared.Cryptography.OneWay.Losses
import WhiteBox.Background.ExponentialMechanism
import WhiteBox.Background.LightQueries
import WhiteBox.Separation.Break.Predictors

/-!
# Some predictor with a short description is good (Lemma 8.8)

Here the generator has an oracle of independent bits. A *survey* runs the generator and then many random probes, and records
the bits that it reads. The predictor that knows these bits, and imagines the others, is almost always good under every key.
There are few records, so the exponential mechanism finds a good one.
-/

noncomputable section
namespace WhiteBox.Break
open Complexity Cryptography QueryAlg

variable {p : Params} {Ω X Q R α : Type} {n : ℕ}

/-! ## Records of a run -/

/-- The trace of a run in which the answers are `r 0, r 1, …`. -/
def replay : QueryAlg Q R α → ∀ {n : ℕ}, (Fin n → R) → List (Q × R)
  | ask q k, _ + 1, r => (q, r 0) :: replay (k (r 0)) (Fin.tail r)
  | _, _, _ => []

theorem exists_replay [Nonempty R] {A : QueryAlg Q R α} (few : A.AtMost n) (H : Q → R) :
    ∃ r : Fin n → R, replay A r = A.trace H := by
  induction A generalizing n with
  | ret a => exact ⟨Classical.arbitrary _, by simp [replay]⟩
  | ask q k ih =>
    obtain _ | n := n
    · exact absurd few (atMost_ask_zero q k)
    · obtain ⟨r, same⟩ := ih (H q) (atMost_ask_succ.1 few _)
      exact ⟨Fin.cons (H q) r, by simp [replay, same]⟩

/-- Run some algorithms for the sake of their queries, and return `x`. -/
def runAll (l : List (QueryAlg Q R α)) (x : X) : QueryAlg Q R X := l.foldr (fun A rest => A.bind fun _ => rest) (ret x)

theorem run_runAll (l : List (QueryAlg Q R α)) (x : X) (H : Q → R) :
    (runAll l x).run H = x ∧ (runAll l x).asked H = l.flatMap (·.asked H) := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons A l ih => simpa [runAll] using ih

theorem atMost_runAll {l : List (QueryAlg Q R α)} (few : ∀ A ∈ l, A.AtMost n) (x : X) :
    (runAll l x).AtMost (l.length * n) := by
  induction l with
  | nil => exact atMost_ret x
  | cons A l ih =>
    obtain ⟨head, rest⟩ := List.forall_mem_cons.1 few
    exact (head.bind fun _ => ih rest).mono (by rw [List.length_cons, Nat.succ_mul, add_comm])

/-! ## Surveys -/

/-- A generator with an oracle, coins in `Ω` and public strings in `X`. Its key plays no part. -/
structure OracleGenerator (p : Params) (Ω X Q R : Type) where
  pub : Ω → QueryAlg Q R X
  described : X → Instance p Q R

/-- The number `n` bounds the number of tables, and the lengths of coins, probes, keys and targets. -/
structure Fits (p : Params) (Ω : Type) (n : ℕ) : Prop where
  tables : p.L + 2 ≤ n
  coins : Nat.card Ω ≤ 2 ^ n
  probes : Nat.card (Probe p) ≤ 2 ^ n
  keys : Nat.card (Key p × Target p) ≤ 2 ^ n

theorem Fits.mono {m : ℕ} (h : Fits p Ω n) (le : n ≤ m) : Fits p Ω m :=
  have more := Nat.pow_le_pow_right two_pos le
  ⟨h.tables.trans le, h.coins.trans more, h.probes.trans more, h.keys.trans more⟩

/-- The number of probes in a survey. It is enough to find every point that a probe reads with probability `1 / 16n⁶`. -/
def samples (n : ℕ) : ℕ := 16 * n ^ 6 * (n * (16 * n ^ 6) + n)

/-- The coins of a survey, and the bits that it reads. They describe the partial assignment `Y` of the paper. -/
abbrev Record (p : Params) (Ω : Type) (n : ℕ) : Type := (Ω × (Fin (samples n) → Probe p)) × (Fin (n + samples n * n) → Bool)

/-- The parameter of the exponential mechanism. -/
def sharpness (n : ℕ) : ℕ := n * (2 * (n + samples n * n) + n)

namespace OracleGenerator
variable (G : OracleGenerator p Ω X Q Bool) (μ : Law (Q → Bool))

/-- The generator, and each probe, read at most `n` bits. -/
structure ReadsAtMost (n : ℕ) : Prop where
  pub : ∀ ρ, (G.pub ρ).AtMost n
  probe : ∀ W z, ((G.described W).probe z).AtMost n

def survey {M : ℕ} (ρ : Ω) (z : Fin M → Probe p) : QueryAlg Q Bool X :=
  (G.pub ρ).bind fun W => runAll (List.ofFn fun j => (G.described W).probe (z j)) W

/-- The predictor `R_Y`, which imagines an oracle that agrees with the record. -/
def candidate (W : X) (Y : Record p Ω n) : Predictor p :=
  (G.described W).bestGuess (μ.map (patch (replay (G.survey Y.1.1 Y.1.2) Y.2)))

end OracleGenerator

variable {μ : Law (Q → Bool)}

/-- A random probe seldom reads any given point outside `Y`. -/
def Instance.LightOutside (I : Instance p Q R) (n : ℕ) (Y : List (Q × R)) (H : Q → R) : Prop :=
  ∀ q ∉ Y.map Prod.fst, ((unif (Probe p)).pr fun z => q ∈ (I.probe z).asked H) ≤ 1 / (16 * n ^ 6 : ℕ)

/-- **Step 1.** A survey almost always reads all the heavy points. -/
theorem survey_finds_heavy_points {G : OracleGenerator p Ω X Q Bool} (reads : G.ReadsAtMost n) (pos : 0 < n)
    (H : Q → Bool) (ρ : Ω) :
    ((unif (Fin (samples n) → Probe p)).pr fun z =>
      ¬(G.described ((G.pub ρ).run H)).LightOutside n ((G.survey ρ z).trace H) H) ≤ 1 / 2 ^ n := by
  rw [unif_fun]
  refine le_trans (Law.pr_mono _ fun z heavy => ?_) ((pr_heavy_missed_le (unif (Probe p))
    (fun z => (reads.probe ((G.pub ρ).run H) z).length_le H) (K := 16 * n ^ 6) (by positivity)
    (n * (16 * n ^ 6) + n)).trans ?_)
  · simp only [Instance.LightOutside, not_forall, not_le] at heavy
    obtain ⟨q, unread, often⟩ := heavy
    refine ⟨q, often, fun j asked => unread ?_⟩
    rw [map_fst_trace, OracleGenerator.survey, asked_bind, (run_runAll ..).2]
    exact List.mem_append_right _ (List.mem_flatMap.2 ⟨_, List.mem_ofFn.2 ⟨j, rfl⟩, asked⟩)
  · rw [pow_add, ← div_div]
    refine div_le_div_of_nonneg_right ((div_le_one (by positivity)).2 ?_) (by positivity)
    exact_mod_cast Nat.lt_two_pow_self.le

/-- **Step 2.** If no point outside `Y` is heavy, then `R_Y` is almost always good. By Lemma 8.4 no such point is heavy for
the test of any key either, so each score is concentrated near its mean, which is at most 0 by Lemma 8.7. -/
theorem loss_is_concentrated (product : IsProduct μ) {I : Instance p Q Bool} (reads : ∀ z, (I.probe z).AtMost n)
    (fits : Fits p Ω n) (Y : List (Q × Bool)) :
    ((μ.map (patch Y)).pr fun H => I.LightOutside n Y H ∧ 1 / n < I.loss H (I.bestGuess (μ.map (patch Y)))) ≤ 1 / 2 ^ n := by
  have pos : 0 < n := by have := fits.tables; omega
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 pos
  have few (k v) : (I.test k v).AtMost (n * n) := atMost_iff_costsAtMost.2
    ((Instance.costsAtMost_test fun z => atMost_iff_costsAtMost.1 (reads z)).mono (Nat.mul_le_mul_right n fits.tables))
  have oneKey (x : Key p × Target p) := pr_light_and_large_le (ν := unif (Block p))
    (T := fun v => (I.test x.1 v).map (charge (I.bestGuess (μ.map (patch Y))) x.1 x.2))
    (fun v H => by rw [run_map]; exact abs_charge_le ..) product (fun v => (few x.1 v).map _) Y
    (by simp only [run_map]; exact I.mean_score_nonpos ..) (K := 2 * n) (by omega) (n + n)
    (θ := n * (1 / (16 * n ^ 6 : ℕ))) (by positivity)
  refine le_trans (Law.pr_mono _ ?_) ((Law.pr_exists_le_card_mul_const _ oneKey).trans ?_)
  · rintro H ⟨light, large⟩
    simp only [← not_le, Instance.loss_le_iff, not_forall] at large
    obtain ⟨k, i, large⟩ := large
    refine ⟨(k, i), fun q outside => ?_, ?_⟩
    · have spread := I.pr_test_asks_le H k (· = q)
      simp only [exists_eq_right] at spread
      simp only [asked_map]
      exact spread.trans (mul_le_mul (by exact_mod_cast fits.tables) (light q outside) (Law.pr_nonneg ..) hn.le)
    · simp only [run_map]
      refine le_of_eq_of_le ?_ (not_le.1 large).le
      push_cast
      field_simp
      ring
  · rw [pow_add, mul_one_div, ← div_div, ← Nat.card_eq_fintype_card]
    exact div_le_div_of_nonneg_right ((div_le_one (by positivity)).2 (by exact_mod_cast fits.keys)) (by positivity)

variable {G : OracleGenerator p Ω X Q Bool}

/-- **Lemma 8.8.** For almost every oracle, some record gives a predictor with a loss of at most `1 / n`. -/
theorem some_candidate_is_good (product : IsProduct μ) (reads : G.ReadsAtMost n) (fits : Fits p Ω n) (ρ : Ω) :
    (μ.pr fun H => let W := (G.pub ρ).run H
      ∀ Y : Record p Ω n, 1 / n < (G.described W).loss H (G.candidate μ W Y)) ≤ 2 / 2 ^ n := by
  classical
  let ν := unif (Fin (samples n) → Probe p)
  let Light (z : Fin (samples n) → Probe p) (H) := (G.described ((G.pub ρ).run H)).LightOutside n ((G.survey ρ z).trace H) H
  let Unlucky (W Y H) : Prop :=
    (G.described W).LightOutside n Y H ∧ 1 / n < (G.described W).loss H ((G.described W).bestGuess (μ.map (patch Y)))
  have first : (ν.prod μ).pr (fun x => ¬Light x.1 x.2) ≤ 1 / 2 ^ n := (Law.pr_prod' ..).trans_le <|
    μ.ex_le_const fun H => survey_finds_heavy_points reads (by have := fits.tables; omega) H ρ
  have second : (ν.prod μ).pr (fun x => Unlucky ((G.pub ρ).run x.2) ((G.survey ρ x.1).trace x.2) x.2) ≤ 1 / 2 ^ n := by
    refine (Law.pr_prod ..).trans_le (ν.ex_le_const fun z => ?_)
    have result (H) : (G.survey ρ z).run H = (G.pub ρ).run H := (run_bind ..).trans (run_runAll ..).1
    have fresh := product.ex_resample (G.survey ρ z) fun W Y H => if Unlucky W Y H then 1 else 0
    simp only [result] at fresh
    rw [Law.pr_eq, fresh]
    exact μ.ex_le_const fun H => (μ.pr_eq _).ge.trans (loss_is_concentrated product (reads.probe _) fits _)
  rw [← Law.prod_map_snd ν μ, Law.pr_map, Law.prod_map_snd]
  refine le_trans (Law.pr_le_add _ ?_) ((add_le_add first second).trans_eq (by ring))
  rintro ⟨z, H⟩ allBad
  have few : (G.survey ρ z).AtMost (n + samples n * n) := (reads.pub ρ).bind fun W =>
    (atMost_runAll (List.forall_mem_ofFn_iff.2 fun j => reads.probe W (z j)) W).mono (by simp)
  obtain ⟨r, same⟩ := exists_replay few H
  exact (em' _).imp_right fun light => ⟨light, same ▸ allBad ((ρ, z), r)⟩

/-- So the exponential mechanism almost always returns a predictor with a loss of at most `2 / n`. -/
theorem chosen_candidate_is_good [Fintype Ω] [Nonempty Ω] (product : IsProduct μ) (reads : G.ReadsAtMost n)
    (fits : Fits p Ω n) (ρ : Ω) :
    (μ.ex fun H =>
      let loss (Y : Record p Ω n) := (G.described ((G.pub ρ).run H)).loss H (G.candidate μ ((G.pub ρ).run H) Y)
      (exponentialMechanism (sharpness n) loss).pr (2 / n < loss ·)) ≤ 3 / 2 ^ n := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (by have := fits.tables; omega)
  have count : Fintype.card (Record p Ω n) ≤ 2 ^ (2 * (n + samples n * n)) := by
    rw [← Nat.card_eq_fintype_card, Nat.card_prod, Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_fin, Nat.card_fin,
      Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, two_mul, pow_add 2 (n + _)]
    refine Nat.mul_le_mul_right _ ?_
    rw [pow_add, pow_mul']
    exact Nat.mul_le_mul fits.coins (Nat.pow_le_pow_left fits.probes _)
  have rare : Fintype.card (Record p Ω n) * Real.exp (-(sharpness n * (1 / n))) ≤ 1 / 2 ^ n := by
    have exponent : sharpness n * (1 / n : ℝ) = (2 * (n + samples n * n) + n : ℕ) := by
      rw [sharpness, Nat.cast_mul]
      field_simp
    grw [exp_neg_le_one_div_two_pow exponent.ge, count]
    rw [Nat.cast_pow, Nat.cast_ofNat, pow_add, mul_one_div, div_mul_cancel_left₀ (by positivity), one_div]
  refine le_trans (μ.ex_le_add_pr (c := 1 / 2 ^ n) (by positivity) (fun _ => Law.pr_le_one ..) fun H good => ?_)
    ((add_le_add le_rfl (some_candidate_is_good product reads fits ρ)).trans_eq (by ring))
  obtain ⟨best, good⟩ := not_forall.1 good
  refine le_trans (Law.pr_mono _ fun Y bad => ?_)
    ((pr_exponentialMechanism_le (Nat.cast_nonneg _) _ best (1 / n)).trans rare)
  exact lt_of_le_of_lt ((add_le_add (not_lt.1 good) le_rfl).trans_eq (by ring)) bad

end WhiteBox.Break
