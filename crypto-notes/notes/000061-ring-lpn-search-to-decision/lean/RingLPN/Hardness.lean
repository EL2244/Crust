import RingLPN.Many.Theorem
import RingLPN.Programs.Samplers
import Shared.LinearAlgebra.GrowthTactic

/-!
# What follows for hardness (Section 9)

A reduction with a polynomial-time distinguisher in place of its oracle is a polynomial-time solver, so decision is hard
if search is. In the other direction, a solver distinguishes by testing its answer on one more equation.
-/

noncomputable section
namespace RingLPN
open Asymptotics Complexity Cryptography Filter

variable {N : Set Nat.Primes} {v w : ℕ → ℝ}

/-! ## Decision is hard if search is -/

/-- A number of samples that is computed in unary in polynomial time is polynomial. -/
theorem exists_le_pow {ℓ : Nat.Primes → ℕ} (h : PolyTime ℓ) : ∃ b : ℕ, ∀ n, ℓ n ≤ n.val ^ b := by
  obtain ⟨b, le⟩ := h.ptime.pbound
  refine ⟨3 * b, fun n => (le n).trans ?_⟩
  rw [pow_mul, show enc n = enc n.val from rfl, size_enc_nat]
  have two := n.2.two_le
  exact Nat.pow_le_pow_left (by nlinarith [Nat.mul_le_mul two two]) b

/-- If search is hard, no efficient distinguisher has the advantage that a reduction needs. -/
theorem SearchToDecision.advantage_le {c k : ℕ} {least most loss : ℕ → ℝ}
    (reduction : SearchToDecision c least most loss fun n _ => n ^ k) (hard : SearchHard N v)
    (range : ∀ᶠ n in atTop, least n ≤ w n ∧ w n ≤ most n ∧ 0 ≤ v n ∧ v n ≤ w n / loss n)
    {ℓ : Nat.Primes → ℕ} {D : ∀ n : Nat.Primes, Distinguisher n (ℓ n)} (hℓ : PolyTime ℓ) (hD : PPT D) :
    ∀ᶠ n : Nat.Primes in cofinite, n ∈ N → decisionAdvantage (D n) (expectedWeight n (w n)) ≤ ℓ n / (n : ℝ) ^ c := by
  obtain ⟨W, efficient, solves⟩ := reduction
  have fails := hard (fun n => n.val ^ k) (fun n => (W (n, ℓ n)).run (D n)) (by efficient)
    (efficient.ppt (p := fun n => (n, ℓ n)) (PTime.self.pair hℓ.ptime).polyTime hD)
  filter_upwards [solves, fails.eventually_cofinite_notMem, range.primes] with n solves fails ⟨low, high, nonneg, small⟩ mem
  rcases Nat.eq_zero_or_pos (ℓ n) with none | some
  · have : IsEmpty (Fin (ℓ n)) := ⟨fun i => by have := i.2; omega⟩
    rw [decisionAdvantage, advantage, Subsingleton.elim (Law.bind (unif (R n)) _) (unif _), sub_self, abs_zero]
    positivity
  · exact le_of_not_ge fun large => fails ⟨mem, fun s =>
      le_trans (by norm_num) (solves _ _ _ _ some low high nonneg small large s)⟩

/-- Reductions for ever smaller advantages, each from a hard search problem, make the advantage negligible. -/
theorem decisionHard_of_reductions (h : ∀ c₀ : ℕ, ∃ c ≥ c₀, ∃ (k : ℕ) (least most loss v : ℕ → ℝ),
      (SearchToDecision c least most loss fun n _ => n ^ k) ∧ SearchHard N v ∧
      ∀ᶠ n in atTop, least n ≤ w n ∧ w n ≤ most n ∧ 0 ≤ v n ∧ v n ≤ w n / loss n) : DecisionHard N w := by
  intro ℓ D hℓ hD
  refine (superpolynomialDecay_iff_abs_isBoundedUnder _
    ((tendsto_natCast_atTop_atTop.comp tendsto_primes).mono_left inf_le_left)).2 fun c₀ =>
      isBoundedUnder_of_eventually_le (a := 1) (eventually_inf_principal.2 ?_)
  obtain ⟨b, few⟩ := exists_le_pow hℓ
  obtain ⟨c, large, _, _, _, _, _, reduction, hard, range⟩ := h (b + c₀)
  filter_upwards [reduction.advantage_le hard range hℓ hD] with n small mem
  have pos : (0 : ℝ) < n := Nat.cast_pos.2 n.2.pos
  rw [abs_of_nonneg (by exact mul_nonneg (pow_pos pos _).le (abs_nonneg _)), Function.comp_apply,
    ← le_div_iff₀' (pow_pos pos _)]
  refine (small mem).trans ((div_le_div_iff₀ (pow_pos pos _) (pow_pos pos _)).2 ?_)
  have : ℓ n * n ^ c₀ ≤ n ^ c :=
    (Nat.mul_le_mul_right _ (few _)).trans (pow_add n.val b c₀ ▸ Nat.pow_le_pow_right n.2.pos large)
  rw [one_mul]
  exact_mod_cast this

/-- **Section 9**, from Theorem 1.1(a). -/
theorem decision_from_search : DecisionFromSearch := by
  intro N w above order hard
  obtain ⟨a, below⟩ := order.bound
  refine decisionHard_of_reductions fun c₀ => ?_
  obtain ⟨k, reduction⟩ := logarithmic_loss (max c₀ ⌈a⌉₊)
  refine ⟨_, le_max_left .., k, _, _, _, _, reduction, hard, ?_⟩
  filter_upwards [above, below, (by growth : ∀ᶠ n : ℕ in atTop, 0 ≤ lg n)] with n low high nonneg
  rw [Real.norm_of_nonneg ((sq_nonneg _).trans low), Real.norm_of_nonneg (Real.sqrt_nonneg _)] at high
  have constant : a ≤ (max c₀ ⌈a⌉₊ : ℕ) := (Nat.le_ceil a).trans (Nat.cast_le.2 (le_max_right ..))
  exact ⟨low, high.trans (mul_le_mul_of_nonneg_right constant (Real.sqrt_nonneg _)),
    div_nonneg ((sq_nonneg _).trans low) nonneg, le_rfl⟩

/-- **Section 9**, from Theorem 1.1(b). The function outgrows the constant loss of each reduction. -/
theorem slow_loss : SlowLoss := by
  intro N w g η pos range grows hard
  refine decisionHard_of_reductions fun c => ?_
  obtain ⟨k, reduction⟩ := constant_loss c η pos
  refine ⟨c, le_rfl, k, _, _, _, _, reduction, hard, ?_⟩
  filter_upwards [range, grows.eventually_ge_atTop (2 + ⌈(c + 2) / η⌉₊)] with n ⟨low, high⟩ large
  have nonneg : 0 ≤ w n := (sq_nonneg _).trans low
  exact ⟨low, high, div_nonneg nonneg (le_trans (by positivity) large),
    div_le_div_of_nonneg_left nonneg (by positivity) large⟩

/-! ## Search is hard if decision is -/

section
variable {n m : ℕ} [NeZero n]

/-- The bit that says whether `x` violates the first equation of a sample. -/
def violates (x : R n) (p : R n × R n) : F2 := (p.1 * x + p.2).coeff 0

/-- Solve from all samples but one, and accept if the answer violates an equation of the remaining sample. -/
def solveAndTest (A : Samples n m → Law (R n)) : Distinguisher n (m + 1) := fun S =>
  (A fun i => S i.succ).map fun x => violates x (S ⟨0, m.succ_pos⟩)

theorem pr_coeff_mul_add {x : R n} (nonzero : x ≠ 0) (y : R n) :
    ((unif (R n)).pr fun a => (a * x + y).coeff 0 = 1) = 1 / 2 := by
  simpa [eq_sub_iff_add_eq] using R.pr_coeff_mul nonzero (1 - y.coeff 0)

theorem pr_violates_unif (x : R n) : (unif (R n × R n)).pr (violates x · = 1) = 1 / 2 := by
  rw [pr_unif_prod]
  refine (Law.ex_congr _ fun a => ?_).trans (Law.ex_const _ _)
  simpa only [violates, mul_one, add_comm] using pr_coeff_mul_add one_ne_zero (a * x)

theorem pr_violates_sample {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ n) (s x : R n) :
    (sample (expectedWeight n w) s).pr (violates x · = 1) = if x = s then w / n else 1 / 2 := by
  have residual (a e : R n) : violates x (a, a * s + e) = (a * (x + s) + e).coeff 0 := by rw [mul_add, add_assoc]; rfl
  rw [show sample (expectedWeight n w) s = (expectedWeight n w).bind fun e => law fun a => (a, a * s + e) from
    Law.bind_comm ..]
  simp only [Law.pr_bind, pr_law, residual]
  split_ifs with same
  · simp only [same, CharTwo.add_self_eq_zero, mul_zero, zero_add]
    refine (Law.ex_congr _ fun _ => Law.ex_const _ _).trans
      ((Law.pr_pi_apply (fun _ : ZMod n => bernoulliBit (w / n)) 0 (· = 1)).trans ?_)
    exact (mass_bernoulliBit (div_nonneg h0 cast_pos.le) ((div_le_one cast_pos).2 h1) 1).trans (ite_eq_left rfl)
  · simp only [pr_coeff_mul_add (x := x + s) (mt CharTwo.add_eq_zero.1 same), Law.ex_const]

/-- A solver yields a distinguisher with constant advantage. -/
theorem Recovers.le_advantage {A : Samples n m → Law (R n)} {w : ℝ} (h : Recovers A (expectedWeight n w) (2 / 3))
    (h0 : 0 ≤ w) (h1 : w ≤ n / 4) : 1 / 6 ≤ decisionAdvantage (solveAndTest A) (expectedWeight n w) := by
  have accepts (μ : Law (R n × R n)) : ((μ.iid (Fin (m + 1))).bind (solveAndTest A)).pr (· = 1) =
      ((μ.iid (Fin m)).bind A).ex fun x => μ.pr (violates x · = 1) := by
    rw [Law.iid, Law.pi_finCons]
    exact Law.pr_prod' μ ((μ.iid (Fin m)).bind A) fun q => violates q.2 q.1 = 1
  have random : ((unif (Samples n (m + 1))).bind (solveAndTest A)).pr (· = 1) = 1 / 2 := by
    rw [unif_fun, accepts]
    simp only [pr_violates_unif, Law.ex_const]
  have real : (((unif (R n)).bind (samples (m + 1) (expectedWeight n w))).bind (solveAndTest A)).pr (· = 1) ≤ 1 / 3 := by
    rw [Law.bind_bind, Law.pr_bind]
    refine Law.ex_le_const _ fun s => ?_
    have rate : w / n ≤ 1 / 4 := (div_le_iff₀ cast_pos).2 (by linarith)
    have found := h s
    rw [samples] at found ⊢
    rw [accepts, funext (pr_violates_sample h0 (by linarith) s), Law.ex_ite]
    nlinarith
  exact le_abs.2 (.inr (by linarith))

end

/-- With at most `n / 4` errors, search is hard if decision is. -/
theorem DecisionHard.searchHard (hard : DecisionHard N w) (range : ∀ᶠ n in atTop, 0 ≤ w n ∧ w n ≤ n / 4) :
    SearchHard N w := by
  intro m A hm hA
  have count := hm.ptime
  have decays := hard (fun n => m n + 1) (fun n => solveAndTest (A n)) (by efficient)
    (by unfold solveAndTest violates; efficient [hA.call]) 0
  have small := eventually_inf_principal.1 (decays.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 6))
  refine (eventually_cofinite.1 (small.and range.primes)).subset ?_
  rintro n ⟨mem, recovers⟩ ⟨small, h0, h1⟩
  exact (recovers.le_advantage h0 h1).not_gt (by simpa using small mem)

/-! ## The equivalence -/

/-- `Θ(n ^ κ)` lies in the range of Theorem 1.1(b). -/
theorem HasOrder.range {κ η : ℝ} (h : HasOrder w κ) (pos : 0 < κ) (small : κ < 1 / 2 - η) (hη : 0 < η) :
    ∀ᶠ n in atTop, lg n ^ 2 ≤ w n ∧ w n ≤ (n : ℝ) ^ (1 / 2 - η : ℝ) ∧ 0 ≤ w n ∧ w n ≤ n / 4 := by
  obtain ⟨a, ha, low⟩ := isBigO_iff''.1 h.1.symm.isBigO
  obtain ⟨b, high⟩ := h.1.isBigO.bound
  filter_upwards [h.2, low, high, (by growth : ∀ᶠ n : ℕ in atTop, lg n ^ 2 ≤ a * (n : ℝ) ^ κ),
    (by growth : ∀ᶠ n : ℕ in atTop, b * (n : ℝ) ^ κ ≤ (n : ℝ) ^ (1 / 2 - η : ℝ)),
    (by growth : ∀ᶠ n : ℕ in atTop, b * (n : ℝ) ^ κ ≤ n / 4)] with n nonneg low high above below quarter
  rw [Real.norm_of_nonneg nonneg, Real.norm_of_nonneg (by positivity)] at low high
  exact ⟨above.trans low, high.trans below, (sq_nonneg _).trans (above.trans low), high.trans quarter⟩

/-- **The corollary of Theorem 1.1(b).** -/
theorem search_iff_decision : SearchIffDecision := by
  intro N κ 𝒲 pos small order closed
  obtain ⟨η, hη, gap⟩ : ∃ η, 0 < η ∧ κ < 1 / 2 - η := ⟨(1 / 2 - κ) / 2, by linarith, by linarith⟩
  have range (w) (mem : w ∈ 𝒲) := (order w mem).range pos gap hη
  refine ⟨fun hard w mem => decisionHard_of_reductions fun c => ?_,
    fun hard w mem => (hard w mem).searchHard ((range w mem).mono fun _ h => h.2.2)⟩
  obtain ⟨k, reduction⟩ := constant_loss c η hη
  obtain ⟨v, mem', fewer⟩ := closed w mem (2 + ⌈(c + 2) / η⌉₊) (by omega)
  refine ⟨c, le_rfl, k, _, _, _, v, reduction, hard v mem', ?_⟩
  filter_upwards [range w mem, range v mem', fewer] with n hw hv fewer
  exact ⟨hw.1, hw.2.1, hv.2.2.1, by simpa only [Nat.cast_add, Nat.cast_ofNat] using fewer⟩

/-- The corollary in the words of the introduction, for the class of all functions `Θ(n ^ κ)`. -/
theorem search_iff_decision_of_order (N : Set Nat.Primes) {κ : ℝ} (pos : 0 < κ) (small : κ < 1 / 2) :
    (∀ w, HasOrder w κ → SearchHard N w) ↔ ∀ w, HasOrder w κ → DecisionHard N w := by
  refine search_iff_decision N κ {w | HasOrder w κ} pos small (fun _ h => h) fun w ⟨order, nonneg⟩ K hK => ?_
  have inverse : (0 : ℝ) < (K : ℝ)⁻¹ := by positivity
  exact ⟨fun n => (K : ℝ)⁻¹ * w n, ⟨order.const_mul_left inverse.ne', nonneg.mono fun _ => mul_nonneg inverse.le⟩,
    .of_forall fun _ => (inv_mul_eq_div ..).le⟩

/-- The corollary in the setting of Section 9, for weights that can be computed in polynomial time. -/
theorem search_iff_decision_of_polyTime (N : Set Nat.Primes) {κ : ℝ} (pos : 0 < κ) (small : κ < 1 / 2) :
    (∀ w : ℕ → ℕ, PolyTime w → HasOrder (fun n => w n) κ → SearchHard N fun n => w n) ↔
      ∀ w : ℕ → ℕ, PolyTime w → HasOrder (fun n => w n) κ → DecisionHard N fun n => w n := by
  let 𝒲 : Set (ℕ → ℝ) := (fun (w : ℕ → ℕ) n => w n) '' {w | PolyTime w ∧ HasOrder (fun n => w n) κ}
  have h := search_iff_decision N κ 𝒲 pos small (Set.forall_mem_image.2 fun _ h => h.2) ?_
  · simpa only [𝒲, Set.forall_mem_image, Set.mem_setOf_eq, and_imp] using h
  rintro _ ⟨w, ⟨hw, order⟩, rfl⟩ K hK
  have time := hw.ptime
  refine ⟨_, ⟨fun n => w n / K, ⟨by efficient, ?_, .of_forall fun _ => by positivity⟩, rfl⟩, .of_forall fun _ => Nat.cast_div_le⟩
  refine .trans ⟨isBigO_of_le _ fun n => by simpa using Nat.div_le_self .., .of_bound (2 * K) ?_⟩ order.1
  obtain ⟨η, hη, gap⟩ : ∃ η, 0 < η ∧ κ < 1 / 2 - η := ⟨(1 / 2 - κ) / 2, by linarith, by linarith⟩
  filter_upwards [order.range pos gap hη, (by growth : ∀ᶠ n : ℕ in atTop, K ≤ lg n ^ 2)] with n range large
  have one : 1 ≤ w n / K := (Nat.le_div_iff_mul_le hK).2 (by exact_mod_cast (one_mul (K : ℝ)).trans_le (large.trans range.1))
  have : w n ≤ 2 * K * (w n / K) := by nlinarith [Nat.div_add_mod (w n) K, Nat.mod_lt (w n) hK]
  rw [Real.norm_natCast, Real.norm_natCast]
  exact_mod_cast this

end RingLPN
