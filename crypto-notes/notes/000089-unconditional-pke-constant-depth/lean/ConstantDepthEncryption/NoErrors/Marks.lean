import ConstantDepthEncryption.Background.Rounding
import Shared.Probability.Gaussian.Poisson

/-!
# Marking the executions in which a guess may misfire (Construction 8.1)

Bob wants to mark each of `m` executions independently, with a small probability, and yet never to mark more than a cap. A shallow
circuit cannot count the marks after the fact. So he draws a short list of random executions and marks those on the list. If the
length of the list followed a Poisson law, the marks would be exactly independent. He cuts the list off at the cap, which seldom
makes a difference.
-/

noncomputable section

namespace ConstantDepthEncryption

open Complexity Finset Real

/-- The law of `min Y cap`, for a Poisson variable `Y` with the given mean. -/
def cappedPoisson (mean : ℝ) (cap : ℕ) : Law ℕ :=
  .ofFinset (range (cap + 1)) (fun k => if k < cap then poissonMass |mean| k else 1 - ∑ j ∈ range cap, poissonMass |mean| j)
    (fun k _ => by
      have nonneg := poissonMass_nonneg (abs_nonneg mean)
      split_ifs
      exacts [nonneg k, sub_nonneg.2 (sum_le_hasSum _ (fun j _ => nonneg j) (hasSum_poissonMass _))])
    (by rw [sum_range_succ, sum_congr rfl fun k mem => ite_eq_left (mem_range.1 mem), ite_eq_right (lt_irrefl _), add_sub_cancel])

/-- Whether the execution `ρ` is on the list. -/
def onList {k m : ℕ} (list : Fin k → Fin m) (ρ : Fin m) : Bool := ∃ j, list j = ρ

open Classical in
/-- Which of `m` executions are marked. -/
def marks (m : ℕ) (mean : ℝ) (cap : ℕ) : Law (Fin m → Bool) :=
  if _ : NeZero m then
    (rounded m (cappedPoisson mean cap)).bind fun length => ((rounded m (unif (Fin m))).iid (Fin length)).map onList
  else .pure fun _ => false

variable {m cap : ℕ} {mean : ℝ}

private theorem support_cappedPoisson : (cappedPoisson mean cap).support ⊆ range (cap + 1) := fun k mem => by
  by_contra outside
  exact Law.mem_support.1 mem ((Law.mass_ofFinset ..).trans (ite_eq_right outside))

private theorem card_support_cappedPoisson : #(cappedPoisson mean cap).support ≤ cap + 1 :=
  (card_le_card support_cappedPoisson).trans (card_range _).le

/-- The cap holds for all values of the coins. -/
theorem card_marks_le [NeZero m] {marked : Fin m → Bool} (mem : marked ∈ (marks m mean cap).support) :
    #{ρ | marked ρ} ≤ cap := by
  rw [marks, dite_eq_left ‹_›] at mem
  obtain ⟨length, drawn, mem⟩ := Law.mem_support_bind.1 mem
  obtain ⟨list, -, rfl⟩ := Law.mem_support_map.1 mem
  calc #{ρ | onList list ρ} ≤ #(univ.image list) := card_le_card fun ρ => by simp [onList]
    _ ≤ length := card_image_le.trans (by simp)
    _ ≤ cap := Nat.le_of_lt_succ (mem_range.1 (support_cappedPoisson (support_rounded_subset _ _ drawn)))

/-- Each entry of a list takes depth 3, the OR over a list one more layer, and the choice of the length two more. -/
theorem marks_shallow (two : 2 ≤ m) (room : cap < m) : ShallowLaw (m ^ 3) 6 (marks m mean cap) := by
  have : NeZero m := ⟨by omega⟩
  rw [marks, dite_eq_left this]
  refine rounded_bind_shallow two (card_support_cappedPoisson.trans room) (by omega) fun length mem => ?_
  have short : length ≤ m ^ 3 := by
    have := mem_range.1 (support_cappedPoisson mem)
    have := Nat.le_self_pow (n := 3) (by omega) m
    omega
  have entry := rounded_shallow (μ := unif (Fin m)) two ((card_le_univ _).trans (by simp)) fun a ρ => decide (a = ρ)
  have any : ShallowMap (m ^ 3) 1 fun (entries : Fin length → Fin m → Bool) ρ => decide (∃ j, entries j ρ) :=
    .pi fun ρ => Shallow.decide (.any (by simpa using short) fun j => .wire _)
  refine (ShallowLaw.image (ShallowRandom.pi fun _ => entry) any).congr fun _ => ?_
  rw [Law.pi_map, Law.map_map]
  exact Law.map_congr _ fun list => funext fun ρ => by simp [onList]

/-! ## The marks are nearly independent -/

/-- The indicator that no execution in `S` is marked. -/
private def avoids (S : Finset (Fin m)) (marked : Fin m → Bool) : ℝ := ∏ ρ ∈ S, if marked ρ then 0 else 1

/-- Inclusion and exclusion: these indicators span all functions of the marks. -/
private theorem exists_eq_sum_avoids (φ : (Fin m → Bool) → ℝ) :
    ∃ c : Finset (Fin m) → ℝ, φ = fun marked => ∑ S, c S * avoids S marked := by
  let c (z : Fin m → Bool) (S : Finset (Fin m)) : ℝ := (∏ ρ ∈ S, if z ρ then -1 else 1) * ∏ ρ ∈ Sᶜ, if z ρ then 1 else 0
  have point (z marked : Fin m → Bool) : ∑ S, c z S * avoids S marked = if z = marked then 1 else 0 :=
    calc _ = ∏ ρ, ((if z ρ then -1 else 1) * (if marked ρ then 0 else 1) + if z ρ then (1 : ℝ) else 0) := by
          simp only [Fintype.prod_add, prod_mul_distrib, c, avoids, mul_right_comm]
      _ = ∏ ρ, if z ρ = marked ρ then 1 else 0 := prod_congr rfl fun ρ _ => by cases z ρ <;> cases marked ρ <;> simp
      _ = _ := by simp [prod_boole, funext_iff]
  refine ⟨fun S => ∑ z, φ z * c z S, funext fun marked => ?_⟩
  simp only [sum_mul, mul_assoc]
  rw [sum_comm]
  simp [← mul_sum, point]

/-- **Poissonization.** A list of uniform executions whose length is a Poisson variable marks the executions independently. In
both experiments, a set `S` is avoided with probability `exp (-mean |S| / m)`. -/
theorem poissonization [NeZero m] (nonneg : 0 ≤ mean) (φ : (Fin m → Bool) → ℝ) :
    HasSum (fun length => poissonMass mean length * (((unif (Fin m)).iid (Fin length)).map onList).ex φ)
      (((coin (1 - exp (-mean / m))).iid (Fin m)).ex φ) := by
  have listed (S : Finset (Fin m)) (k : ℕ) : (((unif (Fin m)).iid (Fin k)).map onList).ex (avoids S) = (1 - #S / m : ℝ) ^ k := by
    have entries (list : Fin k → Fin m) : avoids S (onList list) = ∏ j, if list j ∈ S then 0 else 1 := by
      by_cases hit : ∃ j, list j ∈ S
      · obtain ⟨j, mem⟩ := hit
        rw [avoids, prod_eq_zero mem (by simp [onList]), prod_eq_zero (mem_univ j) (by simp [mem])]
      · rw [avoids, prod_eq_one fun ρ mem => ite_eq_right (by simp only [onList]; grind),
          prod_eq_one fun j _ => ite_eq_right fun h => hit ⟨j, h⟩]
    simp only [Law.ex_map, entries]
    rw [Law.ex_pi_prod (fun _ => unif (Fin m)) fun _ a => if a ∈ S then 0 else 1]
    simp [Law.ex_ite, pr_unif_mem]
  have tossed (S : Finset (Fin m)) :
      ((coin (1 - exp (-mean / m))).iid (Fin m)).ex (avoids S) = exp (mean * (1 - #S / m - 1)) := by
    have le_one : exp (-mean / m) ≤ 1 := exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by linarith) m.cast_nonneg)
    refine (Law.ex_pi_prod_finset _ S fun _ (b : Bool) => if b then 0 else 1).trans ?_
    rw [prod_const, ex_coin (by linarith) (by linarith [exp_pos (-mean / m)]),
      show mean * (1 - #S / m - 1) = #S * (-mean / m) by ring, exp_nat_mul]
    simp
  obtain ⟨c, rfl⟩ := exists_eq_sum_avoids φ
  simp only [Law.ex_sum, Law.ex_const_mul, mul_sum, listed, tossed, mul_left_comm (poissonMass _ _)]
  exact hasSum_sum fun S _ => (hasSum_poissonMass_mul_pow _ _).mul_left _

private theorem hasSum_cappedPoisson (nonneg : 0 ≤ mean) (φ : ℕ → ℝ) :
    HasSum (fun k => poissonMass mean k * φ (min k cap)) ((cappedPoisson mean cap).ex φ) := by
  have below : HasSum (fun k => poissonMass mean k * (φ (min k cap) - φ cap)) _ :=
    hasSum_sum_of_ne_finset_zero (s := range cap) fun k beyond => by simp [min_eq_right (not_lt.1 (mt mem_range.2 beyond))]
  refine ((below.add ((hasSum_poissonMass mean).mul_right (φ cap))).congr_fun fun k => by ring).congr_value ?_
  rw [cappedPoisson, Law.ex_ofFinset, abs_of_nonneg nonneg, sum_range_succ, ite_eq_right (lt_irrefl _), sub_mul, sum_mul,
    ← add_sub_assoc, add_sub_right_comm, ← sum_sub_distrib]
  exact congrArg (· + _) (sum_congr rfl fun k mem => by rw [ite_eq_left (mem_range.1 mem), min_eq_left (mem_range.1 mem).le, mul_sub])

/-- Cutting off the list matters only if `Y > cap`, and Markov's inequality for `2 ^ Y` bounds the probability of that. -/
private theorem truncation_close [NeZero m] (nonneg : 0 ≤ mean) :
    Close (exp mean / 2 ^ cap) ((cappedPoisson mean cap).bind fun length => ((unif (Fin m)).iid (Fin length)).map onList)
      ((coin (1 - exp (-mean / m))).iid (Fin m)) := by
  classical
  refine close_of_pr_le fun event => ?_
  let chance (length : ℕ) : ℝ := (((unif (Fin m)).iid (Fin length)).map onList).pr event
  have uncut : HasSum (fun k => poissonMass mean k * chance k) (((coin (1 - exp (-mean / m))).iid (Fin m)).pr event) := by
    simpa only [← Law.pr_eq] using poissonization (m := m) nonneg fun marked => if event marked then 1 else 0
  have markov : HasSum (fun k => poissonMass mean k * 2 ^ k / 2 ^ cap) (exp mean / 2 ^ cap) :=
    ((hasSum_poissonMass_mul_pow mean 2).div_const _).congr_value (by norm_num)
  refine hasSum_le (fun k => ?_) (hasSum_cappedPoisson nonneg chance) (uncut.add markov)
  rw [mul_div_assoc, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (poissonMass_nonneg nonneg k)
  rcases le_total k cap with short | long
  · rw [min_eq_left short]
    exact le_add_of_nonneg_right (by positivity)
  · exact le_add_of_nonneg_of_le (Law.pr_nonneg _ _)
      ((Law.pr_le_one _ _).trans ((one_le_div (by positivity)).2 (pow_le_pow_right₀ one_le_two long)))

/-- The marks differ from independent ones only through at most `m` roundings and the cap. -/
theorem marks_close (nonneg : 0 ≤ mean) (room : cap < m) :
    Close (m * (m / 2 ^ m) + exp mean / 2 ^ cap) (marks m mean cap) ((coin (1 - exp (-mean / m))).iid (Fin m)) := by
  have : NeZero m := ⟨by omega⟩
  have entry := rounded_close (m := m) (μ := unif (Fin m)) ((card_le_univ _).trans (by simp))
  have list (length : ℕ) (mem : length ∈ (cappedPoisson mean cap).support) :=
    have short : (length : ℝ) + 1 ≤ m := by exact_mod_cast (mem_range.1 (support_cappedPoisson mem)).trans_le room
    ((entry.iid (Fin length)).map onList).mono (δ := (m - 1) * (m / 2 ^ m)) (by gcongr; rw [Fintype.card_fin]; linarith)
  rw [marks, dite_eq_left this]
  exact ((((rounded_close (card_support_cappedPoisson.trans room)).bind_left _).trans (.bind_support _ list)).trans
    (truncation_close nonneg)).mono (le_of_eq (by ring))

end ConstantDepthEncryption
