import EKEX.Quantum.Basic
import Shared.Quantum.Programs.Amplify
import Shared.Probability.Concentration.Hoeffding

/-! # From a test with a random oracle to an observer

The probabilities of a test are means over the hash function, but the solver has only one oracle. So the test draws a prefix of 1024
bits and puts it before all its queries. For most oracles, the mean over the prefixes is close to the mean over all hash functions, at
every input. Amplification with `m` applications magnifies the difference by at most about `m²`. -/

noncomputable section
namespace EKEX
open Complexity Shared.Quantum
open Real (sin cos exp)
set_option exponentiation.threshold 3000
variable {G : GateSet} {α : Type} [Bits α] {T g q : ℝ}

/-! ## Averaging over prefixes -/

theorem reads_both [Model] {P X W W' : Type} [Register P] [Register X] [Register W] [Register W'] {V : Oracle → P → X → Matrix W' W ℂ}
    (h : Reads g fun H k => controlled (V H k)) : Reads g fun H (x : X × P) => V H x.2 x.1 :=
  (Runs.rewire h ((IsWiring.comm.prod .refl).trans .assoc) ((IsWiring.comm.prod .refl).trans .assoc)).congr fun H => by
    ext y z
    by_cases first : y.1.1 = z.1.1 <;> by_cases second : y.1.2 = z.1.2 <;> simp [controlled_apply, Prod.ext_iff, first, second]

theorem gives_withPrefix {X O : Type} [Register X] [Register O] {R : Hash → X → Law O} (h : letI := shortModel G; Gives g q R) :
    letI := longModel G
    Gives (g + 2 ^ 10) (q + 2 ^ 10) fun (H : LongHash) x => (unif (Fin 1024 → Bool)).bind fun k => R (fun y => H (Sum.elim k y)) x := by
  obtain ⟨W, _, w, N, ⟨J, _, V, reads, parts⟩, short, law⟩ := h
  have reads := Runs.withPrefix reads
  letI := longModel G
  have reads : Reads g fun (H : LongHash) (x : X × (Fin 1024 → Bool)) => V (fun y => H (Sum.elim x.2 y)) x.1 :=
    reads_both (V := fun (H : LongHash) (k : Fin 1024 → Bool) => V fun y => H (Sum.elim k y)) reads
  exact ((Gives.coins (Fin 1024)).bind (K' := fun (H : LongHash) x => R (fun y => H (Sum.elim x.2 y)) x.1)
    ⟨W, _, w, fun H x => N (fun y => H (Sum.elim x.2 y)) x.1, ⟨J, _, _, reads, fun _ _ => parts _ _⟩, short, fun _ _ => law _ _⟩).mono
    (by rw [Fintype.card_fin]; push_cast; linarith) (by rw [Fintype.card_fin]; push_cast; linarith)

/-- Hoeffding's inequality, for up to 2^(2¹⁰¹) means at once. -/
theorem prefixes_sample {P A B ι : Type} [Fintype P] [DecidableEq P] [Fintype A] [DecidableEq A] [Fintype B] [Nonempty B] [Fintype ι] {n : ℕ}
    (long : Fintype.card P = 1024) (few : Fintype.card ι ≤ 2 ^ n) (hn : n ≤ 2 ^ 101) (F : ι → ((A → Bool) → B) → ℝ)
    (range : ∀ i h, 0 ≤ F i h ∧ F i h ≤ 1) :
    ((unif ((P ⊕ A → Bool) → B)).pr fun H =>
      ¬∀ i, |((unif (P → Bool)).ex fun k => F i fun y => H (Sum.elim k y)) - (unif _).ex (F i)| ≤ 1 / 2 ^ 458) ≤ 1 / 2 ^ 200 := by
  have independent : law (fun (H : (P ⊕ A → Bool) → B) k y => H (Sum.elim k y)) = unif _ :=
    law_bijective (((Equiv.sumArrowEquivProdArrow P A Bool).arrowCongr (.refl B)).trans (.curry _ _ B)).bijective
  have many : (Fintype.card (P → Bool) : ℝ) = 2 ^ 1024 := by rw [Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, long]; rfl
  simp only [not_forall, not_le]
  refine (Law.pr_exists_le_card_mul_const _ (p := 2 * exp (-(n + 201 : ℕ))) fun i => ?_).trans ?_
  · have tail := hoeffding_unif_mean (ι := P → Bool) (ε := 1 / 2 ^ 458) (F i) (range i) (by positivity)
    rw [← pr_unif_comp independent] at tail
    refine (Law.pr_mono _ fun H far => ?_).trans (tail.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) zero_le_two))
    · rw [ex_unif (P → Bool)] at far; exact far.le
    · have : (n : ℝ) ≤ 2 ^ 101 := by exact_mod_cast hn
      rw [many]; push_cast; linarith
  · have : (2 : ℝ) ^ (n + 201) ≤ exp (n + 201 : ℕ) := by
      rw [← mul_one ((n + 201 : ℕ) : ℝ), Real.exp_nat_mul]
      exact pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp 1]) _
    have few : (Fintype.card ι : ℝ) ≤ 2 ^ n := by exact_mod_cast few
    rw [Real.exp_neg, ← mul_assoc, mul_inv_le_iff₀ (Real.exp_pos _)]
    rw [pow_add] at this
    linarith

/-- For most oracles, the test with a random prefix behaves as it does with a random hash function. -/
theorem Tests.average {β : Type} [Register β] {K : Hash → α → Law β} (h : Tests G K g q) (short : len α ≤ 2 ^ 100) (small : len β ≤ 4) :
    ∃ R : LongHash → Raw α → Law β, (letI := longModel G; Gives (g + 2 ^ 14) (q + 2 ^ 10) R) ∧
      Mostly fun H => ∀ x, Close (1 / 2 ^ 458 + g ^ 2 / 2 ^ 2000) (R H (bits x)) ((unif Hash).bind (K · x)) := by
  classical
  obtain ⟨R, h, close⟩ := letI := shortModel G; Draws.decode h small
  have h := gives_withPrefix h
  letI := longModel G
  have outcomes : Fintype.card β ≤ 2 ^ 4 := card_le_two_pow_len.trans (Nat.pow_le_pow_right two_pos small)
  refine ⟨_, h.mono (by linarith) le_rfl, Mostly.mono (prefixes_sample (ι := Raw α × (β → Bool)) (n := len α + Fintype.card β)
    (Fintype.card_fin _) (by simp [pow_add, card_idx]) (by omega) (fun i (H : Hash) => (R H i.1).pr (i.2 ·))
    fun _ _ => ⟨Law.pr_nonneg _ _, Law.pr_le_one _ _⟩) fun H near x =>
      Close.trans (fun E => ?_) (Close.bind (unif Hash) fun H => close H x)⟩
  simpa only [Law.pr_bind, decide_eq_true_eq] using near (bits x, fun b => decide (E b))

/-! ## Amplification is Lipschitz -/

theorem exists_angle {β : Type} (μ : Law β) (E : β → Prop) : ∃ θ, μ.pr E = sin θ ^ 2 :=
  ⟨Real.arcsin √(μ.pr E), by
    rw [Real.sin_arcsin (by linarith [Real.sqrt_nonneg (μ.pr E)]) ((Real.sqrt_le_sqrt (μ.pr_le_one E)).trans Real.sqrt_one.le),
      Real.sq_sqrt (μ.pr_nonneg E)]⟩

theorem abs_amplified_sub_le (m : ℕ) (θ φ : ℝ) : |sin (m * θ) ^ 2 - sin (m * φ) ^ 2| ≤ m ^ 2 * |sin θ ^ 2 - sin φ ^ 2| := by
  have product (a b : ℝ) : sin a ^ 2 - sin b ^ 2 = sin (a + b) * sin (a - b) := by
    rw [Real.sin_add, Real.sin_sub]
    linear_combination sin b ^ 2 * Real.sin_sq_add_cos_sq a - sin a ^ 2 * Real.sin_sq_add_cos_sq b
  have grows (a : ℝ) : |sin (m * a)| ≤ m * |sin a| := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ, add_mul, one_mul, Real.sin_add, add_mul]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
      exacts [(mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans ih,
        mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)]
  rw [product, product, ← mul_add, ← mul_sub, abs_mul, abs_mul]
  exact (mul_le_mul (grows _) (grows _) (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem gain_sq_le (t : ℕ) (θ : ℝ) : gain t θ ^ 2 ≤ (2 * t + 1) ^ 2 := by
  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_gain_le t θ) 2

/-! ## The observers -/

/-- It is enough that the bias is within four times `m²` times the error of the test. -/
theorem bias_of_gives {φ : α → ℝ} {R : LongHash → Raw α → Law Bool} {g' q' size m : ℝ} (h : letI := longModel G; Gives g' q' R)
    (bounded : ∀ x, |φ x| ≤ 1) (fits : g' + 2 ^ 10 * (q' + 1) ≤ T) (g0 : 0 ≤ g) (hg : g ≤ size) (pos : 1 ≤ m) (few : m ≤ 2 ^ 20 * size)
    (hT : m * size ≤ T)
    (near : Mostly fun H => ∀ x, |((R H (bits x)).ex fun b => weight (some b)) - φ x| ≤ 4 * m ^ 2 * (1 / 2 ^ 458 + g ^ 2 / 2 ^ 2000)) :
    (observers G).Bias φ T := by
  letI := longModel G
  refine ⟨bounded, _, ⟨_, _, h.draws, by rw [len_bool]; push_cast; linarith⟩, near.mono fun H near x => ?_⟩
  rcases le_total T (2 ^ 432) with small | large
  · have : g ^ 2 ≤ (2 ^ 432) ^ 2 := pow_le_pow_left₀ g0 (by nlinarith) 2
    have square : m ^ 2 ≤ 2 ^ 20 * T := by nlinarith
    linarith [near x, mul_le_mul_of_nonneg_left this (sq_nonneg m), sq_nonneg m]
  · exact (abs_sub _ _).trans (by linarith [bounded x, (R H (bits x)).abs_ex_le_const fun b => abs_weight_le_one (some b)])

theorem ex_sign (μ : Law Bool) : (μ.ex fun b => weight (some b)) = 1 - 2 * μ.mass true := by
  have := μ.sum_mass
  simp only [Law.ex_eq_sum_mass, Fintype.sum_bool, weight] at this ⊢
  linarith

variable {size : ℝ} {m : ℕ} {θ ξ : α → ℝ}

/-- **Amplifying a test that answers with a sign or not at all.** -/
theorem Tests.signed {K : Hash → α → Law (Option Bool)} (h : Tests G K g q) (short : len α ≤ 2 ^ 100) (fits : g + q + 2 ^ 40 ≤ size)
    (few : m ≤ 2 ^ 20 * size) (odd : Odd m) (answers : ∀ x, ((unif Hash).ex fun H => (K H x).pr (· ≠ none)) = sin (θ x) ^ 2)
    (leans : ∀ x, ((unif Hash).ex fun H => (K H x).ex weight) = ξ x * sin (θ x) ^ 2) :
    (observers G).Bias (fun x => ξ x * sin (m * θ x) ^ 2) (m * size + 2 ^ 11 * q) := by
  obtain ⟨g0, q0⟩ := letI := shortModel G; Draws.nonneg h
  obtain ⟨R, h, near⟩ := h.average short (by rw [len_answer]; omega)
  letI := longModel G
  obtain ⟨t, rfl⟩ := odd
  have lipschitz := abs_amplified_sub_le (2 * t + 1)
  push_cast at few lipschitz ⊢
  have t0 := Nat.cast_nonneg (α := ℝ) t
  obtain ⟨R', h, amplified⟩ := h.amplify (good := Option.isSome)
    (IsProj.hasCirc fun _ => .inl ⟨.inl (), funext fun o => by cases o <;> rfl⟩) t
  have lean_le (μ : Law (Option Bool)) : |μ.ex weight| ≤ μ.pr (· ≠ none) := by
    rw [Law.pr_eq]
    exact (μ.abs_ex_le _).trans (μ.ex_mono (by rintro (_ | _ | _) <;> simp [weight]))
  have target x : ξ x * sin ((2 * t + 1) * θ x) ^ 2 = gain t (θ x) ^ 2 * ((unif Hash).bind (K · x)).ex weight := by
    rw [Law.ex_bind, leans, ← gain_mul_sin]; ring
  refine bias_of_gives (g := g) (size := size) (m := 2 * t + 1) (h.bind (((Gives.coins (Fin 1)).bind (.of_circuit
    (HasCirc.table fun z : Option Bool × (Fin 1 → Bool) => z.1.getD (z.2 0)))).ignore .comm)) (fun x => ?_) ?_ g0 (by linarith)
    (by linarith) few (by linarith) (near.mono fun H near x => ?_)
  · rw [target, abs_mul, abs_of_nonneg (sq_nonneg _)]
    refine (mul_le_mul_of_nonneg_left ((lean_le _).trans (answers x).le) (sq_nonneg _)).trans ?_
    rw [← mul_pow, gain_mul_sin]; exact Real.sin_sq_le_one _
  · norm_num [len_prod, len_answer, len_bool, len_fun]; nlinarith
  obtain ⟨φ, angle⟩ := exists_angle (R H (bits x)) (· ≠ none)
  have amplified := amplified H (bits x) φ (angle ▸ Law.pr_congr _ fun _ => Option.isSome_iff_ne_none)
  have scaled : (R' H (bits x)).ex weight = gain t φ ^ 2 * (R H (bits x)).ex weight := by
    simp only [Law.ex_eq_sum_mass, Finset.mul_sum]
    exact Finset.sum_congr rfl fun | none, _ => by simp [weight] | some b, _ => by rw [(amplified _).2 rfl, mul_assoc]
  have rate := near x (· ≠ none)
  have lean := (near x).abs_ex_sub_le_mul (φ := weight) (fun o => (abs_le.1 (abs_weight_le_one o)).1) fun o => (abs_le.1 (abs_weight_le_one o)).2
  have small := (lean_le ((unif Hash).bind (K · x))).trans (answers x).le
  rw [angle, Law.pr_bind, answers] at rate
  rw [target, Law.ex_bind (R' H _)]
  simp only [Law.ex_bind (unif (Fin 1 → Bool)), Law.ex_pure, ex_getD]
  change |(R' H (bits x)).ex weight - _| ≤ _
  rw [scaled]
  generalize (R H (bits x)).ex weight = l', ((unif Hash).bind (K · x)).ex weight = l, 1 / 2 ^ 458 + g ^ 2 / 2 ^ 2000 = δ at rate lean small ⊢
  have m2 := sq_nonneg (2 * t + 1 : ℝ)
  calc _ = |gain t φ ^ 2 * (l' - l) + l * (gain t φ ^ 2 - gain t (θ x) ^ 2)| := by congr 1; ring
    _ ≤ (2 * t + 1) ^ 2 * (2 * δ) + |sin (θ x) ^ 2 * (gain t φ ^ 2 - gain t (θ x) ^ 2)| := by
      refine (abs_add_le _ _).trans ?_
      simp only [abs_mul, abs_of_nonneg (sq_nonneg (_ : ℝ))]
      exact add_le_add (mul_le_mul (gain_sq_le _ _) (by linarith) (abs_nonneg _) m2) (mul_le_mul_of_nonneg_right small (abs_nonneg _))
    _ = (2 * t + 1) ^ 2 * (2 * δ) + |sin ((2 * t + 1) * φ) ^ 2 - sin ((2 * t + 1) * θ x) ^ 2 - gain t φ ^ 2 * (sin φ ^ 2 - sin (θ x) ^ 2)| := by
      simp only [← gain_mul_sin]; congr 2; ring
    _ ≤ (2 * t + 1) ^ 2 * (2 * δ) + ((2 * t + 1) ^ 2 * δ + (2 * t + 1) ^ 2 * δ) := by
      refine add_le_add le_rfl ((abs_sub _ _).trans (add_le_add ((lipschitz _ _).trans (mul_le_mul_of_nonneg_left rate m2)) ?_))
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul (gain_sq_le _ _) rate (abs_nonneg _) m2
    _ = _ := by ring

/-- **Amplifying a test that accepts or not.** -/
theorem Tests.unsigned {K : Hash → α → Law Bool} (h : Tests G K g q) (short : len α ≤ 2 ^ 100) (fits : g + q + 2 ^ 40 ≤ size)
    (few : m ≤ 2 ^ 20 * size) (pos : 0 < m) (accepts : ∀ x, ((unif Hash).ex fun H => (K H x).mass true) = sin (θ x) ^ 2) :
    (observers G).Bias (fun x => 2 * sin (m * θ x) ^ 2 - 1) (m * size + 2 ^ 11 * q) := by
  obtain ⟨g0, q0⟩ := letI := shortModel G; Draws.nonneg h
  obtain ⟨R, h, near⟩ := h.average short (by rw [len_bool]; omega)
  letI := longModel G
  have pos : (1 : ℝ) ≤ m := by exact_mod_cast pos
  obtain ⟨R', h, amplified⟩ : ∃ R' : LongHash → Raw α → Law Bool, Gives (m * (g + q + 2 ^ 15) + 600 * q + 2 ^ 20) (q + 2 ^ 10) R' ∧
      ∀ H r φ, (R H r).pr (· = true) = sin φ ^ 2 → (R' H r).mass true = 1 - sin (m * φ) ^ 2 := by
    obtain ⟨t, rfl | rfl⟩ : ∃ t, m = 2 * t ∨ m = 2 * t + 1 := ⟨m / 2, by omega⟩ <;> push_cast at pos ⊢
    · obtain ⟨R', h, echo⟩ := h.echo IsProj.id.hasCirc t
      exact ⟨R', h.mono (by linarith) le_rfl, fun H r φ angle => (echo H r φ angle).trans (Real.cos_sq' _)⟩
    · obtain ⟨R', h, amplified⟩ := h.amplify IsProj.id.hasCirc t
      refine ⟨_, (h.map (c := 2 ^ 10) ⟨_, HasCirc.table not, by norm_num [len_bool]⟩).mono (by linarith) le_rfl, fun H r φ angle => ?_⟩
      rw [← gain_mul_sin, mul_pow, ← angle, ← Law.mass_def, ← (amplified H r φ angle true).2 rfl, Law.mass_map, Law.mass_def, ← Law.pr_not]
      simp
  refine bias_of_gives (g := g) h (fun x => abs_le.2 ⟨by linarith [sq_nonneg (sin (m * θ x))], by linarith [Real.sin_sq_le_one (m * θ x)]⟩)
    (by nlinarith) g0 (by linarith) pos few (by linarith) (near.mono fun H near x => ?_)
  obtain ⟨φ, angle⟩ := exists_angle (R H (bits x)) (· = true)
  have rate := near x (· = true)
  rw [angle, Law.pr_bind, show ((unif Hash).ex fun H => (K H x).pr (· = true)) = _ from accepts x] at rate
  have := abs_le.1 ((abs_amplified_sub_le m φ (θ x)).trans (mul_le_mul_of_nonneg_left rate (sq_nonneg _)))
  rw [ex_sign, amplified H _ φ angle, abs_le]
  constructor <;> linarith [this.1, this.2]

/-- **Block encoding.** An observer gives a coin whose amplitude for `true` is the absolute value of the bias. -/
theorem exists_coin {φ : α → ℝ} (h : (observers G).Bias φ T) (large : 2 ^ 60 ≤ T) :
    ∃ K : LongHash → α → Law Bool, Quantum G K (2.001 * T) ∧
      Mostly fun H => ∀ x, abs (√((K H x).mass true) - |φ x|) ≤ T / 2 ^ 430 := by
  letI := longModel G
  obtain ⟨R, g, q, h, size, near⟩ := exists_gives h
  obtain ⟨R', h', echo⟩ := h.echo IsProj.id.hasCirc 1
  refine ⟨_, ⟨_, _, h'.draws, by rw [len_bool]; push_cast; linarith [h.nonneg.2]⟩, near.mono fun H near x => ?_⟩
  obtain ⟨θ, angle⟩ := exists_angle (R H (bits x)) (· = true)
  rw [echo H _ θ angle, Real.sqrt_sq_eq_abs]
  refine (abs_abs_sub_abs_le _ _).trans (le_of_eq_of_le ?_ (near x))
  rw [ex_sign, Law.mass_def, angle, Nat.cast_one, mul_one, Real.cos_two_mul, Real.cos_sq']
  congr 1; ring

end EKEX
