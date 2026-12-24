import PlantedClique.Contiguity.Fourier
import Shared.Probability.Fourier.Tensorization

/-!
# From some instances to nearly all (Lemma 13.9)

A test may accept only a small fraction of the planted instances. But from nearly every instance, adding noise leads
into that fraction with noticeable probability. This is Borell's reverse hypercontractive inequality. The shared library
has it for uniform signs, and we need it for biased ones.
-/

noncomputable section

namespace PlantedClique

open CliqueToHypergraph Cube

/-- The inequality holds if `a` and `b` are drawn together half of the time, and independently otherwise. For their
covariance enters the two Cauchy–Schwarz bounds with opposite signs. -/
private theorem sq_mul_sq_le_midpoint {Ω : Type} (J : Law Ω) (a b : Ω → ℝ) : J.ex a ^ 2 * J.ex b ^ 2
    ≤ ((J.ex fun ω => a ω ^ 2 * b ω ^ 2) + (J.ex fun ω => a ω ^ 2) * J.ex fun ω => b ω ^ 2) / 2 := by
  have together := J.ex_sq_le fun ω => a ω * b ω
  have apart := J.ex_mul_sq_le a fun ω => 2 * J.ex b - b ω
  simp only [mul_pow, mul_sub, sub_sq, Law.ex_sub, Law.ex_add, Law.ex_const, Law.ex_const_mul, Law.ex_mul_const]
    at together apart
  linarith [sq_nonneg ((J.ex fun ω => a ω * b ω) - J.ex a * J.ex b)]

/-- A sign of mean `m`, and a second sign whose mean depends on it. -/
private def signPair (m : ℝ) (next : Bool → ℝ) : Law (Bool × Bool) :=
  (randomSign m).bind fun x => (randomSign (next x)).map (x, ·)

/-- The law of a sign and its noisy copy is of that kind. It is the average of a law `J`, in which the copy depends on
the sign twice as much, and of the product of the marginals of `J`. -/
private theorem signPair_is_midpoint {m : ℝ} (hm : |m| ≤ 1) : ∃ J : Law (Bool × Bool), ∀ a b : Bool → ℝ,
    ((signPair m (1 / 4 * sgn ·)).ex fun ω => a ω.1 * b ω.2)
      = ((J.ex fun ω => a ω.1 * b ω.2) + (J.ex fun ω => a ω.1) * J.ex fun ω => b ω.2) / 2 := by
  have noisy (x : Bool) : clip (1 / 4 * sgn x) = 1 / 4 * sgn x := clip_of_abs_le (by cases x <;> norm_num)
  have twice (x : Bool) : clip (sgn x / 2 - m / 4) = sgn x / 2 - m / 4 := clip_of_abs_le (by grind [sgn])
  refine ⟨signPair m (sgn · / 2 - m / 4), fun a b => ?_⟩
  -- Write out both sides over the four outcomes.
  simp only [signPair, Law.ex_bind, Law.ex_map, Law.ex_const]
  simp only [ex_randomSign (_ * _), ex_randomSign (_ - _), noisy, twice]
  simp only [ex_randomSign, clip_of_abs_le hm, sgn_true, sgn_false]
  ring

/-- So the inequality holds for one sign. -/
private theorem one_sign {m : ℝ} (hm : |m| ≤ 1) :
    (signPair m (1 / 4 * sgn ·)).ReverseHypercontractive Prod.fst Prod.snd 2 2 := fun a b _ _ => by
  obtain ⟨J, average⟩ := signPair_is_midpoint hm
  have first : ((signPair m (1 / 4 * sgn ·)).ex fun ω => a ω.1) = J.ex fun ω => a ω.1 := by
    simpa using average a fun _ => 1
  have second : ((signPair m (1 / 4 * sgn ·)).ex fun ω => b ω.2) = J.ex fun ω => b ω.2 := by
    simpa using average (fun _ => 1) b
  simp only [Real.rpow_two, first, second, average (a · ^ 2) (b · ^ 2)]
  exact sq_mul_sq_le_midpoint J _ _

variable {I : Type} [Fintype I] {μ : I → ℝ}

/-- **Borell's inequality,** for signs of mean `μ` and a copy in which each is kept with probability 1/4. -/
theorem reverse_hypercontractive (hμ : ∀ i, |μ i| ≤ 1) {a b : (I → Bool) → ℝ} (ha : ∀ y, 0 ≤ a y) (hb : ∀ y, 0 ≤ b y) :
    (signs μ).ex a ^ 2 * (weaken (1 / 4) (signs μ)).ex b ^ 2
      ≤ (signs μ).ex fun y => a y ^ 2 * (signs fun i => 1 / 4 * sgn (y i)).ex fun y' => b y' ^ 2 := by
  simpa only [Real.rpow_two, signPair, Law.pi_bind, Law.pi_map, Law.ex_bind, Law.ex_map, Law.ex_const, Law.ex_const_mul,
    weaken, signs] using Law.ReverseHypercontractive.pi (fun i => one_sign (hμ i)) a b ha hb

/-- **Lemma 13.9.** Suppose that `f` accepts signs of mean `μ / 4` with probability at least `x`. Then signs of mean `μ`
have, except with probability `ζ`, a noisy copy that is accepted with probability at least `ζ x²`. -/
theorem pr_noiseOp_lt_le {f : (I → Bool) → ℝ} {x ζ : ℝ} (nonneg : ∀ y, 0 ≤ f y) (le_one : ∀ y, f y ≤ 1)
    (hμ : ∀ i, |μ i| ≤ 1) (hx : 0 ≤ x) (accepts : x ≤ (signs fun i => μ i / 4).ex f) (hζ : 0 ≤ ζ) :
    ((signs μ).pr fun y => noiseOp (1 / 4) f y < ζ * x ^ 2) ≤ ζ := by
  classical
  have quarter : |(1 / 4 : ℝ)| ≤ 1 := by norm_num
  simp only [noiseOp_eq_ex_signs quarter]
  obtain rfl | hx := hx.eq_or_lt
  · exact (Law.pr_eq_zero _ fun y => by simpa using Law.ex_nonneg _ _ nonneg).trans_le hζ
  let copy (y : I → Bool) := signs fun i => 1 / 4 * sgn (y i)
  let bad (y : I → Bool) : Prop := (copy y).ex f < ζ * x ^ 2
  -- Apply the inequality to the indicator of the bad inputs and to `f`, and use `f² ≤ f`.
  have key : (signs μ).pr bad ^ 2 * x ^ 2 ≤ (signs μ).pr bad * (ζ * x ^ 2) :=
    calc _ ≤ ((signs μ).ex fun y => if bad y then 1 else 0) ^ 2 * (weaken (1 / 4) (signs μ)).ex f ^ 2 := by
          rw [← Law.pr_eq, weaken_signs quarter hμ]
          gcongr
          simpa only [one_div_mul_eq_div] using accepts
      _ ≤ (signs μ).ex fun y => (if bad y then 1 else 0) ^ 2 * (copy y).ex fun y' => f y' ^ 2 :=
          reverse_hypercontractive hμ (fun _ => by positivity) nonneg
      _ ≤ (signs μ).ex fun y => (if bad y then 1 else 0) * (ζ * x ^ 2) := Law.ex_mono _ fun y => by
          have square := (copy y).ex_mono fun y' => pow_le_of_le_one (nonneg y') (le_one y') two_ne_zero
          split_ifs with low
          · simpa only [one_pow, one_mul] using square.trans low.le
          · simp
      _ = _ := by rw [Law.ex_mul_const, ← Law.pr_eq]
  by_contra! often : ζ < (signs μ).pr bad
  linarith [mul_pos (mul_pos (hζ.trans_lt often) (sub_pos.2 often)) (pow_pos hx 2)]

end PlantedClique
