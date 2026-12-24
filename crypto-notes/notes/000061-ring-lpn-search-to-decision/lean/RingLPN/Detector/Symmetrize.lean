import RingLPN.Detector.Fingerprints
import RingLPN.Noise.Mixing
import Shared.LinearAlgebra.GrowthTactic

/-! # Making the distinguisher symmetric (Lemma 5.1)

The paper's `D*` picks its hybrid `(i, t)` at random. Ours takes it as a parameter, for the solver to guess. -/

noncomputable section
namespace RingLPN
open Complexity Filter Finset

variable {n ℓ : ℕ} [NeZero n]

/-- Add `2 t` random monomials to sample `i`, make the later samples uniform, and run `D`. -/
def hybrid (D : Distinguisher n ℓ) (i : Fin ℓ) (t : ℕ) : Distinguisher n ℓ := fun S =>
  (Law.pi fun i' : Fin ℓ => if i'.val < i.val then .pure 0 else if i' = i then monomials n (2 * t) else unif (R n)).bind
    fun y => D (addErrors S y)

/-- The paper's `D*`: apply a random affine map, make the secret uniform, and run the hybrid. -/
def symmetrized [Fact n.Prime] (D : Distinguisher n ℓ) (i : Fin ℓ) (t : ℕ) : Distinguisher n ℓ := fun S =>
  (unif (Affine n)).bind fun π => (unif (R n)).bind fun s =>
    hybrid D i t (samplesOf (move i π fun i' => (S i').1) s (move i π fun i' => (S i').2))

/-- The probability that `D` accepts samples with the secret `s`, the errors `x` and uniform multipliers. -/
def acceptance (D : Distinguisher n ℓ) (s : R n) (x : Errors n ℓ) : ℝ :=
  (unif (Fin ℓ → R n)).ex fun a => (D (samplesOf a s x)).pr (· = 1)

/-- The detector that is made from the distinguisher `D`. -/
@[simps] def detector [Fact n.Prime] (D : Distinguisher n ℓ) (i : Fin ℓ) (t K : ℕ) (μ : ℝ) : Detector n ℓ :=
  ⟨acceptance (symmetrized D i t) 0, i, K, μ⟩

/-- The same probability for a uniform secret. -/
def meanAcceptance (D : Distinguisher n ℓ) (x : Errors n ℓ) : ℝ := (unif (R n)).ex fun s => acceptance D s x

section
variable (D : Distinguisher n ℓ) (i : Fin ℓ) (t : ℕ) (s : R n) (x : Errors n ℓ)

theorem acceptance_nonneg : 0 ≤ acceptance D s x := Law.ex_nonneg _ _ fun _ => Law.pr_nonneg ..
theorem acceptance_le_one : acceptance D s x ≤ 1 := Law.ex_le_const _ fun _ => Law.pr_le_one ..

/-- Uniform pairs are samples with uniform errors. -/
theorem decisionAdvantage_eq_meanAcceptance (ψ : Law (R n)) : decisionAdvantage D ψ =
    |(ψ.iid (Fin ℓ)).ex (meanAcceptance D) - ((unif (R n)).iid (Fin ℓ)).ex (meanAcceptance D)| := by
  have pairs : unif (Samples n ℓ) = (unif (R n)).bind fun s => samples ℓ (unif (R n)) s := by
    rw [samples_unif, Law.bind_const]
  have accepts (ψ : Law (R n)) :
      (((unif (R n)).bind (samples ℓ ψ)).bind D).pr (· = 1) = (ψ.iid (Fin ℓ)).ex (meanAcceptance D) := by
    simp only [Law.pr_bind, Law.ex_bind, samples, iid_sample]
    exact Law.ex_comm ..
  rw [decisionAdvantage, Cryptography.advantage, pairs, accepts, accepts]

theorem meanAcceptance_hybrid : meanAcceptance (hybrid D i t) x =
    (Law.pi fun i' : Fin ℓ => if i'.val < i.val then .pure 0 else if i' = i then monomials n (2 * t) else unif (R n)).ex
      fun y => meanAcceptance D (x + y) := by
  simp only [meanAcceptance, acceptance, hybrid, Law.pr_bind, addErrors_samplesOf, Law.ex_comm _ (Law.pi _)]

/-- The next hybrid flips two more random positions. -/
theorem meanAcceptance_hybrid_succ : meanAcceptance (hybrid D i (t + 1)) x = (unif (ZMod n)).ex fun j =>
    (unif (ZMod n)).ex fun j' => meanAcceptance (hybrid D i t) (x + errorAt i j + errorAt i j') := by
  have update (χ : Law (R n)) : (fun i' : Fin ℓ => if i'.val < i.val then .pure 0 else if i' = i then χ else unif (R n)) =
      Function.update (fun i' : Fin ℓ => if i'.val < i.val then .pure 0 else unif (R n)) i χ :=
    funext fun i' => by by_cases eq : i' = i <;> simp [eq]
  simp only [meanAcceptance_hybrid, update, Law.pi_update, Law.ex_bind, Law.ex_map, Nat.mul_succ, ex_monomials_succ,
    ← update_add_errorAt, Law.ex_comm (monomials n _) (unif _), Law.ex_comm (Law.pi _) (unif _)]
  repeat refine Law.ex_congr _ fun _ => ?_
  congr 3
  ring

end

variable [Fact n.Prime]

/-- **Lemma 5.1(a).** The acceptance probability of `D*` does not depend on the secret. -/
theorem acceptance_symmetrized (D : Distinguisher n ℓ) (i : Fin ℓ) (t : ℕ) (s : R n) (x : Errors n ℓ) :
    acceptance (symmetrized D i t) s x = (unif (Affine n)).ex fun π => meanAcceptance (hybrid D i t) (move i π x) := by
  refine (Law.ex_comm _ (unif (Affine n)) _).trans (Law.ex_congr _ fun π => ?_)
  have moved (a : Fin ℓ → R n) (s' : R n) : samplesOf (move i π a) s' (move i π ((fun i' => a i' * s) + x)) =
      samplesOf (move i π a) (s' + s.reindex (π.1.val * ·)) (move i π x) :=
    funext fun i' => Prod.ext rfl (by simp only [samplesOf, move_add, Pi.add_apply, move_mul]; ring)
  have uniform : law (move i π) = unif (Fin ℓ → R n) := law_bijective <| Finite.injective_iff_bijective.1 fun a b eq =>
    funext fun i' => R.ofTable.symm.injective <|
      (Finite.surjective_of_injective (Affine.injective π.1 (if i' = i then π.2 else 0))).injective_comp_right
        (R.ofTable.injective (congrFun eq i'))
  rw [meanAcceptance, ← ex_unif_comp (law_add_right (s.reindex (π.1.val * ·)))]
  refine (Law.ex_comm _ (unif (R n)) _).trans (Law.ex_congr _ fun s' => ?_)
  refine Eq.trans (Law.ex_congr _ fun a => ?_) (ex_unif_comp uniform _)
  exact congrArg (fun S => (hybrid D i t S).pr (· = 1)) (moved a s')

/-- It is an invariant function of the errors, because the affine maps form a group. -/
theorem detector_valid (D : Distinguisher n ℓ) (i : Fin ℓ) (t K : ℕ) {μ : ℝ} (h : 1 ≤ μ) : (detector D i t K μ).Valid := by
  refine ⟨fun x => acceptance_nonneg .., fun x => acceptance_le_one .., fun σ x => ?_, h⟩
  let after (π : Affine n) : Affine n := (⟨σ.1.val * π.1.val, mul_ne_zero σ.1.2 π.1.2⟩, σ.apply π.2)
  have compose (π : Affine n) : move i π (move i σ x) = move i (after π) x :=
    funext fun i' => R.ext fun j => congrArg (x i').coeff (by simp only [after, Affine.apply]; split_ifs <;> ring)
  have injective : Function.Injective after := fun π π' eq =>
    Prod.ext (Subtype.ext (mul_left_cancel₀ σ.1.2 (congrArg (·.1.val) eq))) (Affine.injective σ.1 σ.2 (congrArg (·.2) eq))
  simp only [detector, acceptance_symmetrized, compose]
  exact ex_unif_comp (law_bijective (Finite.injective_iff_bijective.1 injective)) fun π =>
    meanAcceptance (hybrid D i t) (move i π x)

/-! ## The hybrid argument -/

/-- The probability that `D` accepts in hybrid `(i, t)`. -/
def hybridAcceptance (D : Distinguisher n ℓ) (ν : ℝ) (i : Fin ℓ) (t : ℕ) : ℝ :=
  (errors n ℓ ν).ex (meanAcceptance (hybrid D i t))

/-- The slope of the detector is the difference between neighbouring hybrids. -/
theorem slope_detector (D : Distinguisher n ℓ) (i : Fin ℓ) (t K : ℕ) (μ : ℝ) :
    (detector D i t K μ).slope = hybridAcceptance D (K * μ) i t - hybridAcceptance D (K * μ) i (t + 1) := by
  have flips (π : Affine n) (x : Errors n ℓ) : meanAcceptance (hybrid D i (t + 1)) (move i π x) =
      (unif (ZMod n)).ex fun j => (unif (ZMod n)).ex fun j' =>
        meanAcceptance (hybrid D i t) (move i π (x + errorAt i j + errorAt i j')) := by
    simp only [meanAcceptance_hybrid_succ, move_add_errorAt]
    refine Eq.trans (Law.ex_congr _ fun j => ?_) (π.ex_apply _)
    exact π.ex_apply fun j' => meanAcceptance (hybrid D i t) (move i π (x + errorAt i (π.apply j) + errorAt i j'))
  simp only [Detector.slope, detector, acceptance_symmetrized, Law.ex_sub, Law.ex_comm _ (unif (Affine n)), ← flips,
    ex_errors_move, hybridAcceptance, Law.ex_const]

/-- If a sequence moves by `m ε` in `m` steps, then it moves by `ε` in one of them. -/
theorem exists_large_step (p : ℕ → ℝ) {m : ℕ} {ε : ℝ} (pos : 0 < m) (far : m * ε ≤ |p m - p 0|) :
    ∃ t < m, ε ≤ |p (t + 1) - p t| := by
  rw [← sum_range_sub] at far
  simpa using exists_le_of_sum_le (s := range m) (f := fun _ => ε) ⟨0, mem_range.2 pos⟩
    (le_trans (by simpa using far) (abs_sum_le_sum_abs (fun t => p (t + 1) - p t) _))

/-- **Lemma 5.1(b).** In some hybrid, two more random monomials change the acceptance probability noticeably. -/
theorem exists_slope (D : Distinguisher n ℓ) {K L : ℕ} {μ δ : ℝ} (hℓ : 1 ≤ ℓ) (hL : 0 < L)
    (mixes : Close (δ / 2) (poisson n (K * μ) ⋆ monomials n (2 * L)) (unif (R n)))
    (distinguishes : ℓ * δ ≤ decisionAdvantage D (poisson n (K * μ))) :
    ∃ i, ∃ t < L, δ / (2 * L) ≤ |(detector D i t K μ).slope| := by
  set ψ := poisson n (K * μ)
  -- the first `i` samples are real, and the others are uniform
  let p (i : ℕ) : ℝ := (Law.pi fun i' : Fin ℓ => if i'.val < i then ψ else unif (R n)).ex (meanAcceptance D)
  have ends : decisionAdvantage D ψ = |p ℓ - p 0| := by simp [decisionAdvantage_eq_meanAcceptance, p]
  obtain ⟨i, hi, step⟩ := exists_large_step p hℓ (ends ▸ distinguishes)
  have absorb : ψ ⋆ unif (R n) = unif (R n) := (Law.bind_congr _ fun x => law_add_left x).trans (Law.bind_const ..)
  have asProduct (t : ℕ) : hybridAcceptance D (K * μ) ⟨i, hi⟩ t = (Law.pi fun i' : Fin ℓ =>
      if i'.val < i then ψ else if i'.val = i then ψ ⋆ monomials n (2 * t) else unif (R n)).ex (meanAcceptance D) := by
    rw [hybridAcceptance, funext (meanAcceptance_hybrid D _ t), ← ex_conv, ← pi_conv]
    simp only [apply_ite (conv _), conv_zero, Fin.ext_iff]
    rw [absorb]
  have first : hybridAcceptance D (K * μ) ⟨i, hi⟩ 0 = p (i + 1) := by
    rw [asProduct, monomials_zero, conv_zero]
    exact congrArg (fun χ => (Law.pi χ).ex (meanAcceptance D)) (funext fun i' => by split_ifs <;> first | rfl | omega)
  have last : |hybridAcceptance D (K * μ) ⟨i, hi⟩ L - p i| ≤ δ / 2 := by
    rw [asProduct]
    refine ((Close.pi (e := fun i' : Fin ℓ => if i' = ⟨i, hi⟩ then δ / 2 else 0) fun i' => ?_).abs_ex_sub_le
      (fun _ => Law.ex_nonneg _ _ fun _ => acceptance_nonneg ..)
      fun _ => Law.ex_le_const _ fun _ => acceptance_le_one ..).trans (by simp)
    simp only [Fin.ext_iff]
    split_ifs
    exacts [.of_eq rfl mixes.nonneg, mixes, .refl _, .refl _]
  obtain ⟨t, ht, large⟩ := exists_large_step (hybridAcceptance D (K * μ) ⟨i, hi⟩) (ε := δ / (2 * L)) hL <| by
    have : (0 : ℝ) < L := Nat.cast_pos.2 hL
    rw [first, abs_sub_comm, show L * (δ / (2 * L)) = δ / 2 by field_simp]
    linarith [abs_sub_le (p (i + 1)) (hybridAcceptance D (K * μ) ⟨i, hi⟩ L) (p i)]
  exact ⟨⟨i, hi⟩, t, ht, by rwa [slope_detector, abs_sub_comm]⟩

open Real in
/-- Every distinguisher with a noticeable advantage has noticeable fingerprints (Lemmas 5.1 and 5.4, and (6.1)). -/
theorem exists_fingerprints (c : ℕ) : ∀ᶠ n : Nat.Primes in cofinite, ∀ (ℓ K : ℕ) (μ : ℝ) (D : Distinguisher n ℓ),
    1 ≤ ℓ → 1 ≤ μ → lg n ^ 2 ≤ K * μ → ℓ / (2 * (n : ℝ) ^ c) ≤ decisionAdvantage D (poisson n (K * μ)) →
      ∃ i, ∃ t < n.val ^ 2, √n / (n : ℝ) ^ (2 * c + 4) ≤ (detector D i t K μ).V 1 := by
  let r (n : ℕ) : ℕ := ⌈(n : ℝ) ^ (1 / 8 : ℝ)⌉₊
  have sizes : ∀ᶠ n : ℕ in atTop, 0 < r n ∧ n * r n ≤ n ^ 2 ∧ 32 * √n * r n ^ 2 ≤ n ∧
      n * exp (-(8 * r n)) ≤ (1 / (2 * (n : ℝ) ^ c)) ^ 2 / 8 ∧ 2 * exp (-lg n ^ 2) ≤ 1 / (2 * (n : ℝ) ^ c) := by
    simp only [r]
    growth
  filter_upwards [sizes.primes] with n ⟨r0, short, small, enough, noisy⟩ ℓ K μ D hℓ hμ hw distinguishes
  have two : (2 : ℝ) ≤ n := by exact_mod_cast n.2.two_le
  have pos : (0 : ℝ) < n := cast_pos
  have r0' : (0 : ℝ) < r n := Nat.cast_pos.2 r0
  have δ1 : 1 / (2 * (n : ℝ) ^ c) ≤ 1 / 2 := by gcongr; linarith [one_le_pow₀ (n := c) (by linarith : (1 : ℝ) ≤ n)]
  have noisy' : 2 * exp (-(K * μ)) ≤ 1 / (2 * (n : ℝ) ^ c) := le_trans (by gcongr) noisy
  have hK : 1 ≤ K := Nat.pos_of_ne_zero fun eq => by
    simp only [eq, Nat.cast_zero, zero_mul, neg_zero, exp_zero] at noisy'
    linarith
  have mixes := close_unif_of_monomials (n := n) (L := n * r n) (by positivity) noisy' (by linarith)
    (by rwa [Nat.cast_mul, mul_div_assoc, mul_div_cancel_left₀ _ pos.ne'])
  obtain ⟨i, t, ht, slope⟩ := exists_slope D hℓ (Nat.mul_pos n.2.pos r0) mixes (by rwa [mul_one_div])
  refine ⟨i, t, ht.trans_le short, le_trans ?_ ((detector_valid D i t K hμ).slope_sq_le hK)⟩
  have rate : 1 / (2 * n) ≤ rate n μ := by
    have : exp (-(2 * μ / n)) ≤ 1 - 2 / n / 2 :=
      le_trans (by gcongr; linarith) (exp_neg_le_one_sub_half (by positivity) ((div_le_one pos).2 two))
    rw [rate]
    linarith [show (1 / (2 * n) : ℝ) = 2 / n / 4 by field_simp; norm_num]
  calc √n / (n : ℝ) ^ (2 * c + 4) = 32 * √n * r n ^ 2 / (32 * r n ^ 2 * (n : ℝ) ^ (2 * c + 4)) := by field_simp
    _ ≤ n / (32 * r n ^ 2 * (n : ℝ) ^ (2 * c + 4)) := by gcongr
    _ = 1 / (2 * n) * (1 / (2 * (n : ℝ) ^ c) / (2 * (n * r n : ℕ))) ^ 2 := by push_cast; field_simp; ring
    _ ≤ _ := mul_le_mul rate ((pow_le_pow_left₀ (by positivity) slope 2).trans_eq (sq_abs _)) (sq_nonneg _)
      (rate_nonneg (zero_le_one.trans hμ))

end RingLPN
