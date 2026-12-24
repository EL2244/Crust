import NumberPartitioning.Solver.Basic
import NumberPartitioning.Solver.Waves
import NumberPartitioning.Background.Quantum.Residues
import NumberPartitioning.Background.Polynomial

/-!
# Regev's quantum step (Lemma 5.2)

The sum `Y` of the states `e(-st/q) ψ_s` over all `s` is supported on the solutions of `⟨x, a⟩ = t`. A circuit can prepare
that sum with a label `s` on each term, and erases the label by running an algorithm that finds `s` with probability `η`.
What survives is a vector `V` whose mean inner product with `Y` is `η`. So a measurement gives a solution with probability at
least `η²`.
-/

noncomputable section
namespace NumberPartitioning
open Matrix Complexity Cryptography Shared.Quantum ComplexConjugate
open ZMod (stdAddChar)

variable {ι Ω : Type} {q : ℕ} [NeZero q]

/-- The vector `q ^ (-1/2) ∑ e(-st/q) u_s`. -/
def superpose (u : ZMod q → Ket ι) (t : ZMod q) : Ket ι := ∑ s, (stdAddChar (-(s * t)) * uniformKet _ s) • u s

/-- Averaging over the target removes the cross terms between different secrets. -/
theorem ex_braket_superpose [Fintype ι] (u v : ZMod q → Ket ι) :
    ((unif (ZMod q)).ex fun t => (braket (superpose u t) (superpose v t)).re) =
      (unif (ZMod q)).ex fun s => (braket (u s) (v s)).re := by
  have expand (t : ZMod q) : braket (superpose u t) (superpose v t) = ∑ s : ZMod q × ZMod q,
      conj (stdAddChar (-(s.1 * t))) * stdAddChar (-(s.2 * t)) * ((q : ℂ)⁻¹ * braket (u s.1) (v s.2)) := by
    rw [superpose, braket_sum_left, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ => (braket_sum_right ..).trans (Finset.sum_congr rfl fun s' _ => ?_)
    rw [braket_smul_left, braket_smul_right, ← conj_uniformKet_mul s s', Complex.star_def, map_mul]
    ring
  have total : ∑ t, braket (superpose u t) (superpose v t) = ∑ s, braket (u s) (v s) := by
    rw [Finset.sum_congr rfl fun t _ => expand t, Finset.sum_comm]
    simp only [← Finset.sum_mul, sum_conj_char_mul_char]
    simp [Fintype.sum_prod_type, NeZero.ne q]
  rw [ex_unif, ex_unif, ← Complex.re_sum, ← Complex.re_sum, total]

/-- In the sum of the states `ψ_s` the phases cancel, except on the solutions. -/
theorem superpose_wave_eq_zero (P : Parameters) {a : P.Index → ZMod q} {t : ZMod q} {x : P.Index → Coeff P.k}
    (miss : combination x a ≠ t) : superpose (P.wave a) t x = 0 := by
  have cancel := (sum_conj_char_mul_char (combination x a) t).trans (ite_eq_right miss)
  refine Eq.trans ?_ (mul_eq_zero_of_left cancel (uniformKet _ t * ∏ i, (P.f (x i).val : ℂ)))
  rw [superpose, Finset.sum_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← AddChar.map_neg_eq_conj, neg_neg, mul_comm _ s, Pi.smul_apply, smul_eq_mul, Parameters.wave,
    show uniformKet _ s = uniformKet _ t from rfl]
  ring

/-- The vector `V`, written in the order in which the circuit produces it. -/
theorem superpose_erased (P : Parameters) (A : P.Key q → Law (ZMod q)) (a : P.Index → ZMod q) (t : ZMod q) :
    superpose (P.erased A a) t = P.transformAllᴴ *ᵥ fun b => ∑ s,
      (A fun i => (a i, b i)).mass s * (P.transformAll *ᵥ P.wave a s) b * (stdAddChar (-(s * t)) * uniformKet _ s) := by
  simp only [superpose, Parameters.erased, ← mulVec_smul, ← mulVec_sum]
  refine congrArg _ (funext fun b => ?_)
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun s _ => by rw [Pi.smul_apply, smul_eq_mul, mul_comm]

/-- Cauchy-Schwarz: if `Y` is supported on `E` and has mean squared length 1, then the weight of `V` on `E` is at least the
square of the mean of `⟨Y|V⟩`. -/
theorem sq_ex_braket_le [Fintype ι] (μ : Law Ω) {Y V : Ω → Ket ι} {E : Ω → ι → Prop} {η : ℝ}
    (support : ∀ ω x, ¬E ω x → Y ω x = 0) (unit : (μ.ex fun ω => normSq (Y ω)) = 1)
    (overlap : (μ.ex fun ω => (braket (Y ω) (V ω)).re) = η) : η ^ 2 ≤ μ.ex fun ω => outcomeProb (V ω) (E ω) := by
  classical
  have each (ω : Ω) : 2 * η * (braket (Y ω) (V ω)).re ≤ η ^ 2 * normSq (Y ω) + outcomeProb (V ω) (E ω) := by
    have inside : braket (Y ω) (proj (E ω) *ᵥ V ω) = braket (Y ω) (V ω) :=
      Finset.sum_congr rfl fun x _ => by by_cases h : E ω x <;> simp [proj_mulVec, h, support ω x]
    have square := normSq_nonneg ((η : ℂ) • Y ω - proj (E ω) *ᵥ V ω)
    rw [normSq_sub, normSq_smul, braket_smul_left, inside, ← outcomeProb_eq_normSq, Complex.star_def, Complex.conj_ofReal,
      Complex.re_ofReal_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs] at square
    linarith
  have mean := μ.ex_mono each
  rw [Law.ex_add, Law.ex_const_mul, Law.ex_const_mul, unit, overlap] at mean
  linarith

/-- **The circuit.** Prepare `∑ e(-st/q) |s⟩ ψ_s`, transform the second register, erase the label with `A`, transform back,
and measure. The part with clean ancillas is the vector `V`. -/
theorem regev_circuit : ∃ c : ℕ, ∀ (P : Parameters) (q : ℕ) [NeZero q] (A : P.Key q → Law (ZMod q)) (s : ℕ), q ≤ 2 ^ P.m →
    1 ≤ s → HasQuantumCirc A s → ∃ S : (P.Index → ZMod q) × ZMod q → Law (P.Index → Coeff P.k),
      HasQuantumCirc S (s * P.m ^ c) ∧ ∀ v x, ‖superpose (P.erased A v.1) v.2 x‖ ^ 2 ≤ (S v).mass x := by
  apply Exists.intro
  intro P q _ A s hq pos size
  -- The registers are `((a, t), s)` at first, and then `(((a, t), s), x)`.
  have first := IsProj.id (α := ((P.Index → ZMod q) × ZMod q) × ZMod q)
  have all := IsProj.id (α := (((P.Index → ZMod q) × ZMod q) × ZMod q) × (P.Index → Coeff P.k))
  have target := hasCirc_neg hq (hasCirc_mul hq (hasCirc_wiring first.snd) (hasCirc_wiring first.fst.snd))
  have term (i : P.Index) := hasCirc_mul hq (hasCirc_coeff hq (hasCirc_wiring ((IsProj.apply i).comp all.snd)))
    (hasCirc_wiring ((IsProj.apply i).comp all.fst.fst.fst))
  have frequency := hasCirc_mul hq (hasCirc_wiring all.fst.snd) (hasCirc_sum (T := Finset.univ) hq term)
  have transform := (Applies.of_isometry P.isIsometry_transform).onEach P.Index
  have labels := (prepares_uniform hq).mul ((hasAmplitude_stdAddChar hq).comp target)
  have waves := (Prepares.product P.isState_f P.Index).mul ((hasAmplitude_stdAddChar hq).comp frequency)
  have finder := size.comp enoughGates (hasCirc_wiring
    (f := fun (v : ((P.Index → ZMod q) × ZMod q) × (P.Index → ZMod P.p)) i => (v.1.1 i, v.2 i)) (by fun_prop))
  have final := (labels.erase (waves.mulVec transform) finder).mulVec transform.conjTranspose
  obtain ⟨S, gates, likely⟩ := final.measure
  refine ⟨S, gates.mono ?_, fun v x => by rw [superpose_erased]; exact likely v x⟩
  have := P.two_le_m
  have coefficients : 2 ^ len (Coeff P.k) ≤ 2 * (2 * P.k + 1) := by
    rw [Coeff.len_eq]
    exact (Nat.pow_clog_lt_mul one_lt_two (Nat.succ_pos _)).le
  have points : 2 ^ len (ZMod P.p) ≤ 2 * P.p := by rw [len_zmod]; exact (Nat.pow_clog_lt_mul one_lt_two (NeZero.pos _)).le
  polynomial [coefficients, points, len_zmod_le hq, len_zmod_le P.p_le_two_pow, Coeff.len_le P.k, P.k_le, P.w_le, P.p_le]

/-- **Lemma 5.2.** A circuit that finds the secret with probability `η` gives a circuit, not much larger, that solves
`⟨x, a⟩ = t` with coefficients up to `k` with probability at least `η²`. -/
theorem short_solutions : ∃ c : ℕ, ∀ (P : Parameters) (q : Modulus P.m) (A : P.Key q → Law (ZMod q)) (s : ℕ), 1 ≤ s →
    HasQuantumCirc A s → ∃ S : (P.Index → ZMod q) × ZMod q → Law (P.Index → Coeff P.k),
      HasQuantumCirc S (s * P.m ^ c) ∧ P.recoveryRate A ^ 2 ≤ solutionRate S := by
  obtain ⟨c, circuit⟩ := regev_circuit
  refine ⟨c, fun P q A s pos size => (circuit P q A s q.lt.le pos size).imp fun S => And.imp_right fun likely => ?_⟩
  let problems := unif ((P.Index → ZMod q) × ZMod q)
  have unit : (problems.ex fun v => normSq (superpose (P.wave v.1) v.2)) = 1 := by
    simp only [problems, ex_unif_pair, normSq_eq_re, ex_braket_superpose, (P.isState_wave _ _).braket_self, Complex.one_re,
      Law.ex_const]
  have overlap : (problems.ex fun v => (braket (superpose (P.wave v.1) v.2) (superpose (P.erased A v.1) v.2)).re) =
      P.recoveryRate A := by
    simp only [problems, ex_unif_pair, ex_braket_superpose, P.ex_braket_erased]
  refine (sq_ex_braket_le problems (E := fun v x => combination x v.1 = v.2) (fun _ _ => superpose_wave_eq_zero P) unit
    overlap).trans (problems.ex_mono fun v => ?_)
  rw [outcomeProb_eq, ← Finset.sum_filter, Law.pr_eq_sum]
  exact Finset.sum_le_sum fun x _ => likely v x

end NumberPartitioning
