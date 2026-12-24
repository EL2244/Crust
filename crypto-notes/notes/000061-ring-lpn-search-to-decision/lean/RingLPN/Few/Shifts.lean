import RingLPN.Detector.Symmetry

/-!
# Many samples from a few (Section 7)

There are `d + 1` groups of `ℓ` samples. To the first group we add cyclic shifts of the others, in all `n ^ d` ways. Each
sum is again a group of samples, with `d + 1` times as many errors. After their parities are randomized, the multipliers of
any two sums are independent and uniform. (Our `d` is one less than the paper's.)
-/

noncomputable section
namespace RingLPN.Few
open Complexity Finset

variable {n ℓ d : ℕ} [NeZero n] {μ : ℝ}

/-- The sum of the tuples `x t`, each rotated by `u t`. -/
def shiftedSum (u : Fin d → ZMod n) (x : Fin d → Fin ℓ → R n) : Fin ℓ → R n := fun i => ∑ t, mono (u t) * x t i

/-- The first tuple, plus rotations of the others. -/
def mix (u : Fin d → ZMod n) (x : Fin (d + 1) → Fin ℓ → R n) : Fin ℓ → R n :=
  fun i => x 0 i + shiftedSum u (fun t => x t.succ) i

/-- Mix the groups of samples, and add the error-free sample `(Φ, σ Φ)` where `z` says so. Here `σ` is a guess at `s(1)`. -/
def combine (σ : F2) (u : Fin d → ZMod n) (z : Fin ℓ → F2) (S : Fin (d + 1) → Samples n ℓ) : Samples n ℓ :=
  fun i => (mix u (fun t i => (S t i).1) i + z i • Φ, mix u (fun t i => (S t i).2) i + (z i * σ) • Φ)

/-- The multipliers of the combined samples. -/
def multipliers (u : Fin d → ZMod n) (z : Fin ℓ → F2) (a : Fin (d + 1) → Fin ℓ → R n) : Fin ℓ → R n :=
  fun i => mix u a i + z i • Φ

theorem combine_samplesOf (u : Fin d → ZMod n) (z : Fin ℓ → F2) (a e : Fin (d + 1) → Fin ℓ → R n) (s : R n) :
    combine s.parity u z (fun t => samplesOf (a t) s (e t)) = samplesOf (multipliers u z a) s (mix u e) := by
  refine funext fun i => Prod.ext rfl ?_
  have key : (z i * s.parity) • (Φ : R n) = z i • Φ * s := by rw [smul_mul_assoc, mul_comm Φ, R.mul_Φ, mul_smul]
  simp only [combine, samplesOf, multipliers, mix, shiftedSum, key, mul_add, add_mul, sum_add_distrib, sum_mul, mul_assoc]
  ring

/-! ## The errors -/

theorem errors_rotate (p : ZMod n) : ((errors n ℓ μ).map fun e i => mono p * e i) = errors n ℓ μ := by
  have one : ((poisson n μ).map fun x => mono p * x) = poisson n μ := Law.ext' fun g =>
    ((poisson n μ).ex_congr fun x => congrArg g (R.ext (R.coeff_mono_mul p x))).trans
      (ex_poisson_reindex (Equiv.subRight p).injective g)
  exact (Law.pi_map _ fun _ x => mono p * x).symm.trans (by simp only [one])

theorem ex_shiftedSum (h : 0 ≤ μ) (u : Fin d → ZMod n) (g : Errors n ℓ → ℝ) :
    (((errors n ℓ μ).iid (Fin d)).ex fun e => g (shiftedSum u e)) = (errors n ℓ (d * μ)).ex g := by
  induction d generalizing g with
  | zero =>
    have empty (e : Fin 0 → Errors n ℓ) : shiftedSum u e = fun _ => 0 := funext fun _ => by simp [shiftedSum]
    simp [empty, errors, Law.iid]
  | succ d ih =>
    rw [ex_errors_succ h, Law.iid, Law.pi_finCons]
    conv_rhs => rw [← errors_rotate (μ := μ) (u 0)]
    refine (errors n ℓ μ).ex_congr fun x => Eq.trans ?_ (ih (fun t => u t.succ) _)
    exact ((errors n ℓ μ).iid (Fin d)).ex_congr fun e => congrArg g (funext fun i => by simp [shiftedSum, Fin.sum_univ_succ])

/-- Whatever the shifts, the mixed errors are distributed as `d + 1` independent errors. -/
theorem ex_mix (h : 0 ≤ μ) (u : Fin d → ZMod n) (g : Errors n ℓ → ℝ) :
    (((errors n ℓ μ).iid (Fin (d + 1))).ex fun e => g (mix u e)) = (errors n ℓ ((d + 1 : ℕ) * μ)).ex g := by
  rw [← ex_shiftedSum h (Fin.cons 0 u)]
  exact Law.ex_congr _ fun e => congrArg g (funext fun i => by simp [mix, shiftedSum, Fin.sum_univ_succ])

/-- Equation (4.3), for an error in the first group. -/
theorem ex_mix_flip_le (h : 0 ≤ μ) (u : Fin d → ZMod n) {g : Errors n ℓ → ℝ} (hg : ∀ x, 0 ≤ g x) (i : Fin ℓ) (j : ZMod n) :
    (((errors n ℓ μ).iid (Fin (d + 1))).ex fun e => if (e 0 i).coeff j = 1 then g (mix u e + errorAt i j) else 0) ≤
      μ / n * (errors n ℓ ((d + 1 : ℕ) * μ)).ex g := by
  have split (x : Errors n ℓ) (e : Fin d → Errors n ℓ) : mix u (Fin.cons x e) = x + shiftedSum u e := rfl
  rw [← ex_mix h u, Law.iid, Law.pi_finCons]
  simp only [Law.ex_bind, Law.ex_map, split, Fin.cons_zero, Law.ex_comm (errors n ℓ μ), add_right_comm _ _ (errorAt i j)]
  rw [← Law.ex_const_mul]
  exact Law.ex_mono _ fun e => ex_errorAt_error_le i h (g := fun x => g (x + shiftedSum u e)) (fun _ => hg _) j

/-! ## The multipliers -/

variable [Fact n.Prime]

/-- For different shifts, the two tuples of multipliers are independent and uniform. -/
theorem law_multipliers (odd : Odd n) {u u' : Fin d → ZMod n} (ne : u ≠ u') :
    (law fun ω : (Fin (d + 1) → Fin ℓ → R n) × (Fin ℓ → F2) × (Fin ℓ → F2) =>
      (multipliers u ω.2.1 ω.1, multipliers u' ω.2.2 ω.1)) = unif _ := by
  have additive (u : Fin d → ZMod n) (z z' : Fin ℓ → F2) (a a' : Fin (d + 1) → Fin ℓ → R n) :
      multipliers u (z + z') (a + a') = multipliers u z a + multipliers u z' a' := funext fun i => by
    simp only [multipliers, mix, shiftedSum, Pi.add_apply, mul_add, sum_add_distrib, add_smul]
    ring
  refine law_of_surjective (AddMonoidHom.mk' _ fun _ _ => Prod.ext (additive ..) (additive ..)) ?_
  rintro ⟨x, x'⟩
  obtain ⟨t, ht⟩ := Function.ne_iff.1 ne
  obtain ⟨inverse, hinv⟩ := R.binomial_dvd odd ht
  let y (i : Fin ℓ) := inverse * (x i + x' i)
  let a : Fin (d + 1) → Fin ℓ → R n := Fin.cons (fun i => x i + mono (u t) * y i) fun t' i => if t' = t then y i else 0
  have mixed (v : Fin d → ZMod n) (i : Fin ℓ) : mix v a i = x i + (mono (u t) + mono (v t)) * y i := by
    simp [mix, shiftedSum, a, add_mul, add_assoc]
  refine ⟨(a, 0, fun i => (x i + x' i).parity), Prod.ext (funext fun i => ?_) (funext fun i => ?_)⟩
  · change mix u a i + (0 : F2) • Φ = x i
    simp [mixed]
  · change mix u' a i + (x i + x' i).parity • Φ = x' i
    rw [mixed, ← mul_assoc, ← hinv, ← R.mul_Φ]
    linear_combination (x i + (x i + x' i) * Φ) * CharTwo.two_eq_zero (R := R n)

/-- For one choice of shifts, the multipliers are uniform. -/
theorem ex_multipliers (u : Fin d → ZMod n) (g : (Fin ℓ → R n) → ℝ) :
    ((unif (Fin (d + 1) → Fin ℓ → R n)).ex fun a => (unif (Fin ℓ → F2)).ex fun z => g (multipliers u z a)) =
      (unif (Fin ℓ → R n)).ex g := by
  have uniform (z : Fin ℓ → F2) : law (multipliers u z) = unif (Fin ℓ → R n) := by
    rw [law_finCons]
    refine (Law.bind_comm _ (unif (Fin d → Fin ℓ → R n)) _).trans ((Law.bind_congr _ fun a => ?_).trans (Law.bind_const _ _))
    refine (law_congr fun x => funext fun i => ?_).trans (law_add_right fun i => shiftedSum u a i + z i • Φ)
    simp [multipliers, mix, add_assoc]
  rw [Law.ex_comm]
  simp only [ex_unif_comp (uniform _), Law.ex_const]

theorem ex_multipliers_mul (odd : Odd n) {u u' : Fin d → ZMod n} (ne : u ≠ u') (g g' : (Fin ℓ → R n) → ℝ) :
    ((unif (Fin (d + 1) → Fin ℓ → R n)).ex fun a =>
      ((unif (Fin ℓ → F2)).ex fun z => g (multipliers u z a)) * (unif (Fin ℓ → F2)).ex fun z => g' (multipliers u' z a)) =
        (unif (Fin ℓ → R n)).ex g * (unif (Fin ℓ → R n)).ex g' := by
  simpa only [ex_unif_pair, Law.ex_const_mul, Law.ex_mul_const] using
    ex_unif_comp (law_multipliers (ℓ := ℓ) odd ne) fun x => g x.1 * g' x.2

end RingLPN.Few
