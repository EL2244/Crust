import PolynomialFactoring.Statements
import PolynomialFactoring.Berlekamp.Reduction
import PolynomialFactoring.Berlekamp.Input
import PolynomialFactoring.Algorithm.Split
import PolynomialFactoring.Nonresidues.Table
import Shared.Complexity.Machines.Time
import Shared.LinearAlgebra.Logb

/-!
# From a sufficient width to the running time

At a width `w` that suffices, the three rules split a set of `n` roots in time polynomial in `nʷ` and `log p`. Splitting
finds roots, and by Berlekamp's reduction finding roots factors.
-/

noncomputable section

namespace PolynomialFactoring

open Complexity Polynomial BinaryResidues

/-- The whole algorithm, in time polynomial in `nʷ` and the length of the input. -/
theorem exists_factorization (free : ZeroFreeHalfPlane) {η : ℝ} (hη : 0 < η) {w : ℕ → ℕ} (hw : PolyTime w)
    (enough : ∀ n, 3 ≤ n → ∀ m ≤ n, WidthSuffices η (w n) m) :
    ∃ factors : ∀ a : Input, List (AdjoinRoot a.h)[X], PolyTimeIn (fun a => a.f.natDegree ^ w a.f.natDegree) factors ∧
      ∀ a, (∀ g ∈ factors a, Irreducible g) ∧ (factors a).prod = a.f := by
  -- It comes to the same to ask for polynomial time when the input is padded to length `nʷ`.
  have degree := PTime.natDegree (Input.ptime_f .self)
  simp only [polyTimeIn_pow_iff degree (hw.call degree)]
  let e := paddedBy fun a : Input => a.f.natDegree ^ w a.f.natDegree
  have given : PTime e fun a => a := PTree.self.fst
  have budget : PTime e fun a => a.f.natDegree ^ w a.f.natDegree := PTree.self.snd
  have hK := Effective.zmod (Input.btime_p given)
  have prime (a : Input) : (Nat.card (ZMod a.p)).Prime := (Nat.card_zmod a.p).symm ▸ a.prime
  have hh := Input.modulus given
  have hn := (PTime.natDegree (Input.ptime_f given)).weaken (ι := fun a => (ZMod a.p)[X])
  -- The three rules split the roots of any polynomial modulo `p` that has between `2` and `n` of them.
  obtain ⟨split, time, splits⟩ := exists_split hη (hK.pull Sigma.fst ptree_ext)
    ((free.hasNonresidues hK prime).pull Sigma.fst ptree_ext)
    (fun x => prime x.1) hn (hw.call hn) budget.weaken.pbound
    (fun x => enough _ x.1.degree) (PTime.vanishingZeros (hK.pull Sigma.fst ptree_ext) .var)
  -- So all those roots can be found, and Berlekamp's reduction does the rest.
  have roots := findsRoots_of_splits (n := fun a => a.f.natDegree) hK ⟨split, time, fun x h => splits x h.1 h.2⟩
  exact (roots.extension hK hh).exists_factorization (fun a => AdjoinRoot.powerBasis' a.monic) (hK.adjoinRoot hh)
    hK.card (PTime.adjoinRootRoot hK hh) (PTime.natDegree hh.ptime) (Input.ptime_f given)
    fun a => Nat.zero_lt_of_lt a.degree

/-- A polynomial in the length of the input and in `T` is at most a power of `T · n · log q`. -/
theorem Input.exists_le_pow (T : Input → ℕ) (pos : ∀ a, 0 < T a) (c : ℕ) :
    ∃ d : ℕ, ∀ a, (codeLength a + T a + 1) ^ c ≤ (T a * a.f.natDegree * (a.h.natDegree * Nat.log 2 a.p)) ^ d := by
  let size (a : Input) : ℕ := T a * a.f.natDegree * (a.h.natDegree * Nat.log 2 a.p)
  replace pos (a : Input) : 0 < size a := Nat.mul_pos (Nat.mul_pos (pos a) (Nat.zero_lt_of_lt a.degree))
    (Nat.mul_pos a.irreducible.natDegree_pos (Nat.log_pos Nat.one_lt_two a.prime.two_le))
  have factor {k : Input → ℕ} (dvd : ∀ a, k a ∣ size a) : PBound (fun a => enc (size a)) k :=
    (PTime.pbound (n := size) PTree.self).of_le fun a => Nat.le_of_dvd (pos a) (dvd a)
  have degree (a : Input) : a.f.natDegree ∣ size a := (dvd_mul_left ..).mul_right _
  have length := Input.pbound_codeLength (factor degree) (factor fun _ => (dvd_mul_right ..).mul_left _)
    (factor fun _ => (dvd_mul_left ..).mul_left _)
  have allowance := factor (k := T) fun _ => (dvd_mul_right ..).mul_right _
  exact (((length.add allowance).add (.const 1)).pow c).exists_le_pow
    fun a => (Nat.le_of_lt a.degree).trans (Nat.le_of_dvd (pos a) (degree a))

/-- If the width `w n` suffices for up to `n` points, then polynomials of degree `n` are factored in time
`(n ^ (w n + 1) · log q) ^ O(1)`. -/
theorem factorsInTime_of_width (free : ZeroFreeHalfPlane) {η : ℝ} (hη : 0 < η) (w : ℕ → ℕ) (hw : PolyTime w)
    (enough : ∀ n, 3 ≤ n → ∀ m ≤ n, WidthSuffices η (w n) m) : FactorsInTime fun n => (n : ℝ) ^ (w n + 1) := by
  obtain ⟨factors, ⟨M, c, runs⟩, correct⟩ := exists_factorization free hη hw enough
  obtain ⟨d, le⟩ := Input.exists_le_pow (fun a => a.f.natDegree ^ w a.f.natDegree)
    (fun a => Nat.pow_pos (Nat.zero_lt_of_lt a.degree)) c
  refine ⟨M, d, fun p h monic f prime irreducible degree => ?_⟩
  have := Fact.mk prime
  let a : Input := ⟨p, h, f, prime, monic, irreducible, degree⟩
  have same := congrArg Tree.word (enc_map_eq (enc_writePolynomial a.monic) (factors a))
  refine ⟨factors a, _, (congrArg (M.Outputs _ · _) same).mpr ((runs a).mono (le a)), (correct a).1, (correct a).2, ?_⟩
  have := Real.natLog_two_le_logb p
  simp only [a, Real.logb_pow, pow_succ]
  push_cast
  gcongr

/-- A bound on the time can be replaced by any root of it. -/
theorem FactorsInTime.of_le_pow {T T' : ℕ → ℝ} (h : FactorsInTime T) (k : ℕ)
    (le : ∀ n, 3 ≤ n → 0 ≤ T n ∧ T n ≤ T' n ^ (k + 1)) : FactorsInTime T' := by
  obtain ⟨M, c, runs⟩ := h
  refine ⟨M, (k + 1) * c, fun p h monic f prime irreducible degree => ?_⟩
  obtain ⟨factors, t, outputs, all, prod, time⟩ := runs p h monic f prime irreducible degree
  obtain ⟨nonneg, le⟩ := le _ degree
  have := Fact.mk prime
  have one : 1 ≤ Real.logb 2 ((p : ℝ) ^ h.natDegree) := by
    rw [← Nat.cast_pow]
    refine le_trans (Nat.one_le_cast.2 (Nat.log_pos Nat.one_lt_two ?_)) (Real.natLog_two_le_logb _)
    exact prime.two_le.trans (Nat.le_self_pow irreducible.natDegree_pos.ne' p)
  refine ⟨factors, t, outputs, all, prod, time.trans ?_⟩
  rw [pow_mul, mul_pow _ _ (k + 1)]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul le (le_self_pow₀ one k.succ_ne_zero) (by linarith) (nonneg.trans le)) c

/-- Theorem 1.1, in its stronger form, follows from the combinatorial theorem. -/
theorem factoring_of_neverStuck (neverStuck : NeverStuck) : FactoringFromHalfPlane := fun free => by
  obtain ⟨η, hη, C, enough⟩ := neverStuck.uniform
  obtain ⟨D, hD⟩ := exists_nat_ge C
  have pos := loglog_pos le_rfl
  obtain ⟨k, hk⟩ := exists_nat_ge ((D + 1) / loglog 3)
  rw [div_le_iff₀ pos] at hk
  refine (factorsInTime_of_width free hη (fun n => D * (Nat.log 2 (Nat.log 2 n) + 1)) (by polytime)
    fun n three => enough n _ three ?_).of_le_pow (D + k) fun n three => ⟨by positivity, ?_⟩
  · push_cast
    exact mul_le_mul hD (loglog_bounds (by omega)).2 (loglog_pos three).le D.cast_nonneg
  · have least := loglog_le_loglog (by omega) three
    have below := (loglog_bounds (n := n) (by omega)).1
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul n.cast_nonneg]
    refine Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 (by omega)) ?_
    push_cast
    linarith [mul_le_mul_of_nonneg_left below D.cast_nonneg, mul_le_mul_of_nonneg_left least k.cast_nonneg]

theorem polynomial_time_at_constant_width : PolynomialTimeAtConstantWidth := fun grh ⟨_, hη, w, enough⟩ =>
  (factorsInTime_of_width grh.zeroFreeHalfPlane hη (fun _ => w) (by polytime) fun _ _ m _ => enough m).of_le_pow w
    fun _ _ => ⟨by positivity, le_rfl⟩

end PolynomialFactoring
