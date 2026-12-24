import Vrf.Math.Numeric.Reads
import Common.Tools.GaussMass
/-! # Tables of Gaussian tails -/
noncomputable section
namespace Vrf.Numeric
open Real Finset

/-- The two-sided tail of the discrete Gaussian of variance parameter `ν`. -/
theorem gauss_tail {ν : ℝ} (hν : 0 < ν) (i : ℕ) : ((Common.gauss √ν).toOuterMeasure {y | ((i + 1 : ℕ) : ℤ) ≤ |y|}).toReal =
    2 * tail (1 / (2 * ν)) (1 + i) / (1 + 2 * tail (1 / (2 * ν)) 1) := by
  have hc : 0 < 1 / (2 * ν) := by positivity
  have all : HasSum (fun y : ℤ => exp (-(1 / (2 * ν) * (y : ℝ) ^ 2))) (1 + 2 * tail (1 / (2 * ν)) 1) := by
    have := hasSum_int hc 0
    rw [tail_succ hc (-0)] at this
    simpa [two_mul, add_assoc] using this
  have side (f : ℕ → ℤ) (hf : ∀ n, |f n| = n + 1) : HasSum (fun n => Set.indicator {y : ℤ | ((i + 1 : ℕ) : ℤ) ≤ |y|}
      (fun y : ℤ => exp (-(1 / (2 * ν) * (y : ℝ) ^ 2))) (f n)) (tail (1 / (2 * ν)) (1 + i)) := by
    refine (hasSum_nat_add_iff' i).1 ?_
    rw [sum_eq_zero fun n hn => Set.indicator_of_notMem (by have := mem_range.1 hn; simp [hf]; omega) _, sub_zero]
    refine (congrArg (HasSum · _) (funext fun n => ?_)).mpr (summable_tail hc (1 + i)).hasSum
    rw [Set.indicator_of_mem (by simp [hf]), ← sq_abs, ← Int.cast_abs, hf]; push_cast; ring_nf
  have part := (side (fun n => n + 1) fun n => abs_of_nonneg (by omega)).of_add_one_of_neg_add_one
    (side (fun n => -(n + 1)) fun n => by rw [abs_neg]; exact abs_of_nonneg (by omega))
  rw [Set.indicator_of_notMem (by simp), add_zero, ← two_mul] at part
  have t0 := tail_nonneg (1 / (2 * ν)) 1
  have w (y : ℤ) : ENNReal.ofReal (exp (-((y : ℝ) - 0) ^ 2 / (2 * √ν ^ 2))) = .ofReal (exp (-(1 / (2 * ν) * (y : ℝ) ^ 2))) := by
    rw [sq_sqrt hν.le]; ring_nf
  have tot : ∑' y : ℤ, ENNReal.ofReal (exp (-(1 / (2 * ν) * (y : ℝ) ^ 2))) = .ofReal (1 + 2 * tail (1 / (2 * ν)) 1) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => (exp_pos _).le) all.summable, all.tsum_eq]
  have g (y : ℤ) : Common.gauss √ν 0 y = .ofReal (exp (-(1 / (2 * ν) * (y : ℝ) ^ 2))) * (ENNReal.ofReal (1 + 2 * tail (1 / (2 * ν)) 1))⁻¹ := by
    simp only [Common.gauss, w]
    rw [dif_pos ⟨by rw [tot]; exact (ENNReal.ofReal_pos.2 (by positivity)).ne', by rw [tot]; exact ENNReal.ofReal_ne_top⟩,
      PMF.normalize_apply, tot]
  have e (y : ℤ) : Set.indicator {y : ℤ | ((i + 1 : ℕ) : ℤ) ≤ |y|} (Common.gauss √ν 0) y = .ofReal (Set.indicator
      {y : ℤ | ((i + 1 : ℕ) : ℤ) ≤ |y|} (fun y : ℤ => exp (-(1 / (2 * ν) * (y : ℝ) ^ 2))) y) * (ENNReal.ofReal (1 + 2 * tail (1 / (2 * ν)) 1))⁻¹ := by
    by_cases h : y ∈ {y : ℤ | ((i + 1 : ℕ) : ℤ) ≤ |y|}
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, g]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, ENNReal.ofReal_zero, zero_mul]
  rw [PMF.toOuterMeasure_apply, tsum_congr e, ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg
    (fun _ => Set.indicator_nonneg (fun _ _ => (exp_pos _).le) _) part.summable, part.tsum_eq, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (mul_nonneg two_pos.le (tail_nonneg _ _)), ENNReal.toReal_ofReal (by positivity)]; rfl

/-- The entries of the list are the floors of `k` times the tails, which fall by a term at each step, and later floors are zero. -/
def floors (p : ℕ) (k q : I) (l : List ℕ) : I → I → I → Bool := l.rec (fun _ _ t => ltZ (I.mul p k t).hi (.ofNat (unit p)))
  fun a _ ih g r t => I.use (I.mul p k t) fun lo hi => cond (leZ (lift (.ofNat a) p) lo && ltZ hi (lift (.ofNat a.succ) p))
    (I.now (t.sub g) fun t => I.now (I.mul p g r) fun g => I.now (I.mul p r q) fun r => ih g r t) false
/-- The check that the list holds `⌊m Pr[|y| ≥ i]⌋` for `i = 1, 2, …`, where `y` has mass in proportion to `exp (-a y²/d)`. -/
def tails (p m a d : ℕ) (l : List ℕ) : Bool := I.now (I.frac p (.ofNat a) d) fun c => I.now (I.int p 1) fun u =>
  Nat.ble 1 d && Option.rec false (fun t => I.now t fun t => I.now (u.add (t.add t)) fun s => ltZ 0 c.lo && ltZ 0 s.lo &&
    I.start p c u fun g r q => I.now (I.div p (I.int p (.ofNat (2 * m))) s) fun k => floors p k q l g r t) (I.tail p c u (Ex.terms p c u))

theorem of_floors {p : ℕ} {k q : I} {c κ : ℝ} (hc : 0 < c) (h0 : 0 ≤ κ) (hk : k.Mem p κ) (hq : q.Mem p (exp (-(2 * c)))) :
    ∀ (l : List ℕ) {g r t : I} {u : ℝ}, g.Mem p (exp (-(c * u ^ 2))) → r.Mem p (exp (-(c * (2 * u + 1)))) → t.Mem p (tail c u) →
      floors p k q l g r t = true → ∀ i : ℕ, ⌊κ * tail c (u + i)⌋₊ = l.getD i 0
  | [], g, r, t, u, _, _, ht, h, i => by
    have := (hk.mul ht).lt (I.mem_int p 1) (by simpa [floors, I.int] using h)
    have a := tail_anti hc u (Nat.zero_le i)
    simp only [Nat.cast_zero, add_zero, Int.cast_one] at a this
    exact Nat.floor_eq_zero.2 ((mul_le_mul_of_nonneg_left a h0).trans_lt this)
  | a :: l, g, r, t, u, hg, hr, ht, h, i => by
    have h : ((a : ℤ) * 3 ^ p ≤ (I.mul p k t).lo ∧ (I.mul p k t).hi < (a + 1) * 3 ^ p) ∧
        floors p k q l (I.mul p g r) (I.mul p r q) (t.sub g) = true := by simpa [floors] using h
    cases i with
    | zero =>
      have x := (I.mem_int p a).le (hk.mul ht) (by simpa [I.int] using h.1.1)
      have y := (hk.mul ht).lt (I.mem_int p (a + 1)) (by simpa [I.int] using h.1.2)
      simpa using natFloor_of ⟨by simpa using x, by simpa using y⟩
    | succ i =>
      have := of_floors hc h0 hk hq l (hg.nextTerm hr) (hr.nextRatio hq) (by simpa [tail_succ hc u] using ht.sub hg) h.2 i
      rwa [Nat.cast_succ, add_comm (i : ℝ), ← add_assoc]
theorem of_tails {p m a d : ℕ} {l : List ℕ} (h : tails p m a d l = true) {ν : ℝ} (hν : 1 / (2 * ν) = a / d) (i : ℕ) :
    ⌊m * ((Common.gauss √ν).toOuterMeasure {y | ((i + 1 : ℕ) : ℤ) ≤ |y|}).toReal⌋₊ = l.getD i 0 := by
  simp only [tails, I.now_eq, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨hd, h⟩ := h
  have c : (I.frac p (.ofNat a) d).Mem p (a / d) := by simpa using I.mem_frac p a hd
  have u : (I.int p 1).Mem p 1 := by simpa using I.mem_int p 1
  cases e : I.tail p (I.frac p (.ofNat a) d) (I.int p 1) (Ex.terms p (I.frac p (.ofNat a) d) (I.int p 1)) with
  | none => rw [e] at h; cases h
  | some t =>
    simp only [e, Bool.and_eq_true, ltZ_eq, decide_eq_true_eq] at h
    have ht := I.mem_tail c u e
    have c0 := c.pos h.1.1
    have s := u.add (ht.add ht)
    obtain ⟨g, r, q, e', hg, hr, hq⟩ := I.start_spec c u fun g r q => floors p (I.div p (I.int p (.ofNat (2 * m))) ((I.int p 1).add (t.add t))) q l g r t
    have := of_floors c0 (div_nonneg (by simp) (s.pos h.1.2).le) ((I.mem_int p (.ofNat (2 * m))).div s h.1.2) hq l hg hr ht (e'.symm.trans h.2) i
    rw [gauss_tail (by have := hν ▸ c0; simpa using this), hν, ← this]
    congr 1; simp; ring
end Vrf.Numeric
