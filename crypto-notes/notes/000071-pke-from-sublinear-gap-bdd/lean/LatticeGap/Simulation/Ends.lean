import LatticeGap.Simulation.Distributions
import LatticeGap.Gaussian.Floor
import LatticeGap.Scheme.Basic
import Shared.Probability.Coupling
/-!
# The two ends of the blurring, and small changes of the noise

A key that has not been blurred is a real key, and one that has been blurred often enough is uniform (Lemma 11.2). The
paper stops after `O(log n)` halvings. We can afford `2n + 1` of them, and then each entry of the noise is uniform by
itself.
-/
noncomputable section
namespace LatticeGap
open Complexity Finset Matrix MeasureTheory Real

variable {n q : ℕ} [NeZero q] {ν : ℝ}

theorem blurredKey_zero : blurredKey n q 0 1 = (unif (Mat n q)).bind fun A => (alice A).map fun key => (A, key.1) := by
  have val (i : ZMod (2 ^ 0)) : i.val = 0 := Nat.lt_one_iff.1 i.val_lt
  simp only [blurredKey, blurredNoise, val, Nat.cast_zero, mul_zero, zero_div, sqrt_one, mul_one, Law.bind_const]
  rfl

/-- Of `M` equally spaced points on a circle of length `q`, each unit interval has at least `⌊M / q⌋`. -/
private theorem div_le_card_floor_eq (M : ℕ) [NeZero M] (z : ℝ) (r : ZMod q) :
    M / q ≤ #{i : ZMod M | ((⌊q * i.val / M + z⌋ : ℤ) : ZMod q) = r} := by
  have hq : (0 : ℝ) < q := mod_cast NeZero.pos q
  have hM : (0 : ℝ) < M := mod_cast NeZero.pos M
  obtain ⟨first, lower, upper⟩ : ∃ i : ℤ, (r.val - z) * M ≤ i * q ∧ (i - 1) * q < (r.val - z) * M :=
    ⟨⌈(r.val - z) * M / q⌉, (div_le_iff₀ hq).1 (Int.le_ceil _),
      (lt_div_iff₀ hq).1 (sub_lt_iff_lt_add.2 (Int.ceil_lt_add_one _))⟩
  refine (card_range _).ge.trans (card_le_card_of_injOn (fun j : ℕ => ((first + j : ℤ) : ZMod M)) (fun j hj => ?_) ?_)
  · have room : ((j : ℝ) + 1) * q ≤ M := mod_cast (Nat.le_div_iff_mul_le (NeZero.pos q)).1 (mem_range.1 hj)
    have floor : ⌊q * (first + j : ℝ) / M + z⌋ = r.val := by
      rw [Int.floor_eq_iff, ← sub_le_iff_le_add, ← lt_sub_iff_add_lt, le_div_iff₀ hM, div_lt_iff₀ hM, Int.cast_natCast]
      constructor <;> linarith [mul_nonneg hq.le j.cast_nonneg]
    obtain ⟨turns, val⟩ : ∃ t : ℤ, (((first + j : ℤ) : ZMod M).val : ℤ) = first + j + M * t :=
      ⟨-((first + j) / M), by rw [ZMod.val_intCast, Int.emod_def]; ring⟩
    have val : (((first + j : ℤ) : ZMod M).val : ℝ) = first + j + M * turns := by
      rw [← Int.cast_natCast, val]
      simp
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rw [val, show q * (first + j + M * turns : ℝ) / M + z = q * (first + j : ℝ) / M + z + (q * turns : ℤ) by
      push_cast; field_simp; ring, Int.floor_add_intCast, floor]
    simp
  · intro i hi j hj h
    have small {j : ℕ} (hj : j ∈ range (M / q)) : j % M = j :=
      Nat.mod_eq_of_lt ((mem_range.1 hj).trans_le (Nat.div_le_self _ _))
    rw [← small hi, ← small hj, ← ZMod.val_natCast, ← ZMod.val_natCast]
    exact congrArg _ (by simpa using h)

theorem close_blurredNoise_unif (n h : ℕ) : Close (q / 2 ^ h) (blurredNoise n q h 1) (unif (ZMod q)) := by
  have hq : (0 : ℝ) < q := mod_cast NeZero.pos q
  refine (close_of_mass_ratio (ε := q / 2 ^ h) (bad := fun _ => False) (by positivity) fun r _ _ => ?_).mono (by simp)
  let hit (i : ZMod (2 ^ h)) (z : ℝ) : ℝ :=
    if ((⌊q * i.val / 2 ^ h + width n q / √(2 * π) * z⌋ : ℤ) : ZMod q) = r then 1 else 0
  have measurable : Measurable fun x : ℤ => if (x : ZMod q) = r then (1 : ℝ) else 0 := fun _ _ => trivial
  have integrable (i) : Integrable (hit i) stdNormal :=
    .of_bounded (C := 1) (measurable.comp (by fun_prop)) fun z => by simp only [hit]; split_ifs <;> simp
  have mass : (blurredNoise n q h 1).mass r = (∫ z, ∑ i, hit i z ∂stdNormal) / 2 ^ h := by
    rw [integral_finsetSum _ fun i _ => integrable i, Law.mass, Law.pr_eq, blurredNoise, Law.ex_bind, ex_unif]
    simp only [sqrt_one, mul_one, ex_floorGaussian _ (width_nonneg n q), ZMod.card, Nat.cast_pow, Nat.cast_ofNat, hit]
  have count (z : ℝ) : 2 ^ h / q - 1 ≤ ∑ i, hit i z := by
    have floor : (2 ^ h / q - 1 : ℝ) ≤ (2 ^ h / q : ℕ) := by
      rw [sub_le_iff_le_add, div_le_iff₀' hq]
      exact_mod_cast (Nat.lt_mul_div_succ _ (NeZero.pos q)).le
    rw [sum_boole]
    exact floor.trans (Nat.cast_le.2 (by simpa using div_le_card_floor_eq (2 ^ h) (width n q / √(2 * π) * z) r))
  have := integral_mono (integrable_const _) (integrable_finsetSum univ fun i _ => integrable i) count
  rw [mass, mass_unif, ZMod.card, le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) this
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  field_simp

/-- **Lemma 11.2.** After many halvings the key is uniform. -/
theorem close_blurredKey_unif (n h : ℕ) :
    Close (side n * (q / 2 ^ h)) (blurredKey n q h 1) ((unif (Mat n q)).prod (unif (Vec n q))) := by
  refine Close.bind _ fun A => ?_
  have close := ((close_blurredNoise_unif (q := q) n h).iid (Fin (side n))).bind_left fun e =>
    ((blurredNoise n q h 1).iid (Fin (side n))).map fun s => (A, e + A *ᵥ s)
  have pad : ((unif (Vec n q)).bind fun e => ((blurredNoise n q h 1).iid (Fin (side n))).map fun s => (A, e + A *ᵥ s)) =
      (unif (Vec n q)).map fun b => (A, b) := Law.ext' fun φ => by
    simp only [Law.ex_bind, Law.ex_map]
    rw [Law.ex_comm]
    exact (Law.ex_congr _ fun s => ex_unif_equiv (Equiv.addRight (A *ᵥ s)) fun b => φ (A, b)).trans (Law.ex_const _ _)
  rwa [← unif_fun, pad, Fintype.card_fin] at close

/-! ## The variance of the noise need not be exactly right -/

theorem close_blurredKey (hν : 1 ≤ ν) (h : ℕ) :
    Close ((2 * side n + 1) * (ν - 1)) (blurredKey n q h ν) (blurredKey n q h 1) := by
  have close : Close _ ((blurredNoise n q h ν).iid (Fin (side n))) ((blurredNoise n q h 1).iid (Fin (side n))) :=
    Close.iid (ε := ν - 1) (.bind _ fun i => by simpa using close_floorGaussian_mul_sqrt _ (width_nonneg n q) hν) _
  refine Close.bind _ fun A => (close.bind_bind fun e => close.map _).mono ?_
  rw [Fintype.card_fin]
  linarith

theorem close_underUniformKey (hν : 1 ≤ ν) (μ : F2) :
    Close ((2 * side n + 1) * (ν - 1)) (underUniformKey n q μ ν) (underUniformKey n q μ 1) := by
  have close := (close_floorGaussian_mul_sqrt (N := q) 0 (width_nonneg n q) hν).iid (Fin (side n))
  have nonneg : 0 ≤ 256 * (width n q / √q) := by have := width_nonneg n q; positivity
  simp only [underUniformKey, sqrt_one, mul_one]
  refine Close.bind _ fun A => Close.bind _ fun b => (close.bind_bind fun f => close.bind_bind fun r =>
    (close_floorGaussian_mul_sqrt _ nonneg hν).map _).mono ?_
  rw [Fintype.card_fin]
  linarith

end LatticeGap
