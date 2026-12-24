import AlekhnovichSize.Keys.EverySparse.Hitting

/-!
# One row matters little (Lemma B.2, Steps 2 and 3)

A test on matrices is invariant under row operations and ignores a random set of columns. Fix its first `j` rows and average over
the last ones. What is left is a function of one row, and we show that its variance is small.

The paper's two steps are one here. Before averaging, a Fourier coefficient at `ζ` vanishes unless `ζ` is orthogonal to all
the other rows and misses the deleted columns. A heavy `ζ` seldom misses those columns, and a light `ζ` is seldom orthogonal to
those rows.
-/

noncomputable section
namespace AlekhnovichSize.EverySparse
open Complexity Cryptography Cube Finset Matrix
open Function (update)

variable {m N r : ℕ} {ρ : ℝ}

/-! ## Two facts of Fourier analysis -/

theorem orthogonal_of_period {f : Str N → ℝ} {a ζ : Str N} (present : coeffAt f ζ ≠ 0) (period : ∀ x, f (x + a) = f x) :
    ζ ⬝ᵥ a = 0 := by
  by_contra h
  have := coeffAt_comp_add f a ζ
  simp [period, F2.eq_one_of_ne_zero h] at this
  exact present (by linarith)

/-- A mean of bounded functions has a small variance if each nonzero frequency is present in few of them. -/
theorem variance_ex_le {Ω : Type} (μ : Law Ω) {F : Ω → Str N → ℝ} (bounded : ∀ ω x, F ω x ^ 2 ≤ 1) (nonneg : 0 ≤ ρ)
    (rare : ∀ ζ ≠ 0, (μ.pr fun ω => coeffAt (F ω) ζ ≠ 0) ≤ ρ) : (unif _).variance (fun x => μ.ex (F · x)) ≤ ρ := by
  have cauchy (ζ) (h : ζ ≠ 0) : coeffAt (fun x => μ.ex (F · x)) ζ ^ 2 ≤ ρ * μ.ex fun ω => coeffAt (F ω) ζ ^ 2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (rare ζ h) (Law.ex_nonneg _ _ fun _ => sq_nonneg _))
    have := μ.ex_mul_sq_le (fun ω => if coeffAt (F ω) ζ ≠ 0 then 1 else 0) fun ω => coeffAt (F ω) ζ
    rw [coeffAt_ex, Law.pr_eq]
    convert! this using 3 <;> ext ω <;> split_ifs <;> simp_all
  calc _ = ∑ ζ ∈ univ.erase 0, coeffAt (fun x => μ.ex (F · x)) ζ ^ 2 := by
        rw [Law.variance_eq, sum_erase_eq_sub (mem_univ _), parseval_coeffAt, coeffAt_zero]
    _ ≤ ∑ ζ, ρ * μ.ex fun ω => coeffAt (F ω) ζ ^ 2 := (sum_le_sum fun ζ h => cauchy ζ (ne_of_mem_erase h)).trans
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => mul_nonneg nonneg (Law.ex_nonneg _ _ fun _ => sq_nonneg _))
    _ ≤ ρ := by
        rw [← mul_sum, ← Law.ex_sum]
        exact mul_le_of_le_one_right nonneg
          (Law.ex_le_const _ fun ω => (parseval_coeffAt _).trans_le (Law.ex_le_const _ (bounded ω)))

/-! ## Tests on matrices -/

/-- A test on `r × N` matrices that ignores a random set of columns. It will be the chance that the decoder finds a given error. -/
structure RowTest (r N : ℕ) where
  deleted : Law (Finset (Fin N))
  value : Finset (Fin N) → (Fin r → Str N) → ℝ
  nonneg : ∀ D P, 0 ≤ value D P
  le_one : ∀ D P, value D P ≤ 1
  ignores : ∀ D ∈ deleted.support, ∀ P P', (∀ i, ∀ c ∉ D, P i c = P' i c) → value D P = value D P'

/-- The first `j` rows of `P`, followed by the remaining rows of `Q`. -/
def splice (j : ℕ) (P Q : Fin r → Str N) : Fin r → Str N := fun i => if i.val < j then P i else Q i

/-- The kernel of `H` has minimum distance above `N / 10`. -/
def HasDistance (H : Matrix (Fin m) (Fin N) F2) : Prop := ∀ ζ, ζ ≠ 0 → 10 * hammingNorm ζ ≤ N → H *ᵥ ζ ≠ 0

/-- A vector outside the kernel of `H` is orthogonal to each row with probability `1/2`, whether the row is uniform or a uniform sum
of rows of `H`. -/
theorem pr_orthogonal_splice {H : Matrix (Fin m) (Fin N) F2} {ζ : Str N} (outside : H *ᵥ ζ ≠ 0) (j : Fin r) :
    ((unif _).ex fun U => (unif _).pr fun Q => ∀ l ∈ univ.erase j, ζ ⬝ᵥ splice j (rowSums U H) Q l = 0) = 2 / 2 ^ r := by
  have half (l : Fin r) :
      (((unif (Str m)).prod (unif (Str N))).pr fun w => ζ ⬝ᵥ (if l.val < j then w.1 ᵥ* H else w.2) = 0) = 1 / 2 := by
    split_ifs
    · simp [Law.pr_prod', dotProduct_comm ζ, ← dotProduct_mulVec, pr_eq_of_unif (Noise.law_dotProduct outside)]
    · simp [Law.pr_prod, dotProduct_comm ζ, pr_eq_of_unif (Noise.law_dotProduct (s := ζ) fun h => outside (by simp [h]))]
  have := Law.pr_pi_forall_mem (fun _ : Fin r => (unif (Str m)).prod (unif (Str N))) (univ.erase j)
    fun l w => ζ ⬝ᵥ (if l.val < j then w.1 ᵥ* H else w.2) = 0
  rw [Law.pi_prod, ← unif_pi, ← unif_pi, prod_congr rfl fun l _ => half l] at this
  refine this.trans ?_
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero j.pos.ne'
  simp [pow_succ]
  field_simp

namespace RowTest
variable (g : RowTest r N)

/-- The mean over the deleted columns. -/
def mean (P : Fin r → Str N) : ℝ := g.deleted.ex (g.value · P)

/-- The test does not change when one row is added to another. -/
def Invariant : Prop := ∀ D P j l, l ≠ j → g.value D (update P j (P j + P l)) = g.value D P

/-- The deleted columns miss a vector of weight above `N / 10` with probability at most `ρ`. -/
def Hits (ρ : ℝ) : Prop := ∀ ζ : Str N, N < 10 * hammingNorm ζ → g.deleted.pr (Disjoint · (ones ζ)) ≤ ρ

/-- The mean of the test when the rows before `j` are those of `P`, row `j` is `x`, and the later rows are uniform. -/
def probe (j : Fin r) (P : Fin r → Str N) (x : Str N) : ℝ := (unif _).ex fun Q => g.mean (update (splice j P Q) j x)

variable {g}

/-- The frequencies on which the test depends through one row. -/
theorem frequency (invariant : g.Invariant) {D} (hD : D ∈ g.deleted.support) {P : Fin r → Str N} {j : Fin r} {ζ : Str N}
    (present : coeffAt (fun x => g.value D (update P j x)) ζ ≠ 0) :
    Disjoint D (ones ζ) ∧ ∀ l ∈ univ.erase j, ζ ⬝ᵥ P l = 0 := by
  refine ⟨disjoint_left.2 fun c hc one => ?_, fun l hl => orthogonal_of_period present fun x => ?_⟩
  · have : ζ ⬝ᵥ Pi.single c 1 = 0 := orthogonal_of_period present fun x => g.ignores D hD _ _ fun i c' hc' => by
      by_cases h : i = j <;> simp [h, (ne_of_mem_of_not_mem hc hc').symm]
    simp [mem_ones.1 one] at this
  · simpa [ne_of_mem_erase hl] using invariant D (update P j x) j l (ne_of_mem_erase hl)

theorem variance_probe_le (invariant : g.Invariant) (hits : g.Hits ρ) (nonneg : 0 ≤ ρ) (j : Fin r) (P : Fin r → Str N) :
    (unif _).variance (g.probe j P) ≤ ρ + ∑ ζ : Str N with ζ ≠ 0 ∧ 10 * hammingNorm ζ ≤ N,
      (unif _).pr fun Q => ∀ l ∈ univ.erase j, ζ ⬝ᵥ splice j P Q l = 0 := by
  have sum0 (s : Finset (Str N)) := sum_nonneg (s := s) fun ζ _ =>
    (unif _).pr_nonneg fun Q => ∀ l ∈ univ.erase j, ζ ⬝ᵥ splice j P Q l = 0
  refine variance_ex_le ((unif _).prod g.deleted) (F := fun ω x => g.value ω.2 (update (splice j P ω.1) j x))
    (fun _ _ => pow_le_one₀ (g.nonneg ..) (g.le_one ..)) (add_nonneg nonneg (sum0 _)) fun ζ ne => ?_
  refine (Law.pr_mono_support _ fun ω hω => frequency invariant (Law.mem_support_prod.1 hω).2).trans ?_
  rcases le_or_gt (10 * hammingNorm ζ) N with light | heavy
  · refine (Law.pr_mono _ fun _ => And.right).trans (le_add_of_nonneg_of_le nonneg ?_)
    simp only [Law.pr_prod', Law.ex_const]
    exact single_le_sum (f := fun ζ => (unif _).pr fun Q => ∀ l ∈ univ.erase j, ζ ⬝ᵥ splice j P Q l = 0)
      (fun _ _ => Law.pr_nonneg ..) (mem_filter.2 ⟨mem_univ ζ, ne, light⟩)
  · refine (Law.pr_mono _ fun _ => And.left).trans (le_add_of_le_of_nonneg ?_ (sum0 _))
    exact Law.ex_le_const (unif (Fin r → Str N)) fun _ => hits ζ heavy

/-- **Steps 2 and 3.** If the earlier rows are random sums of rows of `H`, then on average the variance is small. -/
theorem ex_variance_probe_le (invariant : g.Invariant) (hits : g.Hits ρ) (long : 2 ^ (0.469 * N : ℝ) * (2 / 2 ^ r) ≤ ρ)
    {H : Matrix (Fin m) (Fin N) F2} (distance : HasDistance H) (j : Fin r) :
    ((unif _).ex fun U => (unif _).variance (g.probe j (rowSums U H))) ≤ 2 * ρ := by
  refine (Law.ex_mono _ fun U => variance_probe_le invariant hits (le_trans (by positivity) long) j _).trans ?_
  rw [Law.ex_add, Law.ex_const, Law.ex_sum, two_mul, add_le_add_iff_left,
    sum_congr rfl fun ζ h => pr_orthogonal_splice (distance ζ (mem_filter.1 h).2.1 (mem_filter.1 h).2.2) j,
    sum_const, nsmul_eq_mul]
  refine le_trans (mul_le_mul_of_nonneg_right (le_trans ?_ (card_light_le N)) (by positivity)) long
  exact Nat.cast_le.2 (card_le_card fun ζ h => mem_filter.2 ⟨mem_univ ζ, (mem_filter.1 h).2.2⟩)

end RowTest
end AlekhnovichSize.EverySparse
