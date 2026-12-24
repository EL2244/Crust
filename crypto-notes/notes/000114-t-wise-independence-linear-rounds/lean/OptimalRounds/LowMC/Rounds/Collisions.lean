import OptimalRounds.General.NormToPointwise

/-!
# From collisions to closeness

Add up `(Pr[E x = y] - p₀)²` over all tuples of distinct inputs and outputs. This is the paper's `Σ`. If it is tiny,
then every single probability is nearly right. And it counts collisions: it is the expected number of tuples on which
the cipher agrees under two independent keys, less one.
-/

noncomputable section
namespace OptimalRounds.LowMC
open Equiv Finset Function AESIndependence

variable {V K : Type} [Fintype V] [DecidableEq V] [Finite K] [Nonempty K] {e : K → Perm V} {n t : ℕ} {s : ℝ}

/-- `Pr[E x = y] - p₀`, for the cipher `e` with a uniform key. -/
def deviation (e : K → Perm V) (x y : Fin t ↪ V) : ℝ := (unif K).pr (e · • x = y) - p₀ V t

/-- The squared Frobenius distance of the transition matrix from the uniform one. -/
def squaredError (e : K → Perm V) (t : ℕ) : ℝ := ∑ x : Fin t ↪ V, ∑ y, deviation e x y ^ 2

/-- The number of tuples of `t` distinct points on which two permutations agree. -/
def agreements (t : ℕ) (π π' : Perm V) : ℝ := ∑ x : Fin t ↪ V, if π • x = π' • x then 1 else 0

theorem squaredError_nonneg : 0 ≤ squaredError e t := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem card_tuples_mul_p₀ (ht : t ≤ Fintype.card V) : Fintype.card (Fin t ↪ V) * p₀ V t = 1 := by
  rw [Fintype.card_embedding_eq, Fintype.card_fin, p₀, mul_one_div_cancel (descFactorial_pos ht).ne']

theorem card_tuples_le (card : Fintype.card V = 2 ^ n) : Fintype.card (Fin t ↪ V) ≤ (2 : ℝ) ^ (n * t : ℝ) := by
  rw [Fintype.card_embedding_eq, Fintype.card_fin, ← Nat.cast_mul, Real.rpow_natCast, pow_mul, card]
  exact_mod_cast Nat.descFactorial_le_pow _ _

theorem agreements_le (card : Fintype.card V = 2 ^ n) (π π' : Perm V) : agreements t π π' ≤ 2 ^ (n * t : ℝ) :=
  (sum_le_sum (g := fun _ => 1) fun _ _ => by split_ifs <;> norm_num).trans <| by
    rw [sum_const, nsmul_one]
    exact card_tuples_le card

theorem squaredError_eq (ht : t ≤ Fintype.card V) :
    squaredError e t = ((unif K).ex fun k => (unif K).ex fun k' => agreements t (e k') (e k)) - 1 := by
  have row (x : Fin t ↪ V) : ∑ y, deviation e x y ^ 2 = (law (e · • x)).collision - p₀ V t := by
    show ∑ y, ((law (e · • x)).mass y - p₀ V t) ^ 2 = _
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, Law.sum_mass, sum_const, card_univ,
      nsmul_eq_mul]
    simp only [Law.collision, Law.ex_eq_sum_mass (law _), sq, ← mul_assoc, card_tuples_mul_p₀ ht]
    ring
  simp only [squaredError, row, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, card_tuples_mul_p₀ ht, agreements,
    Law.ex_sum]
  simp only [Law.collision, ex_law, Law.mass_def, Law.pr_eq]

/-! ## One entry, and one row -/

theorem sends_embedding (x y : Fin t ↪ V) : sends (law fun k => ⇑(e k)) x y = (unif K).pr (e · • x = y) :=
  Law.pr_congr (unif K) fun k => (DFunLike.ext_iff (f := e k • x) (g := y)).symm

theorem pointwise_of_entries (card : Fintype.card V = 2 ^ n)
    (small : ∀ x y : Fin t ↪ V, deviation e x y ^ 2 ≤ 2 ^ (-(2 * n * t + 2 * s))) :
    PointwiseClose (law fun k => ⇑(e k)) t (2 ^ (-s)) := by
  refine pointwiseClose_iff.2 fun x y hx hy => ?_
  have entry := small ⟨x, hx⟩ ⟨y, hy⟩
  rw [deviation, ← sends_embedding, ← sq_abs, show -(2 * n * t + 2 * s) = (-s + -(n * t)) * (2 : ℕ) by push_cast; ring,
    Real.rpow_mul zero_le_two, Real.rpow_natCast, Real.rpow_add two_pos] at entry
  exact (le_of_pow_le_pow_left₀ two_ne_zero (by positivity) entry).trans
    (mul_le_mul_of_nonneg_left (two_rpow_le_p₀ card (le_card_of_injective hx)) (by positivity))

/-- By the Cauchy–Schwarz inequality. -/
theorem statistical_of_rows (card : Fintype.card V = 2 ^ n)
    (small : ∀ x : Fin t ↪ V, ∑ y, deviation e x y ^ 2 ≤ 2 ^ (-(n * t + 2 * s - 2))) :
    StatisticallyClose (law fun k => ⇑(e k)) t (2 ^ (-s)) := fun x hx event => by
  classical
  have few := le_card_of_injective hx
  obtain ⟨x, rfl⟩ : ∃ x' : Fin t ↪ V, ⇑x' = x := ⟨⟨x, hx⟩, rfl⟩
  show |(law (e · • x)).pr (event ·) - (law fun π : Perm V => π • x).pr (event ·)| ≤ _
  have ideal (y : Fin t ↪ V) : (law fun π : Perm V => π • x).mass y = p₀ V t :=
    (sends_embedding (e := fun π => π) x y).symm.trans (sends_uniform hx y.injective)
  have real (y : Fin t ↪ V) : (law (e · • x)).mass y - p₀ V t = deviation e x y := rfl
  have total : ∑ y, deviation e x y = 0 := by
    simp only [← real, sum_sub_distrib, Law.sum_mass, sum_const, card_univ, nsmul_eq_mul, card_tuples_mul_p₀ few,
      sub_self]
  have centred : (law (e · • x)).pr (event ·) - (law fun π : Perm V => π • x).pr (event ·) =
      ∑ y : Fin t ↪ V, ((if event y then 1 else 0) - 1 / 2) * deviation e x y := by
    rw [Law.pr_eq_sum, Law.pr_eq_sum, ← sum_sub_distrib, sum_filter]
    simp only [ideal, real, sub_mul, sum_sub_distrib, ← mul_sum, total, mul_zero, sub_zero, ite_mul, one_mul, zero_mul]
  have sign (y : Fin t ↪ V) : ((if event y then 1 else 0) - 1 / 2 : ℝ) ^ 2 = 2 ^ (-(2 : ℕ) : ℝ) := by
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast]
    split_ifs <;> norm_num
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [sq_abs, centred]
  refine sq_sum_le_card_mul_sum_sq.trans ?_
  simp only [mul_pow, sign, ← mul_sum]
  refine (mul_le_mul (card_tuples_le card) (mul_le_mul_of_nonneg_left (small x) (by positivity))
    (mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)) (by positivity)).trans_eq ?_
  simp only [sq, ← Real.rpow_add two_pos]
  exact congrArg _ (by push_cast; ring)

theorem row_le_squaredError (x : Fin t ↪ V) : ∑ y, deviation e x y ^ 2 ≤ squaredError e t :=
  single_le_sum (f := fun x => ∑ y, deviation e x y ^ 2) (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ x)

theorem entry_le_squaredError (x y : Fin t ↪ V) : deviation e x y ^ 2 ≤ squaredError e t :=
  (single_le_sum (f := fun y => deviation e x y ^ 2) (fun _ _ => sq_nonneg _) (mem_univ y)).trans
    (row_le_squaredError x)

/-- Markov's inequality, for a cipher with public randomness `ω`. -/
theorem forAllBut_squaredError_le {Ω : Type} [Finite Ω] [Nonempty Ω] {e : Ω → K → Perm V} {mean : ℝ}
    (h : ((unif Ω).ex fun ω => squaredError (e ω) t) ≤ mean) (k : ℝ) :
    ForAllBut (2 ^ k * mean) fun ω => squaredError (e ω) t ≤ 2 ^ (-k) := by
  simp only [ForAllBut, not_le]
  refine (Law.pr_gt_le _ (fun _ => squaredError_nonneg) (by positivity)).trans ?_
  rw [Real.rpow_neg zero_le_two, div_inv_eq_mul, mul_comm]
  gcongr

/-! ## With a key at each end, every entry occurs `N²` times -/

variable [AddCommGroup V]

/-- A translation of the inputs, or of the outputs, can be absorbed into the key. -/
def AbsorbsKeys (e : K → Perm V) : Prop :=
  ∀ v, (∃ φ : Perm K, ∀ k, e (φ k) = e k * addKey v) ∧ ∃ φ : Perm K, ∀ k, e (φ k) = addKey v * e k

theorem le_of_sum_translates_le (card : Fintype.card V = 2 ^ n) (ht : 0 < t) {φ : (Fin t ↪ V) → ℝ} {k : ℝ}
    (nonneg : ∀ x, 0 ≤ φ x) (small : ∑ x, φ x ≤ 2 ^ (-k)) (x : Fin t ↪ V) (same : ∀ v : V, φ (addKey v • x) = φ x) :
    φ x ≤ 2 ^ (-(k + n)) := by
  have distinct : Injective fun v : V => addKey v • x := fun _ _ h =>
    add_left_cancel (a := x ⟨0, ht⟩) (DFunLike.congr_fun h ⟨0, ht⟩)
  have orbit := (sum_le_sum_of_subset_of_nonneg (subset_univ (univ.map ⟨_, distinct⟩))
    fun x _ _ => nonneg x).trans small
  rw [neg_add', Real.rpow_sub two_pos, Real.rpow_natCast, le_div_iff₀' (by positivity)]
  simpa [same, card] using orbit

theorem AbsorbsKeys.row_le (h : AbsorbsKeys e) (card : Fintype.card V = 2 ^ n) (ht : 0 < t) {k : ℝ}
    (small : squaredError e t ≤ 2 ^ (-k)) (x : Fin t ↪ V) : ∑ y, deviation e x y ^ 2 ≤ 2 ^ (-(k + n)) := by
  refine le_of_sum_translates_le (φ := fun x => ∑ y, deviation e x y ^ 2) card ht
    (fun _ => sum_nonneg fun _ _ => sq_nonneg _) small x fun v => sum_congr rfl fun y _ => ?_
  obtain ⟨φ, absorbs⟩ := (h v).1
  rw [deviation, deviation, ← pr_unif_equiv φ (e · • x = y)]
  simp only [absorbs, mul_smul]

theorem AbsorbsKeys.entry_le (h : AbsorbsKeys e) (card : Fintype.card V = 2 ^ n) (ht : 0 < t) {k : ℝ}
    (small : squaredError e t ≤ 2 ^ (-k)) (x y : Fin t ↪ V) : deviation e x y ^ 2 ≤ 2 ^ (-(k + n + n)) := by
  refine le_of_sum_translates_le (φ := fun y => deviation e x y ^ 2) card ht (fun _ => sq_nonneg _)
    (h.row_le card ht small x) y fun v => ?_
  obtain ⟨φ, absorbs⟩ := (h v).2
  rw [deviation, deviation, ← pr_unif_equiv φ (e · • x = addKey v • y)]
  simp only [absorbs, mul_smul, smul_left_cancel_iff]

end OptimalRounds.LowMC
