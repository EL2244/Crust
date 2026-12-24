import PolynomialFactoring.Mixing.Grain

/-!
# Quasirandom matrices (Definition 11.1 and Lemma 11.2)

A matrix of small norm has few columns that correlate with any given function, and few means one. If moreover no
quadruple of rank three is correlated, then a product of forty random rows behaves like coin tosses, four at a time.

The matrices are on all the points, and are scaled so that their entries are at most one.
-/

noncomputable section

namespace PolynomialFactoring.Coloring

open BigOperators Classical Finset

variable {Ω B P : Type} [Fintype Ω] [Coding Ω B] {M M' : Coloring Ω} {g : Ω → Ω → ℝ}

local notation "ν" => grain Ω
local notation "K" => slack Ω

variable (M g) in
/-- An invariant matrix with entries at most one, symmetric up to signs, whose norm is about `n ^ (5/6)` or less. -/
structure Quasirandom : Prop where
  invariant : M.Invariant () fun p : Ω × Ω => g p.1 p.2
  abs_le : ∀ x y, |g x y| ≤ 1
  abs_comm : ∀ x y, |g x y| = |g y x|
  norm_le : ∀ f : Ω → ℝ, (∀ x, |f x| ≤ 1) → ∑ u, (∑ x, f x * g x u) ^ 2 ≤ ν ^ 161

theorem Quasirandom.refine (hg : M.Quasirandom g) (finer : M'.Refines M) : M'.Quasirandom g :=
  { hg with invariant := finer.invariant hg.invariant }

variable (g) in
/-- The bias `τ` of the product of four columns, which are given as two pairs. -/
def bias (p q : Ω × Ω) : ℝ := 𝔼 x, g x p.1 * g x p.2 * (g x q.1 * g x q.2)

variable (g) in
/-- The bias is more than `n ^ (-1/20)`. -/
def Correlated (p q : Ω × Ω) : Prop := 1 < ν ^ 3 * |bias g p q|

theorem Quasirandom.abs_bias_le (hg : M.Quasirandom g) (p q : Ω × Ω) : |bias g p q| ≤ 1 :=
  M.abs_mean_le_one fun _ =>
    abs_mul_le_one (abs_mul_le_one (hg.abs_le _ _) (hg.abs_le _ _)) (abs_mul_le_one (hg.abs_le _ _) (hg.abs_le _ _))

variable (M) in
include M in
theorem one_lt_of_correlated {t : ℝ} (h : 1 < ν ^ 3 * |t|) : 1 < ν ^ 9 * |t| :=
  h.trans_le (mul_le_mul_of_nonneg_right (by linarith [M.mul_grain_pow_le 3 9, pow_pos M.grain_pos 3]) (abs_nonneg t))

/-- A column that correlates with an invariant function is definable. -/
theorem Quasirandom.determines_column [M.Short 100 B] (hg : M.Quasirandom g) {c : B} {f : Ω → ℝ} (hf : M.Invariant c f)
    (bounded : ∀ x, |f x| ≤ 1) {u : Ω} (heavy : 1 < ν ^ 9 * |𝔼 x, f x * g x u|) : M.Determines c u := by
  by_contra generic
  have one : M.rk u c = 1 := by
    have := M.rk_point_le u c
    have : M.rk u c ≠ 0 := fun h => generic (determines_of_rk_eq_zero h)
    omega
  have square : M.Invariant c fun u => (∑ x, f x * g x u) ^ 2 := by invariant [hg.invariant]
  have markov := square.markov (S := univ) (by invariant) (fun _ _ => sq_nonneg _) (mem_univ u)
  rw [one, pow_one] at markov
  have := M.grain_pos
  refine heavy.not_ge (M.abs_mean_le 9 51 rfl
    (abs_le_of_sq_le_sq (le_of_mul_le_mul_right ?_ M.size_pos) (by positivity)))
  calc _ ≤ _ := markov
    _ ≤ ν * ν ^ 161 := mul_le_mul M.slack_le_grain (hg.norm_le f bounded) (sum_nonneg fun _ _ => sq_nonneg _) this.le
    _ = _ := by rw [size_eq]; ring

/-- **Lemma 11.2(b).** Any three entries of a quadruple with a bias above `n ^ (-3/20)` determine the fourth. -/
theorem Quasirandom.determines_fourth (hg : M.Quasirandom g) {a b c d : Ω}
    (heavy : 1 < ν ^ 9 * |bias g (a, b) (c, d)|) :
    M.Determines (b, c, d) a ∧ M.Determines (a, c, d) b ∧ M.Determines (a, b, d) c ∧ M.Determines (a, b, c) d := by
  have last (u v w z : Ω) (e : ∀ x, g x u * g x v * g x w * g x z = g x a * g x b * (g x c * g x d)) :
      M.Determines (u, v, w) z :=
    hg.determines_column (f := fun x => g x u * g x v * g x w) (by invariant [hg.invariant])
      (fun x => abs_mul_le_one (abs_mul_le_one (hg.abs_le _ _) (hg.abs_le _ _)) (hg.abs_le _ _))
      (by rw [funext e]; exact heavy)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> exact last _ _ _ _ fun x => by ring

/-- For a random tuple `a` of forty rows, the products `∏ j, f (a j) p` with `p ∈ s` are nearly orthogonal: the matrix
of their correlations has small row sums. -/
def NearlyOrthogonal (f : Ω → P → ℝ) (s : Finset P) : Prop :=
  ∀ p ∈ s, ∑ q ∈ s, |𝔼 x, f x p * f x q| ^ 40 ≤ 2 * K

theorem NearlyOrthogonal.mono {f : Ω → P → ℝ} {s t : Finset P} (h : NearlyOrthogonal f t) (sub : s ⊆ t) :
    NearlyOrthogonal f s := fun p hp =>
  (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => pow_nonneg (abs_nonneg _) _).trans (h p (sub hp))

/-- The fortieth power makes a slight bias negligible, and the large biases are few. -/
theorem nearlyOrthogonal_of_determines [Coding Ω P] [M.Short 100 P] {f : Ω → P → ℝ} {s : Finset P}
    (bounded : ∀ x p, |f x p| ≤ 1) (card : #s ≤ size Ω ^ 2)
    (h : ∀ p ∈ s, ∀ q, 1 < ν ^ 3 * |𝔼 x, f x p * f x q| → M.Determines p q) : NearlyOrthogonal f s := by
  intro p hp
  have := M.grain_pos
  have square : 0 < size Ω ^ 2 := pow_pos M.size_pos 2
  rw [← sum_filter_add_sum_filter_not s (M.Determines p ·), two_mul]
  refine add_le_add ((sum_le_card_mul (c := 1) fun q _ => ?_).trans ?_)
    ((sum_le_card_mul (c := 1 / size Ω ^ 2) fun q hq => ?_).trans ?_)
  · exact pow_le_one₀ (abs_nonneg _) (M.abs_mean_le_one fun x => abs_mul_le_one (bounded _ _) (bounded _ _))
  · rw [mul_one]
    exact card_le_of_determines (M := M) (b := p) fun q hq => (mem_filter.1 hq).2
  · have slight := not_lt.1 fun k => (mem_filter.1 hq).2 (h p hp q k)
    rw [le_div_iff₀ square]
    refine le_of_eq_of_le ?_ (pow_le_one₀ (n := 40) (by positivity) slight)
    rw [size_eq, mul_pow, mul_comm, ← pow_mul, ← pow_mul]
  · rw [mul_one_div]
    exact ((div_le_one square).2 ((Nat.cast_le.2 (card_filter_le _ _)).trans card)).trans M.one_lt_slack.le

/-- The signs of a product of forty rows are nearly independent two at a time. -/
theorem Quasirandom.two_at_a_time (hg : M.Quasirandom g) (s : Finset Ω) : NearlyOrthogonal g s :=
  nearlyOrthogonal_of_determines (M := M) hg.abs_le ((card_le_size s).trans (le_self_pow₀ M.one_lt_size.le (by omega)))
    fun u _ _ heavy => hg.determines_column (f := fun x => g x u) (by invariant [hg.invariant]) (fun _ => hg.abs_le _ _)
      (M.one_lt_of_correlated heavy)

variable (g) in
/-- In the columns `X`, the signs of a product of forty rows are nearly independent four at a time. -/
def FourAtATime (X : Finset Ω) : Prop := NearlyOrthogonal (fun x (p : Ω × Ω) => g x p.1 * g x p.2) X.offDiag

/-- If no quadruple of rank three is correlated, then two distinct columns of a class determine every pair that
correlates with them. So there are few such pairs. -/
theorem Quasirandom.four_at_a_time (hg : M.Quasirandom g) (none : ∀ p q, Correlated g p q → M.rank (p, q) ≤ 2) {o : Ω}
    (one : M.rank o = 1) {X : Finset Ω} (alike : ∀ x ∈ X, M.Same o x) : FourAtATime g X := by
  refine nearlyOrthogonal_of_determines (M := M) (fun _ _ => abs_mul_le_one (hg.abs_le _ _) (hg.abs_le _ _))
    (card_le_size_sq _) ?_
  rintro ⟨u, v⟩ hp q heavy
  obtain ⟨hu, hv, ne⟩ := mem_offDiag.1 hp
  have first : M.rank u = 1 := (alike u hu).rank_eq.symm.trans one
  have second : M.rk v (u, ()) = 1 := Same.rk_eq_one (by rearrange (alike u hu).symm.trans (alike v hv)) first ne
  ranks only [first, second, none (u, v) q heavy]

end PolynomialFactoring.Coloring
