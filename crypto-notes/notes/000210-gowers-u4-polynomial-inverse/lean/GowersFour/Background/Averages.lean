import Shared.Probability.Basic
import Shared.Probability.Concentration.Jensen
/-!
# Averages over a group, and polynomial losses

Lower bounds are kept in the form `p ^ (-r)`, because ranks and codimensions live on the scale of `r`.
A step of the proof has a polynomial loss if it replaces `r ≥ 1` by a constant multiple of `r`.
-/

noncomputable section

open BigOperators Finset

namespace GowersFour

/-! ## Means and probabilities -/

/-- The probability of an event, for `x` uniform on its type. -/
scoped macro:max "Pr[" x:ident ", " e:term "]" : term => `(Law.pr (unif _) fun $x => $e)

variable {α β : Type} [Fintype α]

theorem ex_expect (μ : Law β) (φ : β → α → ℝ) : (μ.ex fun b => 𝔼 a, φ b a) = 𝔼 a, μ.ex fun b => φ b a := by
  simp only [expect_eq_sum_div_card, Law.ex_div_const, Law.ex_sum]

section
variable {G M : Type} [AddCommGroup G] [Fintype G] [AddCommMonoid M] [Module ℚ≥0 M]

theorem mean_prod [Fintype β] (φ : α × β → M) : 𝔼 x, φ x = 𝔼 a, 𝔼 b, φ (a, b) := expect_product univ univ φ

theorem mean_add_right (h : G) (φ : G → M) : 𝔼 x, φ (x + h) = 𝔼 x, φ x := Fintype.expect_equiv (.addRight h) _ _ fun _ => rfl

theorem mean_add_left (h : G) (φ : G → M) : 𝔼 x, φ (h + x) = 𝔼 x, φ x := Fintype.expect_equiv (.addLeft h) _ _ fun _ => rfl

theorem mean_sub_left (h : G) (φ : G → M) : 𝔼 x, φ (h - x) = 𝔼 x, φ x := Fintype.expect_equiv (.subLeft h) _ _ fun _ => rfl

theorem mean_neg (φ : G → M) : 𝔼 x, φ (-x) = 𝔼 x, φ x := Fintype.expect_equiv (.neg G) _ _ fun _ => rfl

end

variable [Nonempty α]

theorem ex_unif_eq_expect (φ : α → ℝ) : (unif α).ex φ = 𝔼 a, φ a := by rw [ex_unif, Fintype.expect_eq_sum_div_card]

theorem pr_eq_expect (E : α → Prop) [DecidablePred E] : (unif α).pr E = 𝔼 a, if E a then (1 : ℝ) else 0 := by
  rw [Law.pr_eq, ex_unif_eq_expect]

theorem dens_eq_pr (E : α → Prop) [DecidablePred E] : dens {a | E a} = Pr[a, E a] := by simp [pr_unif, dens]

theorem mean_pr_comm [Fintype β] [Nonempty β] (E : α → β → Prop) : 𝔼 a, Pr[b, E a b] = 𝔼 b, Pr[a, E a b] := by
  simp only [← ex_unif_eq_expect]
  exact Law.ex_comm _ _ _

/-- Jensen's inequality for a power. -/
theorem mean_pow_le {X : α → ℝ} (h : ∀ a, 0 ≤ X a) (k : ℕ) : (𝔼 a, X a) ^ k ≤ 𝔼 a, X a ^ k := by
  simpa only [ex_unif_eq_expect] using (unif α).jensen_pow (fun a _ => h a) k

/-! ## Quantities that are not too small -/

/-- `x` is at least `p ^ (-r)`. -/
def Large (p : ℕ) (r x : ℝ) : Prop := (p : ℝ) ^ (-r) ≤ x

variable {p : ℕ} [Fact p.Prime] {r s x y : ℝ}

theorem two_le_prime : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le

theorem one_lt_prime : (1 : ℝ) < p := one_lt_two.trans_le two_le_prime

theorem prime_pos : (0 : ℝ) < p := one_pos.trans one_lt_prime

theorem prime_rpow_pos (r : ℝ) : 0 < (p : ℝ) ^ r := Real.rpow_pos_of_pos prime_pos r

theorem large_rpow_iff : Large p r ((p : ℝ) ^ (-s)) ↔ s ≤ r := by
  rw [Large, Real.rpow_le_rpow_left_iff one_lt_prime, neg_le_neg_iff]

omit [Fact p.Prime] in
theorem Large.trans (h : Large p r x) (le : x ≤ y) : Large p r y := le_trans h le

theorem Large.pos (h : Large p r x) : 0 < x := (prime_rpow_pos _).trans_le h

theorem Large.mono (h : Large p r x) (le : r ≤ s) : Large p s x := (large_rpow_iff.2 le).trans h

theorem Large.mul (hx : Large p r x) (hy : Large p s y) : Large p (r + s) (x * y) := by
  rw [Large, neg_add, Real.rpow_add prime_pos]
  exact mul_le_mul hx hy (prime_rpow_pos _).le hx.pos.le

theorem Large.pow (h : Large p r x) (k : ℕ) : Large p (k * r) (x ^ k) := by
  induction k with
  | zero => simp [Large]
  | succ k ih => rw [pow_succ, Nat.cast_succ, add_one_mul]; exact ih.mul h

omit [Fact p.Prime] in
theorem Large.exists {X : α → ℝ} (h : Large p r (𝔼 a, X a)) : ∃ a, Large p r (X a) :=
  (exists_le_of_le_expect univ_nonempty h).imp fun _ => And.right

/-- If a quantity that is at most 1 has a large mean, then it is often large. -/
theorem Large.popular {X : α → ℝ} (h : Large p r (𝔼 a, X a)) (le : ∀ a, X a ≤ 1) :
    Large p (r + 1) Pr[a, Large p (r + 1) (X a)] := by
  have split := (unif α).ex_le_add_pr (bad := fun a => Large p (r + 1) (X a)) (prime_rpow_pos (p := p) (-(r + 1))).le le
    fun a small => (not_le.1 small).le
  rw [ex_unif_eq_expect] at split
  have scale : (p : ℝ) ^ (-r) = (p : ℝ) ^ (-(r + 1)) * p := by
    rw [← Real.rpow_add_one prime_pos.ne']
    congr 1
    ring
  have := mul_le_mul_of_nonneg_left (two_le_prime (p := p)) (prime_rpow_pos (p := p) (-(r + 1))).le
  rw [Large] at h ⊢
  linarith

/-- Conversely, a quantity that is often large has a large mean. -/
theorem Large.mean {E : α → Prop} {X : α → ℝ} (h : Large p r Pr[a, E a]) (large : ∀ a, E a → Large p s (X a))
    (nonneg : ∀ a, 0 ≤ X a) : Large p (r + s) (𝔼 a, X a) := by
  classical
  refine (h.mul (large_rpow_iff.2 le_rfl)).trans ?_
  rw [pr_eq_expect, expect_mul]
  gcongr with a
  split_ifs with ha
  exacts [(one_mul _).trans_le (large a ha), (zero_mul _).trans_le (nonneg a)]

/-- Jensen's inequality. -/
theorem large_mean (μ : Law β) {R X : β → ℝ} (h : ∀ a, Large p (R a) (X a)) : Large p (μ.ex R) (μ.ex X) := by
  rw [Large, ← Law.ex_neg]
  exact (μ.jensen_const_rpow prime_pos _).trans (μ.ex_mono h)

variable (p) in
/-- Replacing `r` by `C r` is raising `δ` to a fixed power. -/
theorem exists_exponent (C : ℝ) : ∃ k : ℕ, ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 / 2 →
    ∃ r, 1 ≤ r ∧ Large p r δ ∧ ∀ {x}, Large p (C * r) x → δ ^ k ≤ x := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((p : ℝ) ^ C) one_lt_two
  refine ⟨k, fun {δ} pos small => ?_⟩
  obtain ⟨r, rfl⟩ : ∃ r : ℝ, 2 ^ (-r) = δ := ⟨-Real.logb 2 δ, by rw [neg_neg, Real.rpow_logb two_pos one_lt_two.ne' pos]⟩
  rw [one_div, ← Real.rpow_neg_one, Real.rpow_le_rpow_left_iff one_lt_two] at small
  refine ⟨r, by linarith, Real.rpow_le_rpow_of_nonpos two_pos two_le_prime (by linarith), le_trans ?_⟩
  rw [← mul_neg, Real.rpow_mul prime_pos.le, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, mul_comm,
    Real.rpow_mul zero_le_two, Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_nonpos (prime_rpow_pos C) hk.le (by linarith)

end GowersFour
