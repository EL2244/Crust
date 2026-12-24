import SecretSBoxes.Birthday
import SecretSBoxes.Cipher.Key.Rich
import SecretSBoxes.Cipher.Key.Violations

/-!
# Random samples are rich for `ρ > (K + 1)/2`

Section 4.2 counts about `N ^ (2 ρ - K)` equations in `K N` unknowns. That they imply all the others is a union bound. If
some tables solve the observed equations but not all, then so does their difference from the nearest true solution. A
difference of weight `d` survives with probability `exp (-d N ^ ε)`, and there are at most `(K N) ^ d` of these.
-/

set_option synthInstance.maxSize 4096
noncomputable section
namespace SecretSBoxes.Cipher
open Complexity Finset Filter Real

variable {K w : ℕ}

theorem sum_exp_weight_le {θ : ℝ} (small : K * N w * exp (-θ) ≤ 1) :
    ∑ e ∈ univ.erase (0 : Fin K → Word w → F2), exp (-θ * weight e) ≤ 2 * (K * N w * exp (-θ)) := by
  have binomial : ∑ e : Fin K → Word w → F2, exp (-θ * weight e) = (1 + exp (-θ)) ^ (K * N w) := by
    have one : ∑ b : F2, exp (-θ * if b = 1 then 1 else 0) = 1 + exp (-θ) := by
      simp [F2.sum_univ]
    simp only [weight, mul_sum, exp_sum]
    rw [← Fintype.prod_sum fun _ (u : Word w → F2) => ∏ v, exp (-θ * if u v = 1 then 1 else 0),
      ← Fintype.prod_sum fun _ (b : F2) => exp (-θ * if b = 1 then 1 else 0), one, prod_const, prod_const, card_univ,
      card_univ, card_word, Fintype.card_fin, pow_mul']
  have zero : weight (0 : Fin K → Word w → F2) = 0 := by simp [weight]
  have power := one_add_pow_le_exp_mul (x := exp (-θ)) (by linarith [exp_pos (-θ)]) (K * N w)
  rw [Nat.cast_mul] at power
  rw [sum_erase_eq_sub (mem_univ _), binomial, zero, mul_zero, exp_zero]
  linarith [exp_le_one_add_two_mul (by positivity) small]

theorem pr_layer_eq (f : Column K w ≃ Column K w) (i : Fin K) (v : Word w) :
    ((unif (Column K w)).pr fun a => f a i = v) = 1 / N w :=
  (pr_unif_equiv f fun a => a i = v).trans (pr_word_eq i v)

/-! ## One side of one middle S-box -/

/-- The two sides of a sample are uniform, subject to `f near = g far`. -/
def Linked (μ : Law (Pair K w)) (near far : Pair K w → Column K w) (f g : Column K w → Word w) : Prop :=
  ∀ a b, (μ.pr fun p => near p = a ∧ far p = b) = if f a = g b then (N w : ℝ) / N w ^ K / N w ^ K else 0

section Linked
variable {μ : Law (Pair K w)} {near far : Pair K w → Column K w} {f g : Column K w → Word w}

theorem Linked.pr_far_and (linked : Linked μ near far f g) (b : Column K w) (E : Column K w → Prop) :
    (μ.pr fun p => far p = b ∧ E (near p)) = (N w * (unif (Column K w)).pr fun a => f a = g b ∧ E a) / N w ^ K := by
  classical
  have each (a) : (μ.pr fun p => near p = a ∧ far p = b ∧ E (near p)) =
      N w * ((if f a = g b ∧ E a then (1 : ℝ) else 0) / N w ^ K) / N w ^ K := by
    rw [μ.pr_congr (F := fun p => (near p = a ∧ far p = b) ∧ E a) fun p => by grind]
    by_cases holds : E a
    · simp only [holds, and_true, linked a b]
      split_ifs <;> ring
    · simp [holds]
  rw [μ.pr_eq_sum_fiber _ near, Law.pr_eq (unif _), ex_unif, card_column, Nat.cast_pow (N w)]
  simp only [each, sum_div, mul_sum]

/-- Collisions on the far side give equations that imply all the others. -/
theorem Linked.pr_not_spans {L : Column K w ≃+ Column K w} {S : Fin K → SBox w} {i : Fin K}
    (linked : Linked μ near far (layer L S · i) g) (invertible : EntriesInvertible L) (hK : 3 ≤ K) {m : ℕ} {θ : ℝ}
    (many : ManyCollisions (N w ^ K) m (K * N w * θ)) (small : K * N w * exp (-θ) ≤ 1) :
    ((μ.iid (Fin m)).pr fun data => ¬Spans (layer L S · i) (Collide (fun p => ∃ n, data n = p) near far)) ≤
      2 * (K * N w * exp (-θ)) := by
  let Violates (e : Fin K → Word w → F2) : Prop :=
    ∀ s b, weight e / (K * N w) ≤ N w * (unif (Column K w)).pr fun a => layer L S a i = s ∧ lookups e a ≠ b
  let Survives (e : Fin K → Word w → F2) (data : Data K w m) : Prop :=
    ∀ n n', far (data n) = far (data n') → lookups e (near (data n)) = lookups e (near (data n'))
  have classes : (Fintype.card (Column K w) : ℝ) = N w ^ K := by rw [card_column, Nat.cast_pow]
  have rare (e) : ((μ.iid (Fin m)).pr fun data => Violates e ∧ Survives e data) ≤ exp (-θ * weight e) := by
    by_cases violates : Violates e
    · have uniform (b) : μ.pr (far · = b) = 1 / Fintype.card (Column K w) := by
        simpa only [and_true, pr_layer_eq, classes, mul_one_div_cancel (one_pos.trans_le (one_le_N w)).ne']
          using linked.pr_far_and b fun _ => True
      have varies (b c) : weight e / (K * N w) / Fintype.card (Column K w) ≤
          μ.pr fun p => far p = b ∧ lookups e (near p) ≠ c := by
        rw [linked.pr_far_and b (lookups e · ≠ c), classes]
        exact div_le_div_of_nonneg_right (violates _ _) (by positivity)
      have unknowns : (0 : ℝ) < K * N w := mul_pos (Nat.cast_pos.2 (by omega)) (Nat.cast_pos.2 (N_pos w))
      rw [← card_column] at many
      refine ((Law.pr_mono _ fun _ h => h.2).trans
        (many.pr_no_refutation uniform (div_nonneg (weight_nonneg e) unknowns.le) varies)).trans_eq ?_
      rw [← mul_assoc, div_mul_cancel₀ _ unknowns.ne', neg_mul, mul_comm]
    · exact (Law.pr_eq_zero _ fun _ h => violates h.1).trans_le (exp_pos _).le
  refine le_trans (Law.pr_mono_support _ fun data possible fails => ?_) <|
    (Law.pr_exists_mem_le _ _ _).trans ((sum_le_sum fun e _ => rare e).trans (sum_exp_weight_le small))
  by_contra none
  refine fails fun u solves a a' same => ?_
  obtain ⟨e, h, split, violates⟩ := exists_error (invertible.summand S i) u hK fun s => by
    simpa only [invertible.layer_eq_sum] using pr_layer_eq (layer L S) i s
  simp only [← invertible.layer_eq_sum] at split violates
  have link (n) : layer L S (near (data n)) i = g (far (data n)) := by_contra fun broken =>
    Law.pr_eq_zero_iff.1 ((linked _ _).trans (ite_eq_right broken)) _ (Law.mem_support_pi.1 possible n) ⟨rfl, rfl⟩
  obtain rfl : e = 0 := by_contra fun nonzero => none ⟨e, mem_erase.2 ⟨nonzero, mem_univ e⟩, violates, fun n n' collide => by
    rw [split, split, link, link, collide, solves _ _ ⟨_, _, ⟨n, rfl⟩, ⟨n', rfl⟩, rfl, rfl, collide⟩]⟩
  exact add_right_cancel ((split a).symm.trans ((split a').trans (congrArg (_ + h ·) same.symm)))

end Linked

/-! ## All the middle S-boxes -/

variable (Λ : Mixing K w) (S : Key K w) (k i : Fin K)

theorem linked_first : Linked (law fun x => (x, encrypt Λ S x)) (Pair.diagonal (k + i)) (Pair.column k)
    (middleInputs Λ S (k + i) · i) fun b => (S 1 (k + i) i).symm (middleOutputs Λ S k b i) := fun a b => by
  simp only [Equiv.eq_symm_apply]
  split_ifs with link
  · exact pr_diagonal_and_column Λ S k i link
  · rw [pr_law]
    exact Law.pr_eq_zero _ fun x ⟨near, far⟩ => link (near ▸ far ▸ middle_link Λ S x k i)

theorem linked_last : Linked (law fun x => (x, encrypt Λ S x)) (Pair.column k) (Pair.diagonal (k + i))
    (middleOutputs Λ S k · i) fun a => S 1 (k + i) i (middleInputs Λ S (k + i) a i) := fun b a =>
  ((Law.pr_congr _ fun _ => and_comm).trans (linked_first Λ S k i a b)).trans
    (if_congr ((Equiv.eq_symm_apply _).trans eq_comm) rfl rfl)

/-- The probability that some input of a middle S-box does not occur. -/
theorem pr_input_missed (m : ℕ) : ((samples (encrypt Λ S) m).pr fun data =>
    ∃ v, ∀ n, ¬middleInputs Λ S (k + i) (Pair.diagonal (k + i) (data n)) i = v) ≤ N w * exp (-(m / N w)) := by
  refine (Law.pr_exists_le_card_mul_const _ fun v => ?_).trans_eq (by rw [card_word])
  have once : ((unif (Block K w)).pr fun x => middleInputs Λ S (k + i) (shiftRows x (k + i)) i = v) = 1 / N w := by
    refine (pr_unif_comp (middleInputs_uniform Λ S k) fun u => u i i = v).trans ?_
    rw [unif_fun, Law.pr_pi_apply (fun _ => unif (Column K w)) i (· i = v), pr_word_eq]
  refine (pr_unif_forall fun x => ¬middleInputs Λ S (k + i) (shiftRows x (k + i)) i = v).trans_le ?_
  rw [Law.pr_not, Fintype.card_fin, ← mul_one_div, ← once]
  exact one_sub_pow_le_exp_neg_mul (Law.pr_le_one _ _) m

theorem pr_not_richAt (admissible : Admissible Λ) (hK : 3 ≤ K) {m : ℕ} {θ : ℝ} (nonneg : 0 ≤ θ)
    (many : ManyCollisions (N w ^ K) m (K * N w * θ)) (small : K * N w * exp (-θ) ≤ 1) :
    ((samples (encrypt Λ S) m).pr fun data => ¬RichAt Λ S (fun p => ∃ n, data n = p) k i) ≤
      (4 * K + 1) * N w * exp (-θ) := by
  have first := (linked_first Λ S k i).pr_not_spans (admissible 0 (k + i)).1 hK many small
  have last := (linked_last Λ S k i).pr_not_spans (admissible 1 k).2 hK many small
  have covers : θ ≤ m / N w := (le_div_iff₀' (Nat.cast_pos.2 (N_pos w))).2 <| le_trans
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (Nat.cast_nonneg _) (Nat.one_le_cast.2 k.pos)) nonneg) many.le_samples
  have middle := (pr_input_missed Λ S k i m).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.2 (neg_le_neg covers)) (Nat.cast_nonneg _))
  rw [← samples_eq_iid] at first last
  refine ((Law.pr_le_add _ fun data poor => ?_).trans
    (add_le_add ((Law.pr_or_le _ _ _).trans (add_le_add first last)) middle)).trans_eq (by ring)
  by_contra! fine
  exact poor ⟨fine.1.1, fine.1.2, fun v => let ⟨n, h⟩ := fine.2 v; ⟨_, ⟨n, rfl⟩, h⟩⟩

/-- For `ρ > (K + 1)/2` there are `N ^ ε` collisions for each of the `K N` unknowns. -/
theorem samples_rich {ρ : ℝ} (hK : 3 ≤ K) (many : (K + 1) / 2 < ρ) :
    ∀ᶠ w in atTop, ∀ (Λ : Mixing K w) (S : Key K w), Admissible Λ → 1 - 1 / (N w : ℝ) ≤
      (samples (encrypt Λ S) ⌊(N w : ℝ) ^ ρ⌋₊).pr fun data => ∀ k i, RichAt Λ S (fun p => ∃ n, data n = p) k i := by
  obtain ⟨ε, pos, collisions⟩ := many_collisions (by omega) many K
  have small : ∀ᶠ n : ℕ in atTop, K * n * exp (-(n : ℝ) ^ ε) ≤ 1 := by growth
  have total : ∀ᶠ n : ℕ in atTop, K * (K * ((4 * K + 1) * n * exp (-(n : ℝ) ^ ε))) ≤ 1 / n := by growth
  filter_upwards [collisions, for_large_N small, for_large_N total] with w collisions small total Λ S admissible
  have poor := Law.pr_exists_le_card_mul_const _ fun k => Law.pr_exists_le_card_mul_const _ fun i =>
    pr_not_richAt Λ S k i admissible hK (by positivity) collisions small
  rw [Fintype.card_fin] at poor
  refine (sub_le_sub_left (poor.trans total) 1).trans ?_
  rw [← Law.pr_not]
  exact Law.pr_mono _ fun data none k i => by_contra fun poor => none ⟨k, i, poor⟩

end SecretSBoxes.Cipher
