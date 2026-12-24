import RingLPN.Exact.Weight
import Shared.LinearAlgebra.Estimates

/-!
# From an exact weight to a fixed number of monomials (Lemma 8.2)

`W_w` is a signed combination of the `M_t` with `t ≤ w`, and the coefficients fall off geometrically as `t` decreases. We
prove this in dual form, which needs no names for the coefficients: a function that is small under the `M_t` is small under
`W_w`.
-/

noncomputable section
namespace RingLPN.Exact
open Complexity Finset Real

variable {n w ℓ : ℕ} [NeZero n]

/-- **Lemma 8.2**, in dual form. -/
theorem abs_ex_exactWeight_le (half : 2 * w ≤ n) {g : R n → ℝ} {B : ℝ}
    (small : ∀ t ≤ w, 2 ^ t * |(monomials n t).ex g| ≤ B) :
    2 ^ w * |(exactWeight n w).ex g| ≤ exp (3 * w ^ 2 / n) * B := by
  have hn := cast_pos (n := n)
  induction w using Nat.strong_induction_on generalizing g B with | _ w ih => ?_
  rcases w with _ | w
  · simpa [exactWeight_zero] using small 0 le_rfl
  have hB : 0 ≤ B := le_trans (by positivity) (small 0 (Nat.zero_le _))
  set p : ℝ := w / n with hp
  set E := exp (3 * w ^ 2 / n)
  have p0 : 0 ≤ p := by positivity
  have p1 : p ≤ 1 / 2 := by
    rw [hp, div_le_div_iff₀ hn two_pos]
    exact_mod_cast (by omega : w * 2 ≤ 1 * n)
  have added : 2 ^ w * |(exactWeight n w ⋆ monomials n 1).ex g| ≤ E * (B / 2) :=
    ih w (by omega) (by omega) (g := fun x => (monomials n 1).ex fun y => g (x + y)) fun t ht => by
      have := small (t + 1) (by omega)
      rw [monomials_add, ex_conv, pow_succ] at this
      linarith
  have lower : 2 ^ w * |(exactWeight n (w - 1)).ex g| ≤ 2 * (E * B) :=
    calc _ ≤ 2 ^ (w - 1 + 1) * |(exactWeight n (w - 1)).ex g| := by gcongr <;> [norm_num; omega]
      _ = 2 * (2 ^ (w - 1) * |(exactWeight n (w - 1)).ex g|) := by ring
      _ ≤ 2 * (exp (3 * (w - 1 : ℕ) ^ 2 / n) * B) :=
          mul_le_mul_of_nonneg_left (ih _ (by omega) (by omega) fun t ht => small t (by omega)) two_pos.le
      _ ≤ 2 * (exp (3 * w ^ 2 / n) * B) := by gcongr; omega
  have triangle : (1 - p) * |(exactWeight n (w + 1)).ex g| ≤
      |(exactWeight n w ⋆ monomials n 1).ex g| + p * |(exactWeight n (w - 1)).ex g| := by
    have := abs_sub ((exactWeight n w ⋆ monomials n 1).ex g) (p * (exactWeight n (w - 1)).ex g)
    rwa [sub_eq_of_eq_add (ex_add_monomial (by omega) g), abs_mul, abs_mul, abs_of_nonneg p0,
      abs_of_nonneg (by linarith : 0 ≤ 1 - p)] at this
  have EB : 0 ≤ E * B := mul_nonneg (exp_pos _).le hB
  refine le_of_mul_le_mul_left ?_ (exp_pos (-(2 * p)))
  calc exp (-(2 * p)) * (2 ^ (w + 1) * |(exactWeight n (w + 1)).ex g|)
      ≤ (1 - p) * (2 ^ (w + 1) * |(exactWeight n (w + 1)).ex g|) :=
        mul_le_mul_of_nonneg_right (exp_neg_two_mul_le_one_sub p0 p1) (by positivity)
    _ ≤ (4 * p + 1) * (E * B) := by
        rw [pow_succ]
        linarith [mul_le_mul_of_nonneg_left triangle (by positivity : (0 : ℝ) ≤ 2 ^ w), mul_le_mul_of_nonneg_left lower p0]
    _ ≤ exp (4 * p + 3 / n) * (E * B) :=
        mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (4 * p + 3 / n), div_pos three_pos hn]) EB
    _ = _ := by
        simp only [E, hp, ← mul_assoc, ← exp_add]
        congr 2
        push_cast
        ring

variable (n) in
/-- Independent errors, of which the `i`-th is a sum of `t i` random monomials. -/
def monomialErrors (t : Fin ℓ → ℕ) : Law (Fin ℓ → R n) := Law.pi fun i => monomials n (t i)

/-- Lemma 8.2, applied to each of `ℓ` errors in turn. -/
theorem abs_ex_iid_exactWeight_le (half : 2 * w ≤ n) {G : (Fin ℓ → R n) → ℝ} {B : ℝ}
    (small : ∀ t : Fin ℓ → ℕ, (∀ i, t i ≤ w) → |(monomialErrors n t).ex G| ≤ 2 ^ (∑ i, (w - t i)) * B) :
    |((exactWeight n w).iid (Fin ℓ)).ex G| ≤ exp (3 * w ^ 2 / n) ^ ℓ * B := by
  induction ℓ generalizing B with
  | zero => simpa [Subsingleton.elim (monomialErrors n _) ((exactWeight n w).iid (Fin 0))] using small 0 (by simp)
  | succ ℓ ih =>
    have first := abs_ex_exactWeight_le half (B := 2 ^ w * (exp (3 * w ^ 2 / n) ^ ℓ * B))
      (g := fun x => ((exactWeight n w).iid (Fin ℓ)).ex fun y => G (Fin.cons x y)) fun t₀ le => by
        have rest := ih (G := fun y => (monomials n t₀).ex fun x => G (Fin.cons x y)) (B := 2 ^ (w - t₀) * B) fun t ht => by
          have := small (Fin.cons t₀ t) (Fin.cases le ht)
          simp only [monomialErrors, Law.pi_finCons, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Law.ex_bind,
            Law.ex_map, pow_add] at this
          rw [Law.ex_comm]
          exact this.trans_eq (by ring)
        rw [Law.ex_comm, ← pow_mul_pow_sub (2 : ℝ) le]
        exact (mul_le_mul_of_nonneg_left rest (by positivity)).trans_eq (by ring)
    rw [Law.iid, Law.pi_finCons]
    exact le_of_mul_le_mul_left (first.trans_eq (by ring)) (by positivity : (0 : ℝ) < 2 ^ w)

/-- Equation (8.1). A bounded function with a noticeable mean under errors of exact weight `w` has a noticeable mean under
some fixed numbers of monomials, all of them within `d` of `w`. -/
theorem exists_counts (half : 2 * w ≤ n) {G : (Fin ℓ → R n) → ℝ} {ε : ℝ} {d : ℕ} (bounded : ∀ x, |G x| ≤ 1)
    (large : exp (3 * w ^ 2 / n) ^ ℓ * ε < |((exactWeight n w).iid (Fin ℓ)).ex G|) (hd : 1 ≤ 2 ^ d * ε) :
    ∃ t : Fin ℓ → ℕ, (∀ i, t i ≤ w ∧ w ≤ t i + d) ∧ ε ≤ |(monomialErrors n t).ex G| := by
  have pos : 0 ≤ ε := nonneg_of_mul_nonneg_right (zero_le_one.trans hd) (by positivity)
  obtain ⟨t, le, big⟩ : ∃ t : Fin ℓ → ℕ, (∀ i, t i ≤ w) ∧ 2 ^ (∑ i, (w - t i)) * ε < |(monomialErrors n t).ex G| := by
    by_contra none
    exact large.not_ge (abs_ex_iid_exactWeight_le half fun t ht => not_lt.1 fun lt => none ⟨t, ht, lt⟩)
  have below {k : ℕ} (hk : k ≤ ∑ i, (w - t i)) : 2 ^ k * ε < |(monomialErrors n t).ex G| :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hk) pos).trans_lt big
  refine ⟨t, fun i => ⟨le i, not_lt.1 fun far => ?_⟩, by simpa using (below (Nat.zero_le _)).le⟩
  have term : w - t i ≤ ∑ i, (w - t i) := single_le_sum (f := fun i => w - t i) (fun _ _ => Nat.zero_le _) (mem_univ i)
  linarith [below (k := d) (by omega), (monomialErrors n t).abs_ex_le_const bounded]

end RingLPN.Exact
