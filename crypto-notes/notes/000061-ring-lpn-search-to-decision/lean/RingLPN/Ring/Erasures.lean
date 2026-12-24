import RingLPN.Ring.Ideals

/-! # A random quasi-cyclic code corrects erasures (Lemma 7.4) -/

noncomputable section
namespace RingLPN
open Complexity Finset Cyclic

/-- A random multiple of `x` vanishes on the set `G` with probability at most `2 ^ (-h |G| / n)`, where `h` is the
dimension of the ideal `(x)`. -/
theorem Cyclic.exists_pr_vanishes_le {n : ℕ} [NeZero n] (x : R n) (G : Finset (ZMod n)) :
    ∃ m : ℕ, dim (Ideal.span {x}) * #G ≤ n * m ∧ ((unif (R n)).pr fun a => ∀ j ∈ G, (a * x).coeff j = 0) ≤ (1 / 2) ^ m := by
  obtain ⟨p, full⟩ := exists_full_window (dim (Ideal.span {x})) G
  set S : Finset (Fin (dim (Ideal.span {x}))) := {i | p + i.val ∈ G}
  refine ⟨_, full, ?_⟩
  calc _ ≤ (unif (R n)).pr fun a => ∀ i ∈ S, (a * x).window _ p i = 0 :=
        Law.pr_mono _ fun a zero i mem => zero _ (mem_filter.1 mem).2
    _ = ((unif F2).iid _).pr fun v => ∀ i ∈ S, v i = 0 := by rw [← unif_fun, ← law_window_mul x p, pr_law]
    _ = _ := (Law.pr_pi_forall_mem _ S fun _ b => b = 0).trans (by simp [pr_unif_eq])

/-- **Lemma 7.4.** Any fixed three quarters of the positions of a random quasi-cyclic code with four blocks determine the
message up to its parity, except with probability `2 / n`. -/
theorem pr_erasures_le (n : Nat.Primes) (odd : 2 < n.val) (G : Fin 4 → Finset (ZMod n)) (large : 3 * n.val ≤ ∑ t, #(G t)) :
    ((unif (Fin 4 → R n)).pr fun a => ∃ x : R n, x ≠ 0 ∧ x.parity = 0 ∧ ∀ t, ∀ j ∈ G t, (a t * x).coeff j = 0) ≤
      2 / n.val := by
  refine (pr_exists_even_le (n.2.odd_of_ne_two odd.ne') _ _ (C := 1) (z := (1 / 2) ^ 3) zero_le_one (by norm_num)
    (by norm_num) fun x _ => ?_).trans ?_
  · choose m full rare using fun t => exists_pr_vanishes_le x (G t)
    have many : 3 * dim (Ideal.span {x}) ≤ ∑ t, m t := Nat.le_of_mul_le_mul_left (by
      calc n.val * (3 * dim (Ideal.span {x})) = dim (Ideal.span {x}) * (3 * n.val) := by ring
        _ ≤ dim (Ideal.span {x}) * ∑ t, #(G t) := Nat.mul_le_mul_left _ large
        _ ≤ n.val * ∑ t, m t := by simpa only [mul_sum] using sum_le_sum fun t _ => full t) n.2.pos
    rw [unif_fun, Law.pr_pi_forall _ fun t (a : R n) => ∀ j ∈ G t, (a * x).coeff j = 0, one_mul, ← pow_mul]
    refine (prod_le_prod₀ (fun _ _ => Law.pr_nonneg ..) fun t _ => rare t).trans ?_
    rw [prod_pow_eq_pow_sum]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) many
  · calc _ = (2 / 2 ^ leastDim n : ℝ) := by norm_num [div_pow, ← div_eq_mul_inv]
      _ ≤ _ := div_le_div_of_nonneg_left two_pos.le (Nat.cast_pos.2 n.2.pos) (mod_cast lt_two_pow_leastDim.le)

end RingLPN
