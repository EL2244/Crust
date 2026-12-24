import Shared.Probability.Birthday
import Shared.Probability.Concentration.CountingEvents

/-! # A shuffle spreads out rare errors (Lemma 9.1(b))

The errors in the masks are rare, but they are not independent, and many of them might fall on one coordinate. Lay the masks
out in a table with one column for each coordinate, and shuffle every row. Whatever the errors are, the rows then meet a
given column independently. The paper shuffles all the masks at once and publishes the order. Here the best shuffle is fixed
in advance. -/

noncomputable section
namespace WorstCaseLpn
open Finset

variable {Ω A J : Type} [Fintype A] [Fintype J] {N T r : ℕ} [NeZero N] {δ : ℝ}

/-- The mean number of errors in a column. -/
def load (error : A → Fin N → Prop) : ℝ := ∑ a, (unif (Fin N)).pr (error a)

theorem load_nonneg (error : A → Fin N → Prop) : 0 ≤ load error := sum_nonneg fun _ _ => Law.pr_nonneg _ _

/-- Fixed errors are unlikely to crowd into one column. -/
theorem pr_crowded_le (error : A → Fin N → Prop) [∀ a i, Decidable (error a i)] (r : ℕ) :
    (((unif (Equiv.Perm (Fin N))).iid A).pr fun π => ∃ i, r < #{a | error a (π a i)}) ≤ N * load error ^ (r + 1) := by
  refine (Law.pr_exists_le_card_mul_const _ (p := load error ^ (r + 1)) fun i => ?_).trans_eq (by rw [Fintype.card_fin])
  have tail :=
    Law.pr_le_card_le_pow_div_factorial (fun _ : A => unif (Equiv.Perm (Fin N))) univ (fun a π => error a (π i)) (r + 1)
  rw [sum_congr rfl fun a _ => pr_unif_comp (law_perm_apply i) (error a)] at tail
  exact tail.trans (div_le_self (pow_nonneg (load_nonneg error) _) (by exact_mod_cast Nat.factorial_pos _))

private theorem ex_pr_comm {X Y : Type} (μ : Law X) (ν : Law Y) (E : X → Y → Prop) :
    (μ.ex fun x => ν.pr fun y => E x y) = ν.ex fun y => μ.pr fun x => E x y := by
  classical
  simp only [Law.pr_eq]
  exact Law.ex_comm ..

/-- Rare errors make a light load on average, however they depend on each other. -/
theorem ex_load_le (draw : Law Ω) (error : Ω → A → Fin N → Prop) (rare : ∀ a i, (draw.pr fun ω => error ω a i) ≤ δ) :
    (draw.ex fun ω => load (error ω)) ≤ Fintype.card A * δ :=
  have row (a : A) : (draw.ex fun ω => (unif (Fin N)).pr (error ω a)) ≤ δ :=
    (ex_pr_comm draw (unif (Fin N)) (error · a)).trans_le (Law.ex_le_const _ (rare a))
  (draw.ex_sum univ _).trans_le ((sum_le_sum fun a _ => row a).trans_eq (by simp))

omit [NeZero N] in
private theorem mul_pow_succ_le {x : ℝ} (pos : 0 < T) (few : N ≤ T ^ r) (nonneg : 0 ≤ x) (small : x ≤ 1 / T) :
    N * x ^ (r + 1) ≤ 1 / T :=
  calc _ ≤ (T : ℝ) ^ r * (1 / T) ^ (r + 1) :=
        mul_le_mul (by exact_mod_cast few) (pow_le_pow_left₀ nonneg small _) (pow_nonneg nonneg _) (by positivity)
    _ = _ := by rw [pow_succ, ← mul_assoc, ← mul_pow, mul_one_div_cancel (Nat.cast_ne_zero.2 pos.ne'), one_pow, one_mul]

/-- **Lemma 9.1(b).** If every mask is rarely wrong, then in some arrangement probably no column has more than `r` errors. -/
theorem exists_shuffle (draw : Law Ω) (error : Ω → J → Prop) [∀ ω j, Decidable (error ω j)]
    (rare : ∀ j, (draw.pr fun ω => error ω j) ≤ δ) (room : Fintype.card A * N ≤ Fintype.card J) (pos : 0 < T)
    (sparse : Fintype.card A * δ ≤ (1 / T) ^ 2) (few : N ≤ T ^ r) :
    ∃ position : A × Fin N ↪ J, (draw.pr fun ω => ∃ i, r < #{a | error ω (position (a, i))}) ≤ 2 / T := by
  obtain ⟨table⟩ : Nonempty (A × Fin N ↪ J) := Function.Embedding.nonempty_of_card_le (by simpa using room)
  let errors (ω : Ω) (a : A) (i : Fin N) := error ω (table (a, i))
  have threshold : (0 : ℝ) < 1 / T := one_div_pos.2 (Nat.cast_pos.2 pos)
  -- By Markov's inequality, the load is probably below `1 / T`.
  have mean := ex_load_le draw errors fun a i => rare (table (a, i))
  have heavy : (draw.pr fun ω => 1 / T ≤ load (errors ω)) ≤ 1 / T :=
    (draw.pr_ge_le (fun _ => load_nonneg _) threshold).trans ((div_le_iff₀ threshold).2 ((mean.trans sparse).trans_eq (sq _)))
  -- A random shuffle then spreads the errors, and some fixed shuffle does as well as a random one.
  obtain ⟨π, best⟩ := ((unif (Equiv.Perm (Fin N))).iid A).exists_le_ex fun π =>
    draw.pr fun ω => ∃ i, r < #{a | errors ω a (π a i)}
  refine ⟨(Equiv.prodCongrRight π).toEmbedding.trans table, best.trans ?_⟩
  rw [ex_pr_comm]
  refine (draw.ex_le_add_pr (bad := fun ω => 1 / T ≤ load (errors ω)) threshold.le (fun _ => Law.pr_le_one _ _) fun ω light =>
    (pr_crowded_le (errors ω) r).trans (mul_pow_succ_le pos few (load_nonneg _) (not_le.1 light).le)).trans ?_
  linarith [show (2 / T : ℝ) = 1 / T + 1 / T by ring]

end WorstCaseLpn
