import Shared.Quantum.Queries.Search

/-! # Searching and inverting a random function

A table with independent entries can be drawn in two stages: first a table of bad entries, and then a table whose good entries
overwrite it. The hybrid argument compares the runs before and after the second stage. -/

noncomputable section
namespace Shared.Quantum
variable {X Y : Type} [Fintype X]

/-- The two stages. -/
theorem ex_pi_le_of_overwrite (ν : X → Law Y) (good : X → Y → Prop) [∀ x, DecidablePred (good x)]
    (small : ∀ x, (ν x).pr (good x) < 1) {φ : (X → Y) → ℝ} {c : ℝ}
    (h : ∀ B : X → Y, (∀ x, ¬good x (B x)) → ((Law.pi ν).ex fun G => φ fun x => if good x (G x) then G x else B x) ≤ c) :
    (Law.pi ν).ex φ ≤ c := by
  have split (x : X) : ν x = ((ν x).cond fun y => ¬good x y).bind fun b => (ν x).map fun g => if good x g then g else b := by
    ext φ
    simp only [Law.ex_bind, Law.ex_map]
    rw [Law.ex_comm]
    have inner (g : Y) : (((ν x).cond fun y => ¬good x y).ex fun b => φ (if good x g then g else b)) =
        (if good x g then φ g else 0) + (if ¬good x g then 1 else 0) * ((ν x).cond fun y => ¬good x y).ex φ := by
      by_cases hg : good x g <;> simp [hg]
    simp only [inner]
    rw [Law.ex_add, Law.ex_mul_const, ← Law.pr_eq, Law.pr_mul_ex_cond, ← Law.ex_add]
    exact Law.ex_congr _ fun g => by by_cases hg : good x g <;> simp [hg]
  rw [funext split, Law.pi_bind, Law.ex_bind]
  refine Law.ex_le_const_support _ fun B hB => ?_
  rw [Law.pi_map, Law.ex_map]
  refine h B fun x => ?_
  have pos : 0 < (ν x).pr fun y => ¬good x y := by rw [Law.pr_not]; linarith [small x]
  exact ((Law.mem_support_cond pos).1 (Law.mem_support_pi.1 hB x)).2

namespace QueryAlgorithm
variable [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y] {ε : ℝ}

theorem one_le_search_bound (q : ℕ) (h : 1 ≤ ε) : 1 ≤ (2 * (q : ℝ) + 1) ^ 2 * ε :=
  h.trans (le_mul_of_one_le_left (zero_le_one.trans h) (one_le_pow₀ (le_add_of_nonneg_left (by positivity))))

/-- A table has independent entries, each of which is good with probability at most `ε`. Then `q` queries find a good entry
with probability at most (2q + 1)²ε. This covers a set that contains each point independently. -/
theorem search_independent_le (A : QueryAlgorithm (X × Y) X) (ν : X → Law Y) {good : X → Y → Prop}
    (hε : ∀ x, (ν x).pr (good x) ≤ ε) :
    ((Law.pi ν).ex fun H => A.prob (standardOracle H) fun x => good x (H x)) ≤ (2 * A.queries + 1) ^ 2 * ε := by
  classical
  rcases le_or_gt 1 ε with big | small
  · exact Law.ex_le_const _ fun H => (A.prob_le_one (isUnitary_standardOracle H) _).trans (one_le_search_bound _ big)
  refine ex_pi_le_of_overwrite ν good (fun x => (hε x).trans_lt small) fun B bad => ?_
  refine le_trans (Law.ex_mono _ fun G => A.prob_mono _ (F := fun x => good x (G x)) fun x hx => ?_)
    (A.search_le (Law.pi ν) (H₀ := B) (fun G x hx => (ite_eq_right hx).symm) fun x => (Law.pr_pi_apply ν x _).trans_le (hε x))
  by_contra hG
  exact bad x (by simpa only [ite_eq_right hG] using hx)

/-- Finding a preimage of a fixed value under a random function. -/
theorem search_preimage_le (A : QueryAlgorithm (X × Y) X) (y : Y) :
    ((unif (X → Y)).ex fun H => A.prob (standardOracle H) (H · = y)) ≤ (2 * A.queries + 1) ^ 2 / Fintype.card Y := by
  rw [unif_fun, div_eq_mul_one_div]
  exact A.search_independent_le (fun _ => unif Y) (good := fun _ v => v = y) fun _ => (pr_unif_eq y).le

/-- The same, if the value has also been planted at a uniform point. -/
theorem search_planted_le [Nonempty X] (A : QueryAlgorithm (X × Y) X) (y : Y) :
    ((unif (X → Y)).ex fun H => (unif X).ex fun x =>
      A.prob (standardOracle (Function.update H x y)) (Function.update H x y · = y)) ≤
      (2 * A.queries + 1) ^ 2 * (1 / Fintype.card X + 1 / Fintype.card Y) := by
  rcases le_or_gt (1 : ℝ) (1 / Fintype.card Y) with big | small
  · exact Law.ex_le_const _ fun H => Law.ex_le_const _ fun x => (A.prob_le_one (isUnitary_standardOracle _) _).trans
      (one_le_search_bound _ (big.trans (le_add_of_nonneg_left (by positivity))))
  rw [unif_fun]
  refine ex_pi_le_of_overwrite (fun _ => unif Y) (fun _ v => v = y) (fun _ => (pr_unif_eq y).trans_lt small) fun B bad => ?_
  have bound := A.search_le (((unif Y).iid X).prod (unif X)) (H₀ := B) (ε := 1 / Fintype.card X + 1 / Fintype.card Y)
    (H := fun ω => Function.update (fun z => if ω.1 z = y then ω.1 z else B z) ω.2 y)
    (marked := fun ω z => ω.2 = z ∨ ω.1 z = y)
    (fun ω z hz => by rw [Function.update_of_ne fun e => hz (.inl e.symm), ite_eq_right fun e => hz (.inr e)])
    fun z => (Law.pr_or_le _ _ _).trans (add_le_add
      (by rw [Law.pr_prod]; exact Law.ex_le_const _ fun _ => (pr_unif_eq z).le)
      (by rw [Law.pr_prod']
          exact Law.ex_le_const _ fun _ => ((Law.pr_pi_apply (fun _ => unif Y) z (· = y)).trans (pr_unif_eq y)).le))
  rw [Law.ex_prod] at bound
  refine le_trans (Law.ex_mono _ fun G => Law.ex_mono _ fun x => A.prob_mono _ fun z hz => ?_) bound
  by_contra unmarked
  rw [Function.update_of_ne fun e => unmarked (.inl e.symm), ite_eq_right fun e => unmarked (.inr e)] at hz
  exact bad z hz

end QueryAlgorithm

/-- **A random function is one-way.** Given the image of a uniform point, `q` queries find a preimage with probability at most
(2q + 1)² (1/|X| + 1/|Y|). -/
theorem randomFunction_oneWay [DecidableEq X] [Nonempty X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
    (A : Y → QueryAlgorithm (X × Y) X) {q : ℕ} (hq : ∀ y, (A y).queries ≤ q) :
    ((unif (X → Y)).ex fun H => (unif X).ex fun x => (A (H x)).prob (standardOracle H) (H · = H x)) ≤
      (2 * q + 1) ^ 2 * (1 / Fintype.card X + 1 / Fintype.card Y) := by
  -- Draw the image first, and plant it.
  have plant (x : X) : ((unif (X → Y)).ex fun H => (A (H x)).prob (standardOracle H) (H · = H x)) =
      (unif Y).ex fun y => (unif (X → Y)).ex fun H =>
        (A y).prob (standardOracle (Function.update H x y)) (Function.update H x y · = y) := by
    rw [Law.ex_comm, unif_fun, Law.ex_pi_update _ x]
    simp only [Function.update_self]
  rw [Law.ex_comm, Law.ex_congr _ plant, Law.ex_comm]
  refine Law.ex_le_const _ fun y => ?_
  rw [Law.ex_comm]
  refine ((A y).search_planted_le y).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 2) (by positivity))
  linarith [(Nat.cast_le (α := ℝ)).2 (hq y)]

end Shared.Quantum
