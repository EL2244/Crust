import Shared.Probability.Basic

/-!
# A walk falls into a chain (Section 2)

Repeating one block iterates a random function `π` on the `N` vertices. Take `s` chains of `u` vertices each, where `s u²` is well
below `N`. The chains hardly merge, so they cover about `s u` vertices, and a walk of `u` steps from a random vertex hits one of
them with probability about `s u² / N`. Both facts hold because a walk sees fresh random values for as long as it keeps to new
vertices.
-/

noncomputable section
namespace AdviceCollisions.Attacks
open Finset
variable {V : Type} [DecidableEq V] {π π' : V → V} {v w : V} {s u p q : ℕ} {goal known : Finset V}

/-! ## Chains -/

/-- The first `u` vertices of the walk from `v`. -/
def chain (π : V → V) (v : V) (u : ℕ) : Finset V := (List.iterate π v u).toFinset

theorem chain_succ : chain π v (u + 1) = insert v (chain π (π v) u) := List.toFinset_cons

theorem card_chain_le : (chain π v u).card ≤ u := (List.toFinset_card_le _).trans_eq (List.length_iterate π v u)

theorem chain_congr (same : ∀ w ∈ chain π v u, π' w = π w) : chain π' v u = chain π v u := by
  induction u generalizing v with
  | zero => rfl
  | succ u ih =>
    rw [chain_succ, forall_mem_insert] at same
    rw [chain_succ, chain_succ, same.1, ih same.2]

/-- A walk that falls into a chain is carried to its end. -/
theorem exists_iterate_of_mem_chain (mem : w ∈ chain π v u) : ∃ p ≤ u, π^[u] v = π^[p] w := by
  obtain ⟨i, lt, rfl⟩ := List.mem_iterate.1 (List.mem_toFinset.1 mem)
  exact ⟨u - i, u.sub_le i, by rw [← Function.iterate_add_apply, Nat.sub_add_cancel lt.le]⟩

/-- The vertices on `s` chains. -/
def chains (π : V → V) (start : Fin s → V) (u : ℕ) : Finset V := univ.biUnion fun i => chain π (start i) u

theorem card_chains_le (π : V → V) (start : Fin s → V) (u : ℕ) : (chains π start u).card ≤ s * u :=
  (card_biUnion_le_card_mul _ _ u fun _ _ => card_chain_le).trans_eq (by rw [card_univ, Fintype.card_fin])

theorem chains_cons (start : Fin s → V) : chains π (Fin.cons v start : Fin (s + 1) → V) u = chains π start u ∪ chain π v u := by
  ext w
  simp [chains, Fin.exists_fin_succ, or_comm]

/-! ## Walks through new vertices -/

/-- The walk from `v` passes through `q` different vertices that are not `known`, and then arrives in `goal`. -/
def Arrives (π : V → V) (goal : Finset V) : (known : Finset V) → (v : V) → (q : ℕ) → Prop
  | _, v, 0 => v ∈ goal
  | known, v, q + 1 => v ∉ known ∧ Arrives π goal (insert v known) (π v) q

theorem arrives_congr (same : ∀ w ∉ known, π' w = π w) : Arrives π' goal known v q ↔ Arrives π goal known v q := by
  induction q generalizing known v with
  | zero => rfl
  | succ q ih => exact and_congr_right fun new => by rw [same v new, ih fun w new => same w (mt mem_insert_of_mem new)]

theorem Arrives.iterate_mem (h : Arrives π goal known v q) : π^[q] v ∈ goal := by
  induction q generalizing known v with
  | zero => exact h
  | succ q ih => exact ih h.2

theorem Arrives.card_union (h : Arrives π goal known v q) : (known ∪ chain π v q).card = known.card + q := by
  induction q generalizing known v with
  | zero => simp [chain]
  | succ q ih =>
    rw [chain_succ, union_insert, ← insert_union, ih h.2, card_insert_of_notMem h.1]
    omega

/-- If the goal is known, then this is the first arrival. -/
theorem Arrives.first (h : Arrives π goal known v q) (subset : goal ⊆ known) (mem : π^[p] v ∈ goal) : q ≤ p := by
  induction q generalizing known v p with
  | zero => exact p.zero_le
  | succ q ih =>
    cases p with
    | zero => exact absurd (subset mem) h.1
    | succ p => exact Nat.succ_le_succ (ih h.2 (subset.trans (subset_insert _ _)) mem)

variable [Fintype V] [Nonempty V]

theorem ex_pr_swap {α β : Type} (μ : Law α) (ν : Law β) (E : α → β → Prop) :
    (μ.ex fun a => ν.pr fun b => E a b) = ν.ex fun b => μ.pr fun a => E a b := Law.ex_comm _ _ _

/-- Each step goes to a uniform vertex, and at most `b` vertices are not new. -/
theorem le_ex_arrives (goal : Finset V) {b : ℕ} (size : known.card + q ≤ b) :
    (1 - q * (b / Fintype.card V)) * (goal.card / Fintype.card V) ≤
      (unif (V → V)).ex fun π => (unif V).pr fun v => Arrives π goal known v q := by
  induction q generalizing known with
  | zero => simp [Arrives, pr_unif_mem]
  | succ q ih =>
    have old : (known.card / Fintype.card V : ℝ) ≤ b / Fintype.card V :=
      div_le_div_of_nonneg_right (Nat.cast_le.2 (by omega)) (Nat.cast_nonneg _)
    have nonneg (n : ℕ) : (0 : ℝ) ≤ n / Fintype.card V := by positivity
    have each (v : V) : (if v ∈ known then 0 else (1 - q * (b / Fintype.card V : ℝ)) * (goal.card / Fintype.card V)) ≤
        (unif (V → V)).pr fun π => Arrives π goal known v (q + 1) := by
      split_ifs with new
      · exact Law.pr_nonneg _ _
      -- The rest of the walk does not read `π` at `v`, so that value can be drawn afresh.
      refine (ih (known := insert v known) (by rw [card_insert_of_notMem new]; omega)).trans_eq ?_
      rw [unif_fun, Law.pr_pi_update _ v]
      refine Law.ex_congr _ fun π => Law.pr_congr _ fun w => ?_
      rw [Arrives, Function.update_self, and_iff_right new]
      exact arrives_congr fun x other => (Function.update_of_ne (fun eq => other (mem_insert.2 (.inl eq))) _ _).symm
    rw [ex_pr_swap]
    refine le_trans ?_ (Law.ex_mono _ each)
    rw [Law.ex_ite, pr_unif_mem, Nat.cast_succ]
    linarith [mul_le_mul_of_nonneg_right old (nonneg goal.card),
      mul_nonneg (mul_nonneg (nonneg known.card) (mul_nonneg q.cast_nonneg (nonneg b))) (nonneg goal.card)]

/-- The chains are determined by the values on them, so the other values can be drawn afresh. -/
theorem ex_resample (start : Fin s → V) (φ : Finset V → (V → V) → ℝ)
    (outside : ∀ known π π', (∀ w ∉ known, π' w = π w) → φ known π' = φ known π) :
    ((unif (V → V)).ex fun π => φ (chains π start u) π) = (unif (V → V)).ex fun π => (unif (V → V)).ex (φ (chains π start u)) := by
  have same (π π' : V → V) : chains ((chains π start u).piecewise π π') start u = chains π start u :=
    biUnion_congr rfl fun i _ => chain_congr fun w mem => piecewise_eq_of_mem _ _ _ (mem_biUnion.2 ⟨i, mem_univ i, mem⟩)
  have exchange : Function.Involutive fun p : (V → V) × (V → V) =>
      ((chains p.1 start u).piecewise p.1 p.2, (chains p.1 start u).piecewise p.2 p.1) := fun p => by
    simp only [same]
    ext w <;> by_cases mem : w ∈ chains p.1 start u <;> simp [piecewise, same, mem]
  have exchanged := ex_unif_comp (law_bijective exchange.bijective) fun p => φ (chains p.1 start u) p.1
  simp only [ex_unif_pair, same, Law.ex_const] at exchanged
  exact exchanged.symm.trans
    (Law.ex_congr _ fun π => Law.ex_congr _ fun π' => outside _ _ _ fun w => piecewise_eq_of_notMem _ _ _)

/-- A walk of up to `u` steps avoids itself and the chains with probability at least one half, and then ends at a uniform vertex. -/
theorem le_ex_arrives_chains (small : 2 * ((s + 1) * u ^ 2) ≤ Fintype.card V) (start : Fin s → V) (goal : Finset V → Finset V)
    (hq : q ≤ u) : ((unif (V → V)).ex fun π => (goal (chains π start u)).card) / Fintype.card V / 2 ≤
      (unif (V → V)).ex fun π => (unif V).pr fun v => Arrives π (goal (chains π start u)) (chains π start u) v q := by
  rw [ex_resample start (fun known π => (unif V).pr fun v => Arrives π (goal known) known v q)
    fun _ _ _ same => Law.pr_congr _ fun _ => arrives_congr same, ← Law.ex_div_const, ← Law.ex_div_const]
  refine Law.ex_mono _ fun π => le_trans ?_ (le_ex_arrives _ (Nat.add_le_add (card_chains_le π start u) hq))
  have half : q * ((s * u + u : ℕ) / Fintype.card V : ℝ) ≤ 1 / 2 := by
    rw [← mul_div_assoc, div_le_div_iff₀ (Nat.cast_pos.2 Fintype.card_pos) two_pos, one_mul]
    exact_mod_cast (by linarith [Nat.mul_le_mul_right (s * u + u) hq] : q * (s * u + u) * 2 ≤ Fintype.card V)
  linarith [mul_le_mul_of_nonneg_right half
    (div_nonneg (Nat.cast_nonneg (goal (chains π start u)).card) (Nat.cast_nonneg (Fintype.card V)))]

/-! ## The two facts -/

/-- **The chains cover about `s u` vertices.** We choose their starts one at a time. -/
theorem exists_large_chains (small : 2 * (s * u ^ 2) ≤ Fintype.card V) :
    ∃ start : Fin s → V, s * u / 2 ≤ (unif (V → V)).ex fun π => (chains π start u).card := by
  classical
  induction s with
  | zero => exact ⟨Fin.elim0, by simp [chains]⟩
  | succ s ih =>
    obtain ⟨start, large⟩ := ih (le_trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ s.le_succ)) small)
    have likely := le_ex_arrives_chains small start (fun _ => univ) le_rfl
    rw [Law.ex_const, card_univ, div_self (Nat.cast_ne_zero.2 Fintype.card_ne_zero), ex_pr_swap] at likely
    obtain ⟨v, best⟩ := (unif V).exists_ex_le fun v => (unif (V → V)).pr fun π => Arrives π univ (chains π start u) v u
    have grows (π : V → V) : (chains π start u).card + u * (if Arrives π univ (chains π start u) v u then 1 else 0 : ℝ) ≤
        (chains π (Fin.cons v start : Fin (s + 1) → V) u).card := by
      rw [chains_cons]
      split_ifs with new
      · rw [new.card_union, Nat.cast_add, mul_one]
      · rw [mul_zero, add_zero]
        exact Nat.cast_le.2 (card_le_card subset_union_left)
    refine ⟨_, le_trans ?_ (Law.ex_mono _ grows)⟩
    rw [Law.ex_add, Law.ex_const_mul, ← Law.pr_eq, Nat.cast_succ]
    linarith [mul_le_mul_of_nonneg_left (likely.trans best) u.cast_nonneg]

/-- **A random walk is carried to the end of a chain with probability about `s u² / N`.** -/
theorem exists_chains (hs : 1 ≤ s) (small : 4 * (s * u ^ 2) ≤ Fintype.card V) : ∃ start : Fin s → V,
    s * u ^ 2 / (4 * Fintype.card V) ≤
      (unif (V → V)).ex fun π => (unif V).pr fun v => ∃ j < 2 * u, ∃ i, π^[u] (start i) = π^[j] v := by
  classical
  obtain ⟨start, large⟩ := exists_large_chains (V := V) (s := s) (u := u) (by omega)
  have each (q : ℕ) (hq : q ∈ range u) :=
    le_ex_arrives_chains (by linarith [Nat.mul_le_mul_right (u ^ 2) hs]) start (fun known => known) (mem_range.1 hq).le
  refine ⟨start, le_trans ?_ ((sum_le_sum each).trans ?_)⟩
  · rw [sum_const, card_range, nsmul_eq_mul]
    calc _ = u * (s * u / 2 / Fintype.card V / 2 : ℝ) := by ring
      _ ≤ _ := by gcongr
  -- A walk arrives at the chains for the first time at most once, and is then carried to the end of one.
  simp only [← Law.ex_sum, ← Law.ex_card_filter]
  refine Law.ex_mono _ fun π => ?_
  rw [Law.pr_eq]
  refine Law.ex_mono _ fun v => ?_
  split_ifs with carried
  · refine Nat.cast_le_one.2 (card_le_one.2 fun p hp q hq => le_antisymm ?_ ?_)
    · exact (mem_filter.1 hp).2.first subset_rfl (mem_filter.1 hq).2.iterate_mem
    · exact (mem_filter.1 hq).2.first subset_rfl (mem_filter.1 hp).2.iterate_mem
  · refine (Nat.cast_eq_zero.2 (card_eq_zero.2 (filter_false_of_mem fun q hq arrives => carried ?_))).le
    obtain ⟨i, -, mem⟩ := mem_biUnion.1 arrives.iterate_mem
    obtain ⟨p, hp, ends⟩ := exists_iterate_of_mem_chain mem
    exact ⟨p + q, by linarith [mem_range.1 hq], i, by rw [ends, Function.iterate_add_apply]⟩

end AdviceCollisions.Attacks
