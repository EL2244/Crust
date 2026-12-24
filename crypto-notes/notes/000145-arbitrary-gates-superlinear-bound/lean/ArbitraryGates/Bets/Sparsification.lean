import ArbitraryGates.Bets.Sunflowers
import Shared.LinearAlgebra.Logb
import Shared.ProofSystems.CNF
import Superlinear.Indicator

/-! # The sparsification lemma, with disjoint cases (Lemma 7.3)

We branch on large sunflowers until none is left, and then the formula is sparse. The weight of the added clauses is
bounded. It rises a little when we add a heart, and a lot when we add petals. So few steps on any path add petals, and
there are few paths. The cases become disjoint if, at the end, those that took the petals also say that the heart is
false.

The paper cites the lemma from Impagliazzo, Paturi and Zane, and its bound from Calabro, Impagliazzo and Paturi. Both
are proved here. -/

noncomputable section
namespace ArbitraryGates
open Finset ProofSystems Real Superlinear

namespace Sparsification
variable {V : Type} {k p : ℕ} {A m m' t : ℝ} {F N added : Finset (Finset (Literal V))} {H : Finset (Literal V)}
  {x : V → Bool}

/-- The assignment `x` makes some literal of the clause true. -/
def Hits (x : V → Bool) (C : Finset (Literal V)) : Prop := ∃ l ∈ C, x l.1 = l.2

/-- The assignment `x` makes every clause true. -/
def IsSolution (F : Finset (Finset (Literal V))) (x : V → Bool) : Prop := ∀ C ∈ F, Hits x C

variable [DecidableEq V]

/-- The solutions of `F` are the disjoint union of those of at most `m` sparse formulas. -/
def Splits (k : ℕ) (A : ℝ) (F : Finset (Finset (Literal V))) (m : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (case : ι → Finset (Finset (Literal V))), Fintype.card ι ≤ m ∧
    (∀ i, Sparse k A (case i)) ∧ ∀ x, 𝟙[IsSolution F x] = ∑ i, 𝟙[IsSolution (case i) x]

theorem Splits.mono (h : Splits k A F m) (le : m ≤ m') : Splits k A F m' :=
  let ⟨ι, _, case, few, rest⟩ := h
  ⟨ι, _, case, few.trans le, rest⟩

/-! ## Branching -/

theorem isSolution_strengthen : IsSolution (strengthen N F) x ↔ IsSolution N x ∧ IsSolution F x := by
  refine ⟨fun h => ⟨fun D hD => h D (mem_strengthen.2 (.inl hD)), fun C hC => by_contra fun missed => ?_⟩,
    fun h C hC => (mem_strengthen.1 hC).elim (h.1 C) (h.2 C ·.1)⟩
  refine missed (h C (mem_strengthen.2 (.inr ⟨hC, fun D hD above => ?_⟩)))
  obtain ⟨l, hl, holds⟩ := h D (mem_strengthen.2 (.inl hD))
  exact missed ⟨l, above hl, holds⟩

theorem IsSolution.petals (h : IsSolution F x) (missed : ¬Hits x H) : IsSolution (petals F H p) x := fun D hD => by
  obtain ⟨C, hC, rfl⟩ := mem_image.1 hD
  obtain ⟨l, hl, holds⟩ := h C (mem_sunflower.1 hC).1
  exact ⟨l, mem_sdiff.2 ⟨hl, fun heart => missed ⟨l, heart, holds⟩⟩, holds⟩

/-- Adds unit clauses which say that `H` is false. -/
def deny (H : Finset (Literal V)) (F : Finset (Finset (Literal V))) : Finset (Finset (Literal V)) :=
  (H.image fun l => {(l.1, !l.2)}) ∪ F

theorem isSolution_deny : IsSolution (deny H F) x ↔ ¬Hits x H ∧ IsSolution F x := by
  simp only [IsSolution, deny, forall_mem_union, forall_mem_image]
  exact and_congr_left' (by simp only [Hits, mem_singleton, exists_eq_left, not_exists, not_and, Bool.eq_not, ne_eq])

/-- Unit clauses belong to no sunflower. -/
theorem Sparse.deny (S : Sparse k A F) (wide : 0 < k) : Sparse k A (deny H F) := by
  have unit {C} (hC : C ∈ Sparsification.deny H F) : C.card = 1 ∨ C ∈ F :=
    (mem_union.1 hC).imp_left fun new => by obtain ⟨l, -, rfl⟩ := mem_image.1 new; exact card_singleton _
  refine ⟨fun C hC => (unit hC).elim (fun one => ⟨card_pos.1 (by omega), by omega⟩) (S.clauses C),
    fun H' p heart petal => ?_⟩
  refine le_trans (Nat.cast_le.2 (card_le_card fun C hC => ?_)) (S.thin H' p heart petal)
  obtain ⟨mem, shape⟩ := mem_sunflower.1 hC
  have := card_pos.2 heart
  exact mem_sunflower.2 ⟨(unit mem).resolve_left (by omega), shape⟩

/-- Either the heart is true, or it is false and all the petals are true. -/
theorem Splits.branch (heart : Splits k A (strengthen {H} F) m) (rest : Splits k A (strengthen (petals F H p) F) m')
    (wide : 0 < k) : Splits k A F (m + m') := by
  obtain ⟨ι, _, case, few, sparse, splits⟩ := heart
  obtain ⟨ι', _, case', few', sparse', splits'⟩ := rest
  refine ⟨ι ⊕ ι', inferInstance, Sum.elim case fun i => deny H (case' i), by simpa using add_le_add few few',
    Sum.forall.2 ⟨sparse, fun i => (sparse' i).deny wide⟩, fun x => ?_⟩
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, isSolution_deny, ind_and, ← mul_sum, ← splits, ← splits',
    isSolution_strengthen, show IsSolution {H} x ↔ Hits x H by simp [IsSolution]]
  by_cases solution : IsSolution F x
  · by_cases hit : Hits x H
    · simp [hit]
    · simp [hit, solution.petals hit]
  · simp [solution]

/-! ## Counting the cases -/

variable [Fintype V]

/-- The number of cases is exponential in the weight that can still be added, at any rate `t` that lets the two branches
share it. -/
theorem Stage.splits (S : Stage k A F added) (wide : 0 < k) (hA : 4 * k ≤ A) (nonneg : 0 ≤ t)
    (rate : exp (-(t * (1 / A ^ k / 2))) + exp (-(t * (1 / (4 * k) / 2))) ≤ 1) :
    Splits k A F (exp (t * (Fintype.card (Literal V) * (2 / A) - weight A added))) := by
  have one : (1 : ℝ) ≤ k := Nat.one_le_cast.2 wide
  have pos : 0 < A := by linarith
  have bounded {G : Finset (Finset (Literal V))} (S : Sparse k A G) := S.weight_le wide pos
  generalize Fintype.card (Literal V) * (2 / A) = most at bounded ⊢
  -- Every step gains at least half the weight of a clause of `k` literals, so no path has `n` steps.
  obtain ⟨n, steps⟩ := exists_nat_gt ((most - weight A added) / (1 / A ^ k / 2))
  rw [div_lt_iff₀ (by positivity)] at steps
  induction n generalizing F added with
  | zero => exact absurd (bounded S.sparse) (by simpa using steps)
  | succ n ih =>
    by_cases finished : ∀ H p, ¬Large k A F H p
    · exact ⟨Unit, inferInstance, fun _ => F, by simpa using mul_nonneg nonneg (sub_nonneg.2 (bounded S.sparse)),
        fun _ => ⟨S.clauses, fun H p heart petal => (not_lt.1 fun many => finished H p ⟨heart, petal, many⟩).trans
          (le_mul_of_one_le_left (by positivity) one_le_two)⟩, by simp⟩
    -- A branch that gains weight has exponentially fewer cases.
    have child {N h gain} (step : Step k A F N h) (enough : 1 / A ^ k ≤ gain) (le : gain ≤ weight A N) :
        Splits k A (strengthen N F) (exp (t * (most - weight A added)) * exp (-(t * (gain / 2)))) := by
      have progress := S.progress step wide pos
      refine (ih (S.next step) (by push_cast at steps; linarith)).mono ?_
      rw [← exp_add, ← mul_neg, ← mul_add]
      exact exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) nonneg)
    simp only [not_forall, not_not] at finished
    obtain ⟨_, _, given⟩ := finished
    obtain ⟨H, p, large, heart, rest⟩ := given.exists_steps wide hA
    refine (Splits.branch (child heart le_rfl ?_) (child (gain := 1 / (4 * k)) rest ?_ ?_) wide).mono ?_
    · obtain ⟨C, hC, -, longer⟩ := heart.shortens H (mem_singleton_self H)
      rw [weight, sum_singleton]
      exact one_div_le_one_div_of_le (pow_pos pos _)
        (pow_le_pow_right₀ (by linarith) (longer.le.trans (S.clauses C hC).2))
    · exact one_div_le_one_div_of_le (by linarith) (hA.trans (le_self_pow₀ (by linarith) wide.ne'))
    · rw [weight_of_size rest.size, card_petals, le_div_iff₀ (pow_pos pos p), one_div_mul_eq_div]
      exact large.2.2.le
    · rw [← mul_add]
      exact mul_le_of_le_one_right (exp_pos _).le rate

/-- A rate that works for `A = z ^ 3`. -/
theorem rate_suffices {z : ℝ} (wide : 0 < k) (hz : 16 * k ≤ z) :
    exp (-(2 * k * z ^ 2 * (1 / (z ^ 3) ^ k / 2))) + exp (-(2 * k * z ^ 2 * (1 / (4 * k) / 2))) ≤ 1 := by
  have one : (1 : ℝ) ≤ k := Nat.one_le_cast.2 wide
  have large : 1 ≤ z := by linarith
  have heart : 1 / (z ^ 3) ^ k + 1 ≤ exp (2 * k * z ^ 2 * (1 / (z ^ 3) ^ k / 2)) := by
    have factor : 1 ≤ k * z ^ 2 := one_le_mul_of_one_le_of_one_le one (one_le_pow₀ large)
    exact (add_one_le_exp _).trans (exp_le_exp.2 ((le_mul_of_one_le_left (by positivity) factor).trans_eq (by ring)))
  have rest : 1 + (z ^ 3) ^ k ≤ exp (2 * k * z ^ 2 * (1 / (4 * k) / 2)) :=
    calc 1 + (z ^ 3) ^ k ≤ 2 * (z ^ 3) ^ k := by linarith [one_le_pow₀ (n := k) (one_le_pow₀ (n := 3) large)]
      _ ≤ z ^ k * (z ^ 3) ^ k := mul_le_mul_of_nonneg_right (by linarith [le_self_pow₀ large wide.ne']) (by positivity)
      _ = z ^ (4 * k) := by ring
      _ ≤ exp z ^ (4 * k) := pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp z]) _
      _ = exp (16 * k * z / 4) := by rw [← exp_nat_mul]; congr 1; push_cast; ring
      _ ≤ exp (z * z / 4) := by gcongr
      _ = _ := by congr 1; field_simp
  rw [exp_neg, exp_neg]
  refine (add_le_add (inv_anti₀ (by positivity) heart) (inv_anti₀ (by positivity) rest)).trans_eq ?_
  have : 0 < (z ^ 3) ^ k := by positivity
  generalize (z ^ 3) ^ k = a at this
  field_simp
  ring

end Sparsification

open Sparsification in
/-- **Lemma 7.3 (sparsification).** The solutions of a `k`-CNF in `r` variables are the disjoint union of those of at
most 2^(ηr) `k`-CNFs, each with at most (16k/η)^(3k) r clauses. -/
theorem sparsification {V : Type} [Fintype V] {k : ℕ} {η : ℝ} (wide : 0 < k) (pos : 0 < η) (small : η ≤ 1) {ψ : CNF V}
    (width : ψ.WidthAtMost k) :
    ∃ (ι : Type) (_ : Fintype ι) (case : ι → CNF V), Fintype.card ι ≤ (2 : ℝ) ^ (η * Fintype.card V) ∧
      (∀ i, (case i).WidthAtMost k ∧ (case i).length ≤ (16 * k / η) ^ (3 * k) * Fintype.card V) ∧
      ∀ x, 𝟙[ψ.Holds x] = ∑ i, 𝟙[(case i).Holds x] := by
  classical
  by_cases empty : [] ∈ ψ
  · exact ⟨Empty, inferInstance, nofun, by simpa using rpow_nonneg zero_le_two _, nofun,
      fun x => by simpa using fun holds : ψ.Holds x => (holds [] empty).elim nofun⟩
  have one : (1 : ℝ) ≤ k := Nat.one_le_cast.2 wide
  obtain ⟨z, hz⟩ : ∃ z, z = 16 * k / η := ⟨_, rfl⟩
  have large : 16 * k ≤ z := hz ▸ le_div_self (by positivity) pos small
  have cube : z ≤ z ^ 3 := le_self_pow₀ (by linarith) (by omega)
  have start : Stage k (z ^ 3) (ψ.map List.toFinset).toFinset ∅ := by
    refine ⟨fun C hC => ?_, empty_subset _, ⟨by simp, fun H p _ _ => ?_⟩, by simp⟩
    · obtain ⟨C, mem, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hC)
      obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil C fun nil => empty (nil ▸ mem)
      exact ⟨⟨l, List.mem_toFinset.2 hl⟩, (List.toFinset_card_le C).trans (width C mem)⟩
    · have : 0 < z := by linarith
      rw [sunflower, filter_empty, card_empty, Nat.cast_zero]
      positivity
  obtain ⟨ι, _, case, few, sparse, splits⟩ := start.splits wide (by linarith) (by positivity) (rate_suffices wide large)
  have literals : (Fintype.card (Literal V) : ℝ) = Fintype.card V * 2 := by simp
  have nonneg : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  generalize (Fintype.card V : ℝ) = r at literals nonneg
  refine ⟨ι, inferInstance, fun i => (case i).toList.map toList, few.trans ?_,
    fun i => ⟨fun C hC => ?_, ?_⟩, fun x => ?_⟩
  · rw [rpow_def_of_pos two_pos, weight, sum_empty, sub_zero, literals]
    refine exp_le_exp.2 (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right half_lt_log_two.le (by positivity)))
    rw [hz]
    field_simp
    ring
  · obtain ⟨C, mem, rfl⟩ := List.mem_map.1 hC
    exact (length_toList C).trans_le ((sparse i).clauses C (mem_toList.1 mem)).2
  · rw [List.length_map, length_toList, ← hz, pow_mul, mul_comm _ r]
    refine ((sparse i).card_le wide (by linarith)).trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by linarith) k))
    rw [literals, mul_assoc, ← mul_div_assoc]
    exact mul_le_of_le_one_right nonneg ((div_le_one (by linarith)).2 (by linarith))
  · simpa only [IsSolution, Hits, CNF.Holds, Clause.Holds, List.mem_toFinset, List.forall_mem_map, mem_toList]
      using splits x

end ArbitraryGates
