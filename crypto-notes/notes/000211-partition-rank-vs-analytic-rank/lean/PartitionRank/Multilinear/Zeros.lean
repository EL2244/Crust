import PartitionRank.Multilinear.Multiaffine
import Shared.Probability.Basic

/-!
# Zero is the most likely value

An affine system has no more solutions than its homogeneous part. Applied to one argument at a time
(`pr_le_of_hybrid`), this remark gives the two counts of zeros in Lemma 3.1, and also the inequality `arank ≤ prank`.
-/

namespace PartitionRank

open Function Finset

variable {ι α : Type} [DecidableEq ι] [Fintype ι] {K : Type} [Field K]
  {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, Finite (V i)]
  {V' : ι → Type} [∀ i, AddCommGroup (V' i)] [∀ i, Module K (V' i)] [∀ i, Finite (V' i)]
  {W : Type} [AddCommGroup W] [Module K W]

/-- `E I` is a system that has been made homogeneous in the arguments in `I`: the difference, in the `i`-th argument, of
two solutions of `E I` solves `E (insert i I)`. Then the homogeneous system has the most solutions. -/
theorem pr_le_of_hybrid (E : Finset ι → (∀ i, V i) → Prop)
    (h : ∀ I, ∀ i ∉ I, ∀ x v w, E I (update x i v) → E I (update x i w) → E (insert i I) (update x i (v - w))) :
    (unif _).pr (E ∅) ≤ (unif _).pr (E univ) := by
  induction (univ : Finset ι) using Finset.induction with
  | empty => rfl
  | insert i I hi ih =>
    refine ih.trans ?_
    rw [unif_pi, Law.pr_pi_update _ i, Law.pr_pi_update _ i (E (insert i I))]
    refine Law.ex_mono _ fun x => ?_
    by_cases solvable : ∃ w, E I (update x i w)
    · obtain ⟨w, hw⟩ := solvable
      rw [← pr_unif_comp (law_add_right w)]
      exact Law.pr_mono _ fun v hv => by simpa using h I i hi x _ w hv hw
    · rw [Law.pr_eq_zero _ (not_exists.1 solvable)]
      exact Law.pr_nonneg _ _

/-- A bound on the probability of `E` at `x + φ y`, for every fixed `x`, is a bound at a uniform point. -/
theorem pr_le_of_forall_translate {X Y : Type} [AddCommGroup X] [Finite X] (μ : Law Y) (φ : Y → X) {E : X → Prop}
    {c : ℝ} (h : ∀ x, (μ.pr fun y => E (x + φ y)) ≤ c) : (unif X).pr E ≤ c :=
  calc (unif X).pr E = μ.ex fun y => (unif X).pr fun x => E (x + φ y) := by
        simp only [pr_unif_comp (law_add_right _) E, Law.ex_const]
    _ = (unif X).ex fun x => μ.pr fun y => E (x + φ y) := Law.ex_comm _ _ _
    _ ≤ c := Law.ex_le_const _ h

/-- **Lemma 3.1(a), for zeros.** Linear substitutions in the arguments make zeros more common. -/
theorem pr_zero_le_pr_comp_zero (F : MultilinearMap K V W) (l : ∀ i, V' i →ₗ[K] V i) :
    (unif _).pr (F · = 0) ≤ (unif (∀ i, V' i)).pr fun y => (F fun i => l i (y i)) = 0 := by
  refine pr_le_of_forall_translate (unif (∀ i, V' i)) (fun y i => l i (y i)) fun x => ?_
  let point (I : Finset ι) (y : ∀ i, V' i) : ∀ i, V i := fun i => (if i ∈ I then 0 else x i) + l i (y i)
  suffices (unif _).pr (fun y => F (point ∅ y) = 0) ≤ (unif _).pr fun y => F (point univ y) = 0 by
    simpa [point, Pi.add_def] using this
  refine pr_le_of_hybrid (fun I y => F (point I y) = 0) fun I i hi y v w hv hw => ?_
  have before (v) : point I (update y i v) = update (point I y) i (x i + l i v) :=
    eq_update_iff.2 ⟨by simp [point, hi], fun j hj => by simp [point, hj]⟩
  have after : point (insert i I) (update y i (v - w)) = update (point I y) i ((x i + l i v) - (x i + l i w)) :=
    eq_update_iff.2 ⟨by simp [point], fun j hj => by simp [point, hj]⟩
  rw [after, F.map_update_sub, ← before, ← before, hv, hw, sub_self]

/-- **Lemma 3.1(b).** A multiaffine map has no more zeros than its leading part. -/
theorem pr_zero_le_pr_leadingPart_zero {A F : α → (∀ i, V i) → K} (h : ∀ a, HasLeadingPart univ (A a) (F a)) :
    ((unif _).pr fun x => ∀ a, A a x = 0) ≤ (unif _).pr fun x => ∀ a, F a x = 0 := by
  choose f hf top sum using fun a => (h a).lower.exists_eq_sum
  -- Keep only the terms that involve every argument in `I`.
  have := pr_le_of_hybrid (fun I x => ∀ a, F a x + ∑ S, (if I ⊆ S then f a S x else 0) = 0)
    fun I i _ x v w hv hw a => by
      have term (S) : (if insert i I ⊆ S then f a S (update x i (v - w)) else 0) =
          (if I ⊆ S then f a S (update x i v) else 0) - if I ⊆ S then f a S (update x i w) else 0 := by
        by_cases hi : i ∈ S
        · by_cases hI : I ⊆ S <;> simp [insert_subset_iff, hi, hI, (hf a S).update_sub hi]
        · simp [insert_subset_iff, hi, (hf a S).update_of_notMem hi]
      simp only [term, sum_sub_distrib, (h a).multilinear.update_sub (mem_univ i)]
      linear_combination hv a - hw a
  have total (a x) : ∑ S, f a S x = A a x - F a x := by simpa using (congrFun (sum a) x).symm
  simpa [total, fun a => top a univ (ssubset_irrefl _)] using this

/-- Any `m` multilinear forms, in nonempty sets of arguments, vanish together with probability at least `q^(-m)`. -/
theorem one_le_mul_pr_forall_zero [Fintype K] {m : ℕ} {S : Fin m → Finset ι} {a : Fin m → (∀ i, V i) → K}
    (hS : ∀ j, (S j).Nonempty) (ha : ∀ j, IsMultilinearIn K (S j) (a j)) :
    1 ≤ (Fintype.card K : ℝ) ^ m * (unif _).pr fun x => ∀ j, a j x = 0 := by
  have likeliest (c : Fin m → K) :
      ((unif _).pr fun x => ∀ j, a j x = c j) ≤ (unif _).pr fun x => ∀ j, a j x = 0 := by
    have := pr_le_of_hybrid (fun I x => ∀ j, a j x = if ∃ i ∈ I, i ∈ S j then 0 else c j)
      fun I i _ x v w hv hw j => by
        by_cases hi : i ∈ S j
        · simp [(ha j).update_sub hi, hv j, hw j, hi]
        · simpa [(ha j).update_of_notMem hi, hi] using hv j
    simpa [show ∀ j, ∃ i, i ∈ S j from hS] using this
  have := (unif _).pr_exists_le_card_mul_const likeliest
  rw [Law.pr_eq_one _ fun x => ⟨(a · x), fun _ => rfl⟩] at this
  simpa using this

end PartitionRank
