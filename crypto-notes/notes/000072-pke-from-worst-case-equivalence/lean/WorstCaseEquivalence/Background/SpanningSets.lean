import WorstCaseEquivalence.Background.Actions
import WorstCaseEquivalence.Background.PolyTime
import Shared.Complexity.PermGroups.Rules
import Shared.Cryptography.Approximate.Permutations

/-!
# Random elements of a permutation group

A uniform element of a permutation group can be drawn in polynomial time, and the products of polynomially many such elements
span all the matrices of the group over the integers. This takes the place of the closure in the proof of Lemma 7.5, and
needs no Hermite normal form.

As long as the span misses half of the group, a new element doubles the number of subset sums with probability at least `1 / 2`.
But subset sums have small entries, so there cannot be many of them.
-/

noncomputable section
namespace WorstCaseEquivalence
open Complexity Cryptography Equiv PermGroups Pointwise

section Probability
variable {n : ℕ} (G : Subgroup (Perm (Fin n)))

/-- A uniform element of `G`. -/
def uniformIn : Law (Perm (Fin n)) := law fun g : G => g.1

@[simp] theorem mem_support_uniformIn {g : Perm (Fin n)} : g ∈ (uniformIn G).support ↔ g ∈ G := by
  simp [uniformIn]

variable {G} in
theorem ex_uniformIn_mul {h : Perm (Fin n)} (hh : h ∈ G) (φ : Perm (Fin n) → ℝ) :
    ((uniformIn G).ex fun g => φ (g * h)) = (uniformIn G).ex φ :=
  ex_unif_comp (law_mul_right (⟨h, hh⟩ : G)) fun g => φ g.1

/-- A uniform permutation, divided by the canonical representative of its coset, is uniform in `G`. -/
theorem uniformIn_eq_law : uniformIn G = law fun π : Perm (Fin n) => (pick (π • (G : Set (Perm (Fin n)))))⁻¹ * π := by
  let r (π : Perm (Fin n)) := (pick (π • (G : Set (Perm (Fin n)))))⁻¹ * π
  have mem (π) : r π ∈ G := by
    have := mem_smul_iff.1 (pick_mem (C := π • (G : Set (Perm (Fin n)))) ⟨π, mem_smul_iff.2 (by simp)⟩)
    simpa [r] using G.inv_mem this
  have mul (π) (g : G) : r (π * g) = r π * g := by
    simp only [r, mul_smul, smul_coe_set g.2, mul_assoc]
  refine Law.ext' fun φ => ?_
  calc (uniformIn G).ex φ = (unif (Perm (Fin n))).ex fun π => (unif G).ex fun g => φ (r (π * g)) := by
        refine ((Law.ex_congr _ fun π => ?_).trans (Law.ex_const _ _)).symm
        simp only [mul]
        exact ex_unif_comp (law_mul_left (⟨r π, mem π⟩ : G)) fun g => φ g.1
    _ = _ := by
        rw [Law.ex_comm]
        exact (Law.ex_congr _ fun g : G => ex_unif_comp (law_mul_right g.1) fun π => φ (r π)).trans (Law.ex_const _ _)

/-- The integer span of the matrices of a list. -/
private def spanOf (l : List (Perm (Fin n))) : Submodule ℤ (Square ℤ n) := Submodule.span ℤ (permMatrix ℤ '' {g | g ∈ l})

private theorem spanOf_le_cons (g : Perm (Fin n)) (l : List (Perm (Fin n))) : spanOf l ≤ spanOf (g :: l) :=
  Submodule.span_mono (Set.image_mono fun _ => List.mem_cons_of_mem g)

/-- The subset sums of these matrices. -/
private def subsetSums (l : List (Perm (Fin n))) : Finset (Square ℤ n) := (l.map (permMatrix ℤ)).toFinset.subsetSum

private theorem subsetSums_spec (l : List (Perm (Fin n))) (X : Square ℤ n) (hX : X ∈ subsetSums l) :
    X ∈ spanOf l ∧ ∀ i j, 0 ≤ X i j ∧ X i j ≤ l.length := by
  obtain ⟨B, hB, rfl⟩ := Finset.mem_subsetSum_iff.1 hX
  have mem (Y) (hY : Y ∈ B) : ∃ g ∈ l, permMatrix ℤ g = Y := by simpa using hB hY
  refine ⟨sum_mem fun Y hY => Submodule.subset_span (mem Y hY), fun i j => ?_⟩
  have entry (Y) (hY : Y ∈ B) : 0 ≤ Y i j ∧ Y i j ≤ 1 := by
    obtain ⟨g, -, rfl⟩ := mem Y hY
    rw [permMatrix_apply]
    split_ifs <;> omega
  rw [Matrix.sum_apply]
  refine ⟨Finset.sum_nonneg fun Y hY => (entry Y hY).1, (Finset.sum_le_sum fun Y hY => (entry Y hY).2).trans ?_⟩
  simpa using (Finset.card_le_card hB).trans (List.toFinset_card_le _)

private theorem card_subsetSums_le (l : List (Perm (Fin n))) : (subsetSums l).card ≤ (l.length + 1) ^ (n * n) := by
  have bound (X : subsetSums l) := (subsetSums_spec l X X.2).2
  have := Fintype.card_le_of_injective (fun (X : subsetSums l) (p : Fin n × Fin n) =>
    (⟨(X.1 p.1 p.2).toNat, by have := bound X p.1 p.2; omega⟩ : Fin (l.length + 1))) fun X Y h => by
      ext i j
      have := bound X i j
      have := bound Y i j
      have : (X.1 i j).toNat = (Y.1 i j).toNat := congrArg Fin.val (congrFun h (i, j))
      omega
  simpa using this

private theorem subsetSums_subset_cons (g : Perm (Fin n)) (l : List (Perm (Fin n))) : subsetSums l ⊆ subsetSums (g :: l) :=
  Finset.subsetSum_mono (by simp)

private theorem card_subsetSums_pos (l : List (Perm (Fin n))) : 0 < (subsetSums l).card := Finset.subsetSum_nonempty.card_pos

/-- An element outside the span doubles the number of subset sums. -/
private theorem card_subsetSums_cons {g : Perm (Fin n)} {l : List (Perm (Fin n))} (h : permMatrix ℤ g ∉ spanOf l) :
    2 * (subsetSums l).card ≤ (subsetSums (g :: l)).card := by
  have disjoint : Disjoint (subsetSums l) (permMatrix ℤ g +ᵥ subsetSums l) := Finset.disjoint_left.2 fun X hX hX' => h <| by
    obtain ⟨Y, hY, rfl⟩ := Finset.mem_vadd_finset.1 hX'
    simpa using sub_mem (subsetSums_spec l _ hX).1 (subsetSums_spec l _ hY).1
  have shifted : permMatrix ℤ g +ᵥ subsetSums l ⊆ subsetSums (g :: l) := by
    rw [subsetSums, subsetSums, List.map_cons, List.toFinset_cons]
    exact Finset.vadd_finset_subsetSum_subset_subsetSum_insert fun mem => h (Submodule.subset_span (by simpa using mem))
  simpa [disjoint, two_mul] using Finset.card_le_card (Finset.union_subset (subsetSums_subset_cons g l) shifted)

/-- The span of the list contains more than half of `G`. -/
private def SpansMost (l : List (Perm (Fin n))) : Prop := 1 / 2 < (uniformIn G).pr fun g => permMatrix ℤ g ∈ spanOf l

open Classical in
private def potential (l : List (Perm (Fin n))) : ℝ := if SpansMost G l then 0 else 1 / (subsetSums l).card

private theorem potential_le (l : List (Perm (Fin n))) : potential G l ≤ 1 / (subsetSums l).card := by
  unfold potential
  split_ifs <;> simp

private theorem ex_potential_cons (l : List (Perm (Fin n))) :
    ((uniformIn G).ex fun g => potential G (g :: l)) ≤ 3 / 4 * potential G l := by
  classical
  by_cases most : SpansMost G l
  · have still (g) : SpansMost G (g :: l) := most.trans_le (Law.pr_mono _ fun _ h => spanOf_le_cons g l h)
    simp [potential, most, still]
  have pos : (0 : ℝ) < (subsetSums l).card := by exact_mod_cast card_subsetSums_pos l
  have step (g) : potential G (g :: l) ≤ (if permMatrix ℤ g ∈ spanOf l then 1 else 1 / 2) * (1 / (subsetSums l).card : ℝ) := by
    refine (potential_le G _).trans ?_
    split_ifs with h
    · rw [one_mul]
      exact one_div_le_one_div_of_le pos (by exact_mod_cast Finset.card_le_card (subsetSums_subset_cons g l))
    · rw [one_div_mul_one_div]
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast card_subsetSums_cons h)
  refine (Law.ex_mono _ step).trans ?_
  rw [Law.ex_mul_const, Law.ex_ite, potential, ite_eq_right most]
  exact mul_le_mul_of_nonneg_right (by linarith [not_lt.1 most]) (by simp)

private theorem pr_not_spansMost (N : ℕ) :
    (((uniformIn G).iid (Fin N)).pr fun g => ¬SpansMost G (List.ofFn g)) ≤ (N + 1) ^ (n * n) * (3 / 4) ^ N := by
  have decay : (((uniformIn G).iid (Fin N)).ex fun g => potential G (List.ofFn g)) ≤ (3 / 4) ^ N := by
    induction N with
    | zero => simpa [subsetSums, Finset.subsetSum] using potential_le G []
    | succ N ih =>
      rw [Law.iid, Law.pi_finCons]
      simp only [Law.ex_bind, Law.ex_map, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
      rw [Law.ex_comm]
      refine (Law.ex_mono _ fun g => ex_potential_cons G _).trans ?_
      rw [Law.ex_const_mul, pow_succ']
      exact mul_le_mul_of_nonneg_left ih (by norm_num)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left decay (by positivity))
  rw [← Law.ex_const_mul]
  refine Law.pr_le_ex _ (fun g => mul_nonneg (by positivity) (by unfold potential; split_ifs <;> simp)) fun g h => ?_
  rw [potential, ite_eq_right h, mul_one_div, one_le_div (by exact_mod_cast card_subsetSums_pos _)]
  exact_mod_cast List.length_ofFn (f := g) ▸ card_subsetSums_le (List.ofFn g)

/-- Every element of `G` is a product of two elements of any set that contains more than half of `G`. -/
private theorem SpansMost.spans {N : ℕ} {g : Fin N → Perm (Fin n)} (most : SpansMost G (List.ofFn g)) (mem : ∀ i, g i ∈ G) :
    Spans (Finset.univ.image fun p : Fin N × Fin N => g p.1 * g p.2) G := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hx
    exact G.mul_mem (mem _) (mem _)
  let In (y : Perm (Fin n)) := permMatrix ℤ y ∈ spanOf (List.ofFn g)
  have same : ((uniformIn G).pr fun y => In (y⁻¹ * x)) = (uniformIn G).pr In :=
    pr_unif_equiv ((Equiv.inv G).trans (Equiv.mulRight (⟨x, hx⟩ : G))) fun y => In y.1
  obtain ⟨y, -, left, right⟩ := (uniformIn G).exists_of_pr_lt (E := In) (F := fun y => ¬In (y⁻¹ * x))
    (by rw [Law.pr_not, same]; linarith [show 1 / 2 < (uniformIn G).pr In from most])
  have product := Submodule.mul_mem_mul left (not_not.1 right)
  rw [← permMatrix_mul, mul_inv_cancel_left, spanOf, Submodule.span_mul_span] at product
  refine Submodule.span_mono ?_ product
  rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hb
  exact ⟨g i * g j, Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, rfl⟩, permMatrix_mul ..⟩

/-- The number of elements that are drawn. -/
private def draws (n : ℕ) : ℕ := 3 * (2 * (n * n + 6) * (n * n + 1))

private theorem draws_enough (n : ℕ) : (draws n + 1 : ℝ) ^ (n * n) * (3 / 4) ^ draws n ≤ 1 / 2 ^ (3 * n) := by
  have base : (draws n + 1) * 2 ^ 3 ≤ 2 ^ (2 * (n * n + 6)) := by
    unfold draws
    generalize n * n = d
    calc _ ≤ 2 ^ 12 * (d + 1) ^ 2 := by nlinarith [Nat.zero_le d, Nat.zero_le (d * d)]
      _ ≤ 2 ^ 12 * (2 ^ d) ^ 2 := by gcongr; exact Nat.lt_two_pow_self
      _ = _ := by ring
  have count : (draws n + 1) ^ (n * n) * 2 ^ (3 * n) ≤ 2 ^ (2 * (n * n + 6) * (n * n + 1)) := by
    rw [pow_mul 2 3, pow_mul 2 _ (n * n + 1)]
    refine le_trans ?_ (Nat.pow_le_pow_left base _)
    rw [mul_pow]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega))
      (Nat.pow_le_pow_right (by omega) (Nat.le_succ_of_le (Nat.le_mul_self n)))
  have decay : (3 / 4 : ℝ) ^ draws n ≤ 1 / 2 ^ (2 * (n * n + 6) * (n * n + 1)) := by
    rw [draws, pow_mul, ← one_div_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  refine (mul_le_mul_of_nonneg_left decay (by positivity)).trans ?_
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast count

end Probability

variable {α : Type} {e : α → Tree} {n : α → ℕ} {G : ∀ a, Subgroup (Perm (Fin (n a)))}

@[ptime] theorem papprox_uniformIn (hn : PTime e n) (hG : PTime e G) : PApprox e fun a => uniformIn (G a) :=
  (PApprox.law (.perm hn) (by polytime)).congr fun a => uniformIn_eq_law (G a)

/-- **A spanning set of the group ring is found in polynomial time,** except with probability `2 ^ (-3 n)`. -/
theorem exists_spanning_sampler (hn : PTime e n) (hG : PTime e G) :
    ∃ μ : ∀ a, Law (Finset (Perm (Fin (n a)))), PApprox e μ ∧ ∀ a, ((μ a).pr fun Γ => ¬Spans Γ (G a)) ≤ 1 / 2 ^ (3 * n a) := by
  have hN : PTime e fun a => draws (n a) := by polytime
  refine ⟨fun a => ((uniformIn (G a)).iid (Fin (draws (n a)))).map fun g =>
    Finset.univ.image fun p : Fin _ × Fin _ => g p.1 * g p.2, by ptime, fun a => ?_⟩
  refine le_trans ?_ ((pr_not_spansMost (G a) _).trans (draws_enough (n a)))
  rw [Law.pr_map]
  refine Law.pr_mono_support _ fun g hg bad => ?_
  exact fun most => bad (most.spans _ fun i => (mem_support_uniformIn _).1 (Law.mem_support_pi.1 hg i))

end WorstCaseEquivalence
