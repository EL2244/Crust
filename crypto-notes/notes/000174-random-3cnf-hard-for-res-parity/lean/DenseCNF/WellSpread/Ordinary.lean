import DenseCNF.Matroids.SwapRounding
import Shared.ProofSystems.Expansion.Basic
/-!
# Ordinary clauses (Section 10.1)

Each clause is satisfied by a variable of its own, and a random set of the other variables is set by coins. The paper
rounds in the matroid of the matched variables. We round in its dual, whose independent sets can be left unmatched.
-/
noncomputable section
namespace DenseCNF.WellSpread
open Finset ProofSystems
variable {V ι : Type} [DecidableEq V] [DecidableEq ι] [Fintype ι] {N : ι → Finset V} {D : Finset V}

/-- The number of variables of `D` that a matching of each `i` into `N i` can leave out. -/
def spare (N : ι → Finset V) (D : Finset V) : ℕ := univ.inf' univ_nonempty fun R : Finset ι => #(D ∪ R.biUnion N) - #R

variable (hall : ∀ R : Finset ι, #R ≤ #(R.biUnion N))
include hall

theorem spare_add_le (D : Finset V) (R : Finset ι) : spare N D + #R ≤ #(D ∪ R.biUnion N) :=
  Nat.add_le_of_le_sub ((hall R).trans (card_le_card subset_union_right)) (inf'_le _ (mem_univ R))

theorem exists_spare_add_eq (D : Finset V) : ∃ R : Finset ι, spare N D + #R = #(D ∪ R.biUnion N) :=
  have ⟨R, _, h⟩ := exists_mem_eq_inf' univ_nonempty fun R : Finset ι => #(D ∪ R.biUnion N) - #R
  ⟨R, by rw [spare, h, Nat.sub_add_cancel ((hall R).trans (card_le_card subset_union_right))]⟩

theorem isRank_spare : IsRank (spare N) where
  empty := by simpa using spare_add_le hall ∅ ∅
  mono A B h := by
    obtain ⟨R, hR⟩ := exists_spare_add_eq hall B
    have := spare_add_le hall A R
    have := card_le_card (union_subset_union_left (t := R.biUnion N) h)
    omega
  submodular A B := by
    obtain ⟨R, hR⟩ := exists_spare_add_eq hall A
    obtain ⟨S, hS⟩ := exists_spare_add_eq hall B
    have union := spare_add_le hall (A ∪ B) (R ∪ S)
    have inter := (spare_add_le hall (A ∩ B) (R ∩ S)).trans
      (card_le_card (t := (A ∪ R.biUnion N) ∩ (B ∪ S.biUnion N)) fun v => by
        simp only [mem_union, mem_inter, mem_biUnion]; grind)
    rw [union_biUnion, union_union_union_comm] at union
    have := card_union_add_card_inter (A ∪ R.biUnion N) (B ∪ S.biUnion N)
    have := card_union_add_card_inter R S
    omega

/-- An independent set is avoided by some matching. -/
theorem exists_matching (independent : #D ≤ spare N D) : ∃ f : ι → V, f.Injective ∧ ∀ i, f i ∈ N i \ D := by
  refine (all_card_le_biUnion_card_iff_exists_injective _).1 fun R => ?_
  have := spare_add_le hall D R
  rw [union_comm, ← card_sdiff_add_card] at this
  exact le_trans (by omega) (card_le_card (s := R.biUnion N \ D) fun v => by simp only [mem_sdiff, mem_biUnion]; grind)

omit hall

/-- **Lemma 9.2.** If any `j` clauses contain at least `(1 + a) j` variables, then some random solution lies in each
subcube of codimension `d` with probability at most `exp(-a d / 3)`. -/
theorem exists_spread_assignment [Fintype V] (C : ι → Clause V) {a : ℝ} (ha : 0 < a) (ha2 : a ≤ 1 / 2)
    (expands : ∀ R : Finset ι, (1 + a) * #R ≤ #(R.biUnion fun i => (C i).vars)) :
    ∃ ν : Law (V → Bool), (∀ x ∈ ν.support, ∀ i, (C i).Holds x) ∧
      ∀ (J : Finset V) (guess : V → Bool), ν.pr (fun x => ∀ v ∈ J, x v = guess v) ≤ Real.exp (-(a / 3 * #J)) := by
  have hall (R : Finset ι) : #R ≤ #(R.biUnion fun i => (C i).vars) :=
    Nat.cast_le.1 ((le_mul_of_one_le_left (#R).cast_nonneg (by linarith)).trans (expands R))
  -- Every variable can be left to a coin with probability `2 a / 3 ≤ a / (1 + a)`.
  have feasible : Polytope.Feasible (spare fun i => (C i).vars) fun _ => 2 * a / 3 := by
    refine ⟨fun _ => by positivity, fun D => ?_⟩
    obtain ⟨R, hR⟩ := exists_spare_add_eq hall D
    have sum : (spare (fun i => (C i).vars) D + #R : ℝ) = #(D ∪ R.biUnion fun i => (C i).vars) := mod_cast hR
    have clauses := (expands R).trans (Nat.cast_le.2 (card_le_card (subset_union_right (s₁ := D))))
    have coins : (#D : ℝ) ≤ #(D ∪ R.biUnion fun i => (C i).vars) := Nat.cast_le.2 (card_le_card subset_union_left)
    rw [sum_const, nsmul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left coins ha.le, (#R).cast_nonneg (α := ℝ),
      (spare (fun i => (C i).vars) D).cast_nonneg (α := ℝ)]
  obtain ⟨ν, independent, negative⟩ :=
    feasible.round (isRank_spare hall) fun v => by simpa using spare_add_le hall {v} ∅
  have settle (D) (hD : D ∈ ν.support) : ∃ z : V → Bool, ∀ x : V → Bool, (∀ v ∉ D, x v = z v) → ∀ i, (C i).Holds x := by
    obtain ⟨f, injective, mem⟩ := exists_matching hall (independent D hD)
    choose b hb using fun i => Clause.mem_vars.1 (mem_sdiff.1 (mem i)).1
    exact ⟨f.extend b default, fun x hx i =>
      ⟨_, hb i, (hx _ (mem_sdiff.1 (mem i)).2).trans (injective.extend_apply ..)⟩⟩
  choose! z satisfies using settle
  let cell (D : Finset V) (v : V) : Law Bool := if v ∈ D then unif Bool else .pure (z D v)
  refine ⟨ν.bind fun D => .pi (cell D), fun x hx => ?_, fun J guess => ?_⟩
  · obtain ⟨D, hD, hx⟩ := Law.mem_support_bind.1 hx
    exact satisfies D hD x fun v hv => by simpa [cell, hv] using Law.mem_support_pi.1 hx v
  have coins (D : Finset V) :
      (Law.pi (cell D)).pr (fun x => ∀ v ∈ J, x v = guess v) ≤ ∏ v ∈ D, (1 - if v ∈ J then 1 / 2 else 0) := by
    let right (v : V) (b : Bool) : ℝ := if v ∈ J → b = guess v then 1 else 0
    rw [Law.pr_eq, Law.ex_congr _ (ψ := fun x => ∏ v, right v (x v)) fun x => by simp [right, prod_boole],
      Law.ex_pi_prod, ← univ_inter D, ← prod_ite_mem]
    refine prod_le_prod₀ (fun v _ => Law.ex_nonneg _ _ fun b => by unfold right; positivity) fun v _ => ?_
    by_cases hD : v ∈ D <;> by_cases hJ : v ∈ J <;> cases h : guess v <;> cases h' : z D v <;>
      norm_num [cell, right, hD, hJ, h, h', ex_unif_bool]
  calc _ ≤ ν.ex fun D => ∏ v ∈ D, (1 - if v ∈ J then 1 / 2 else 0) := ν.ex_mono coins
    _ ≤ ∏ v, (1 - (if v ∈ J then 1 / 2 else 0) * (2 * a / 3)) := negative _ fun v => by split_ifs <;> norm_num
    _ = (1 - a / 3) ^ #J := by
        rw [← prod_const, ← univ_inter J, ← prod_ite_mem, univ_inter]
        exact prod_congr rfl fun v _ => by split_ifs <;> ring
    _ ≤ Real.exp (-(a / 3)) ^ #J := pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-(a / 3))]) _
    _ = _ := by rw [← Real.exp_nat_mul, mul_neg, mul_comm]

end DenseCNF.WellSpread
