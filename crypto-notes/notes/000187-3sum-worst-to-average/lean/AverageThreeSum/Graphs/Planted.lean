import AverageThreeSum.Graphs.Blocks
import AverageThreeSum.Graphs.Redraw
import AverageThreeSum.Method.Planted
import AverageThreeSum.Weakening
import MerklePuzzles.Graphs.CliqueHypergraph

/-!
# The forms of the random problem for graphs (Definition 7.1 and Remark 7.4)

A solver for any of the four search problems finds the planted clique. It then also finds a clique of a given weight,
since that weight can be subtracted from all the edges between two of the parts.
-/

noncomputable section
namespace AverageThreeSum
open MerklePuzzles Filter
open scoped BigOperators

variable {k n : ℕ} [two : Fact (2 ≤ k)] {Γ : Type} [AddCommGroup Γ]

/-- The weight `σ` on all the edges between one fixed pair of parts, and zero elsewhere. -/
def onOnePair (σ : Γ) (t : Pair k) (_ _ : Fin n) : Γ := if t = default then σ else 0

theorem cliqueWeight_onOnePair (σ : Γ) (j : Fin k → Fin n) : cliqueWeight Γ k n (onOnePair σ) j = σ := by
  simp [cliqueWeight, onOnePair]

theorem freeSums_cliqueWeight : FreeSums (cliqueWeight Γ k n) where
  add _ _ _ := Finset.sum_add_distrib
  one j σ := ⟨_, cliqueWeight_onOnePair σ j⟩
  two j j' other σ := by
    -- A clique has an edge outside any other clique. Put the weight `σ` there.
    obtain ⟨t, outside⟩ : ∃ t : Pair k, ¬ (j' t.val.1 = j t.val.1 ∧ j' t.val.2 = j t.val.2) := by
      obtain ⟨p, differs⟩ := Function.ne_iff.1 other.symm
      rcases p.val.eq_zero_or_pos with first | later
      · exact ⟨⟨(p, ⟨1, two.out⟩), first.trans_lt one_pos⟩, fun same => differs same.1⟩
      · exact ⟨⟨(⟨0, p.pos⟩, p), later⟩, fun same => differs same.2⟩
    refine ⟨fun t' u v => if t' = t then if u = j t.val.1 ∧ v = j t.val.2 then σ else 0 else 0, ?_, ?_⟩ <;>
      simp only [cliqueWeight, Finset.sum_ite_eq', Finset.mem_univ, outside, and_self, ite_true, ite_false]

/-- **Remark 7.4** holds because a uniform graph has `n ^ k / P` cliques of weight zero on average. -/
theorem other_distributions : OtherDistributions := fun k n P _ p parts large pos A => by
  have : Fact (2 ≤ k) := ⟨parts⟩
  have free : FreeSums (cliqueWeight (ZMod P) k n) := freeSums_cliqueWeight
  have sparse (c : ℕ) (positive : 0 < c) (le : c * n ^ k ≤ P) : density (Fin k → Fin n) (ZMod P) ≤ 1 / c := by
    rw [density, div_le_div_iff₀ (Nat.cast_pos.2 Nat.card_pos) (Nat.cast_pos.2 positive), one_mul, mul_comm,
      card_eq_count, natCard_eq_count]
    exact_mod_cast le
  have one := sparse 1 one_pos (by omega)
  refine ⟨fun finds => ?_, fun finds larger => ?_, fun finds => ?_⟩
  · refine free.recovery_of_search (le_of_eq ?_) pos finds
    simp [density]
  · exact le_of_eq_of_le (by push_cast; ring) (free.recovery_of_uniqueSearch (sparse 2 two_pos larger) pos finds)
  · exact le_of_eq_of_le (by norm_num) (free.recovery_of_plantedSearch one pos finds)

/-- The same in exponents, where the modulus may be slightly below `n ^ k`. -/
theorem IsCliqueProblem.findsPlanted {P : ℕ → ℕ} [∀ n, NeZero (P n)] {R : ℕ → Problem} {cost : Cost} {ϑ : ℝ}
    (problem : IsCliqueProblem k P R) (lower : Shared.ExponentAtLeast P k) (solver : HasWeakSolver cost R ϑ) :
    HasWeakSolver cost (fun n => AverageThreeSum.plantedRecovery (cliqueWeight (ZMod (P n)) k n)) ϑ := by
  have order (n : ℕ) : Nat.card (ZMod (P n)) = P n := natCard_eq_count _
  have free (n : ℕ) : FreeSums (cliqueWeight (ZMod (P n)) k n) := freeSums_cliqueWeight
  have few (n : ℕ) : Fintype.card (Fin k → Fin n) ≤ n ^ k := by simp
  have large : Shared.ExponentAtLeast (fun n => Nat.card (ZMod (P n))) k := by simpa only [order] using lower
  intro δ pos
  have better := (solver (δ / 3) (by linarith)).mono (show _ ≤ ϑ + δ by linarith)
  cases problem with
  | plantedRecovery => exact solver δ pos
  | search => exact better.recovery_of_search free few large (by linarith)
  | uniqueSearch sparse => exact better.recovery_of_uniqueSearch free (by simpa [order] using sparse) (by linarith)
  | plantedSearch => exact better.recovery_of_plantedSearch free few large (by linarith)

variable [NeZero n] [Finite Γ] (A : Weighted k (Fin n) Γ → Law (Option (Fin k → Fin n)))

/-- Subtract the target from the weights between one pair of parts, and list the clique that the solver finds. -/
def subtractingTarget (p : GraphTable k n Γ × Γ) : Law (Set (Fin k → ZMod n)) :=
  (A fun t u v => p.1 (t, u.val, v.val) - onOnePair p.2 t u v).map fun answer =>
    (fun j part => ((j part).val : ZMod n)) '' {j | answer = some j}

/-- If the target is the weight of a uniform clique, then the solver sees a planted instance. -/
theorem subtractingTarget_lists [Written Γ] : (plantedRecovery (cliqueWeight Γ k n)).success A ≤
    𝔼 j, listsTarget (positionOf (Hypergraph.clique k n)) (subtractingTarget A) j := by
  -- The solver numbers the vertices by `Fin n`, and a table by `ZMod n`.
  let vertex : Fin n ≃ ZMod n := .ofBijective (·.val) (funext (number_symm_zmod (q := n)) ▸ number.symm.bijective :)
  have uniform : (law fun (W : GraphTable k n Γ) t u v => W (t, vertex u, vertex v)) = unif _ :=
    law_bijective (Function.bijective_iff_has_inverse.2 ⟨fun w e => w e.1 (vertex.symm e.2.1) (vertex.symm e.2.2),
      fun _ => by simp only [Equiv.apply_symm_apply], fun _ => by simp only [Equiv.symm_apply_apply]⟩)
  dsimp only
  rw [expect_eq_ex, expect_eq_ex, ← ex_unif_comp (law_pi_unif fun _ : Fin k => law_bijective vertex.bijective)]
  refine Law.ex_mono _ fun j => ?_
  rw [← freeSums_cliqueWeight.law_sub j onOnePair (cliqueWeight_onOnePair · j), Law.pr_bind, ex_law,
    ← ex_unif_comp uniform]
  exact Law.ex_mono _ fun W =>
    Law.pr_mono (A _) (E' := fun answer => _ ∈ _ '' {j | answer = some j}) fun _ found => ⟨j, found, rfl⟩

end AverageThreeSum
