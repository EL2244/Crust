import ShannonKEM.GeneralForm.OracleCircuits
import ShannonKEM.Background.UniformVectors
/-! The number of successes in independent trials of equal probability has a binomial distribution
(`each`). -/
noncomputable section
namespace ShannonKEM
open Classical Counting
variable {Ξ : Type} {n : ℕ}
variable [Finite Ξ] [Nonempty Ξ]
theorem tot_le : ∀ {n : ℕ} {a b c d : Fin n → ℕ}, (∀ i, a i + b i ≤ c i + d i) → (∑ i, a i) + ∑ i, b i ≤ (∑ i, c i) + ∑ i, d i := fun h => by
  simpa only [← Finset.sum_add_distrib] using Finset.sum_le_sum fun i _ => h i
/-- The events may differ from trial to trial. If each has probability `p`, the number that occur
has the distribution Bin(n, p). -/
theorem each {p : ℚ} : ∀ {n : ℕ} (A : Fin n → Ξ → Prop) (φ : ℕ → ℚ), (∀ j, Pr (A j) = p) →
    (avg fun G : Fin n → Ξ => φ (cn fun j => A j (G j))) = Bn p (1 - p) n φ
  | 0, _, _, _ => by rw [avg_nil _ Fin.elim0, cn_nil]; rfl
  | n + 1, A, φ, h => by
    rw [avg_cons, avg_comm, Bn, ← each (fun j : Fin n => A j.succ) _ fun _ => h _, ← each (fun j : Fin n => A j.succ) _ fun _ => h _, ← h 0, ← avg_ite]
    refine avg_congr fun x => ?_
    split <;> rename_i q <;> refine avg_congr fun G => ?_
    · rw [cn_succ, ite_eq_left (show A 0 (Matrix.vecCons x G 0) from q)]; rfl
    · rw [cn_succ, ite_eq_right (show ¬ A 0 (Matrix.vecCons x G 0) from q)]; rfl
end ShannonKEM
