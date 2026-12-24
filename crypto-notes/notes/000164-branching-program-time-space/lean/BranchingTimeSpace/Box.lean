import BranchingTimeSpace.Statements
import Shared.Probability.Basic
import Shared.Probability.Concentration.Jensen

/-!
# The inequality of Babai, Nisan and Szegedy (Lemma 3.2)

We prove it for any number `k` of parties, by induction. One use of Cauchy–Schwarz removes the function that ignores the
first variable, and replaces each other function by the product of its values at two copies of that variable.
-/

noncomputable section

namespace BranchingTimeSpace

open Finset

variable {Ω : Type} {k : ℕ}

/-- The mean of the product of `F` over the `2ᵏ` corners of a random box. -/
def boxMean (μ : Fin k → Law Ω) (F : (Fin k → Ω) → ℝ) : ℝ :=
  (Law.pi fun j => (μ j).iid Bit).ex fun u => ∏ ω : Fin k → Bit, F fun j => u j (ω j)

/-- The product of the values of `F` at the two copies `c 0` and `c 1` of its first variable. -/
def doubled (c : Bit → Ω) (F : (Fin (k + 1) → Ω) → ℝ) (v : Fin k → Ω) : ℝ := ∏ b, F (Fin.cons (c b) v)

theorem boxMean_succ (μ : Fin (k + 1) → Law Ω) (F : (Fin (k + 1) → Ω) → ℝ) :
    boxMean μ F = ((μ 0).iid Bit).ex fun c => boxMean (fun j => μ j.succ) (doubled c F) := by
  rw [boxMean, Law.pi_finCons, Law.ex_bind]
  refine Law.ex_congr _ fun c => (Law.ex_map ..).trans (Law.ex_congr _ fun u => ?_)
  rw [← (Fin.consEquiv fun _ => Bit).prod_comp, Fintype.prod_prod_type, prod_comm]
  refine prod_congr rfl fun ω _ => prod_congr rfl fun b _ => congrArg F (funext fun j => ?_)
  cases j using Fin.cases <;> simp [Fin.consEquiv_apply]

/-- One step of Cauchy–Schwarz. -/
theorem sq_ex_le_ex_doubled (μ : Fin (k + 1) → Law Ω) (G : (Fin (k + 1) → Ω) → ℝ) {ψ : (Fin (k + 1) → Ω) → ℝ}
    (bounded : ∀ u, |ψ u| ≤ 1) (ignores : DependsOn ψ {0}ᶜ) :
    ((Law.pi μ).ex fun u => ψ u * G u) ^ 2 ≤
      ((μ 0).iid Bit).ex fun c => (Law.pi fun j : Fin k => μ j.succ).ex (doubled c G) := by
  obtain ⟨a₀⟩ := (μ 0).nonempty
  have const (a v) : ψ (Fin.cons a v) = ψ (Fin.cons a₀ v) := ignores fun j => by cases j using Fin.cases <;> simp
  rw [Law.pi_finCons]
  generalize (Law.pi fun j : Fin k => μ j.succ) = ν
  calc ((μ 0).ex fun a => ν.ex fun v => ψ (Fin.cons a v) * G (Fin.cons a v)) ^ 2
      = (ν.ex fun v => ψ (Fin.cons a₀ v) * (μ 0).ex fun a => G (Fin.cons a v)) ^ 2 := by
        rw [Law.ex_comm]
        congr 1
        exact ν.ex_congr fun v => by rw [← Law.ex_const_mul]; exact Law.ex_congr _ fun a => by rw [const a]
    _ ≤ ν.ex fun v => ((μ 0).ex fun a => G (Fin.cons a v)) ^ 2 := by
        refine (ν.ex_sq_le _).trans (ν.ex_mono fun v => ?_)
        rw [mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _) ((sq_le_one_iff_abs_le_one _).2 (bounded _))
    _ = ν.ex fun v => ((μ 0).iid Bit).ex fun c => doubled c G v := ν.ex_congr fun v => by
        simp only [doubled]
        rw [Law.ex_pi_prod (fun _ : Bit => μ 0) fun _ a => G (Fin.cons a v), prod_const, card_univ, ZMod.card]
    _ = _ := Law.ex_comm ..

/-- If each of `k` bounded checks ignores one variable, then their product correlates little with any `F` of small box mean. -/
theorem pow_ex_le_boxMean (μ : Fin k → Law Ω) (F : (Fin k → Ω) → ℝ) (φ : Fin k → (Fin k → Ω) → ℝ)
    (bounded : ∀ j u, |φ j u| ≤ 1) (ignores : ∀ j, DependsOn (φ j) {j}ᶜ) :
    ((Law.pi μ).ex fun u => F u * ∏ j, φ j u) ^ 2 ^ k ≤ boxMean μ F := by
  induction k with
  | zero =>
    have : F = fun _ => F Fin.elim0 := funext fun u => congrArg F (Subsingleton.elim ..)
    rw [this]
    simp [boxMean]
  | succ k ih =>
    let X (c : Bit → Ω) := (Law.pi fun j : Fin k => μ j.succ).ex fun v => doubled c F v * ∏ j : Fin k, doubled c (φ j.succ) v
    have first : ((Law.pi μ).ex fun u => F u * ∏ j, φ j u) ^ 2 ≤ ((μ 0).iid Bit).ex X := by
      have := sq_ex_le_ex_doubled μ (fun u => F u * ∏ j : Fin k, φ j.succ u) (bounded 0) (ignores 0)
      simp only [Fin.prod_univ_succ, mul_left_comm (F _)]
      refine this.trans_eq (Law.ex_congr _ fun c => Law.ex_congr _ fun v => ?_)
      rw [doubled, prod_mul_distrib, prod_comm]
      rfl
    have rest (c) : X c ^ 2 ^ k ≤ boxMean (fun j => μ j.succ) (doubled c F) := by
      refine ih _ _ _ (fun j v => ?_) fun j v w agree => ?_
      · rw [doubled, abs_prod]
        exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun _ _ => bounded ..
      · exact prod_congr rfl fun b _ => ignores j.succ (Fin.cases (fun _ => rfl) fun i ne => agree i (by simpa using ne))
    have jensen : ((μ 0).iid Bit).ex X ^ 2 ^ k ≤ ((μ 0).iid Bit).ex fun c => X c ^ 2 ^ k := by
      obtain rfl | pos := eq_or_ne k 0
      · simp
      · exact Law.jensen_even_pow _ X (Nat.even_pow.2 ⟨even_two, pos⟩)
    rw [pow_succ', pow_mul, boxMean_succ]
    exact (pow_le_pow_left₀ (sq_nonneg _) first _).trans (jensen.trans (Law.ex_mono _ rest))

theorem boxInequality : BoxInequality := fun _ μ F φ bounded ignores =>
  (Even.pow_abs (by decide) _).trans_le (pow_ex_le_boxMean μ F φ bounded ignores)

end BranchingTimeSpace
