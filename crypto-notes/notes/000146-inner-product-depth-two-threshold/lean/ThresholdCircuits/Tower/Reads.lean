import ThresholdCircuits.Formulas.Program
import Shared.Probability.Triangular

/-!
# Three ways to use a random memory

A cell can be pinned to a value. A row of cells can hold the states along a path of a program. And an address can depend
on the values read before.
-/

noncomputable section

namespace ThresholdCircuits

open Finset

variable {Addr Val I : Type}

/-- If each address is determined by the values read before it, then exactly one guess of the addresses is right. -/
theorem sum_adaptive [Fintype Addr] [DecidableEq Addr] {k : ℕ} (addr : (Fin k → Val) → Fin k → Addr)
    (earlier : ∀ i, DependsOn (addr · i) (Set.Iio i)) (z : Addr → Val) (c : Fin k → Val)
    (hc : ∀ i, z (addr c i) = c i) (Ψ : (Fin k → Val) → ℤ) :
    ∑ a : Fin k → Addr, ((if ∀ i, a i = addr (fun j => z (a j)) i then Ψ fun j => z (a j) else 0 : ℤ) : ℝ) = Ψ c := by
  rw [Fintype.sum_eq_single (addr c)]
  · simp [hc]
  · intro a ne
    rw [ite_eq_right fun h => ne (funext fun ⟨i, hi⟩ => ?_), Int.cast_zero]
    induction i using Nat.strong_induction_on with | _ i ih
    exact (h _).trans (earlier _ fun j hj => (congrArg z (ih j hj j.2)).trans (hc j))

variable [Fintype Val] [DecidableEq Val] [Nonempty Val]

/-- The factor that pins the content `a` of a cell to `c`. Its mean is 1. -/
def pin (c a : Val) : ℤ := if a = c then Fintype.card Val else 0

/-- Averaging with the pinning factors sets the cells to the pinned values. -/
theorem ex_pin [Fintype I] (c : I → Val) (Ψ : (I → Val) → ℝ) :
    (unif (I → Val)).ex (fun y => (∏ i, (pin (c i) (y i) : ℝ)) * Ψ y) = Ψ c := by
  classical
  simp [ex_unif, pin, Fintype.prod_ite_zero, ← funext_iff]

/-- A row of random cells sums over the paths of a branching program with the transition matrices `A t`. -/
theorem ex_path (A : ℕ → Val → Val → ℝ) (φ : ℕ → Val → ℝ) {M : ℕ}
    (step : ∀ t < M, ∀ q, φ (t + 1) q = ∑ q', A t q q' * φ t q') (start : Val) :
    (unif (Fin (M + 1) → Val)).ex (fun p =>
      pin start (p (.last M)) * (∏ t : Fin M, Fintype.card Val * A t (p t.succ) (p t.castSucc)) * φ 0 (p 0)) =
      φ M start := by
  suffices ∀ G : Val → ℝ,
      ∑ p : Fin (M + 1) → Val, G (p (.last M)) * (∏ t : Fin M, A t (p t.succ) (p t.castSucc)) * φ 0 (p 0) =
        ∑ q, G q * φ M q by
    have := this fun q => pin start q * (Fintype.card Val : ℝ) ^ M
    simp only [ex_unif, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← mul_assoc, this]
    simp [pin, pow_succ']
  induction M with intro G
  | zero => exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) Val) _ _ fun p => by simp
  | succ M ih =>
    rw [← (Fin.snocEquiv fun _ => Val).sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun q _ => ?_
    rw [step M M.lt_succ_self, ← ih fun t ht => step t (by omega), mul_sum]
    refine sum_congr rfl fun p _ => ?_
    have e : (Fin.snocEquiv fun _ => Val) (q, p) = Fin.snoc (α := fun _ => Val) p q := rfl
    have zero : Fin.snoc (α := fun _ => Val) p q 0 = p 0 := Fin.snoc_castSucc (α := fun _ => Val) q p 0
    simp only [e, zero, Fin.prod_univ_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last,
      Fin.val_castSucc, Fin.val_last]
    ring

end ThresholdCircuits
