import Foundations.Prob.Indist
import Foundations.Prob.Triangular

/-! For independent coordinates, the statistical distances add. -/

noncomputable section

namespace Pke

theorem Close.pi {ι : Type} [Fintype ι] {K K' A : ι → Type} [∀ i, Finite (K i)] [∀ i, Nonempty (K i)]
    [∀ i, Finite (K' i)] [∀ i, Nonempty (K' i)] {X : ∀ i, K i → A i} {Y : ∀ i, K' i → A i} {e : ι → ℝ}
    (h : ∀ i, Close (e i) (law (X i)) (law (Y i))) :
    Close (∑ i, e i) (law fun (k : ∀ i, K i) i => X i (k i)) (law fun (k : ∀ i, K' i) i => Y i (k i)) := by
  classical
  exact fun E => abs_ex_triangular_sub_le (fun _ => 0) (P := fun k i => X i (k i)) _ (fun i k k' h _ => by simp [h])
    fun i k w => by simpa only [Function.update_self, Law.pr] using h i fun a => E (Function.update w i a)

end Pke
