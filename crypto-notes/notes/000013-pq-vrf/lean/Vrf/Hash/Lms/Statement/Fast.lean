import Common.Prog
/-! # `each` for programs that run

No claim reads this file. Compiled, `Fin.cons` nested n times takes 2^n steps, which is too slow for 34 chains. The theorem lets the
compiler use an equal function in lean/run/LmsVectors.lean. -/
namespace Vrf.Hash.Lms
universe u
def fast {β : Type} {M : Type → Type u} [Monad M] : (n : ℕ) → (Fin n → M β) → M (Fin n → β)
  | 0, _ => pure Fin.elim0
  | n + 1, f => do let a ← f 0; let v ← fast n fun i => f i.succ; pure fun i => if h : i = 0 then a else v (i.pred h)
@[csimp] theorem each_eq : @Common.each = @fast := by
  funext β M _ n f
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Common.each, fast, ih]
    congr; funext a; congr; funext v; congr; funext i
    cases i using Fin.cases <;> simp
end Vrf.Hash.Lms
