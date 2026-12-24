import Vrf.Hash.Proof.Cost
import Vrf.Hash.Proof.Paths
/-! The loop each, between monads, in calls and at a fixed hash. -/
namespace Vrf.Hash
open Common
variable {M : Type → Type _} {M' : Type → Type _} [Monad M] [Monad M'] {α : Type}
theorem Sim.each (S : Sim M M') {n : ℕ} {f : Fin n → M α} {f' : Fin n → M' α} (h : ∀ i, S.rel (f i) (f' i)) :
    S.rel (each n f) (each n f') := by
  induction n with
  | zero => exact S.pure _
  | succ n ih => exact S.bind (h 0) fun _ => S.bind (ih fun i => h i.succ) fun _ => S.pure _
theorem Cost.each (C : Cost M) {n a : ℕ} {f : Fin n → M α} (h : ∀ i, C.le (f i) a) : C.le (each n f) (n * a) := by
  induction n with
  | zero => exact C.mono (C.pure _) (by simp)
  | succ n ih => exact C.mono (C.bind (h 0) fun _ => C.bind_pure (ih fun i => h i.succ)) (by rw [Nat.succ_mul]; omega)
theorem each_id {n : ℕ} (f : Fin n → α) : each (M := Id) n f = f := by
  induction n with
  | zero => exact funext fun i => i.elim0
  | succ n ih => show Fin.cons (f 0) (each (M := Id) n fun i => f i.succ) = f; rw [ih]; exact Fin.cons_self_tail f
end Vrf.Hash
