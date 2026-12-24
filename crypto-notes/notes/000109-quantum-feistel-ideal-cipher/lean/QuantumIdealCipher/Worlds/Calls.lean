import QuantumIdealCipher.Oracles.Soundness

/-! # Calls whose queries the compressed oracle answers

The memory of a world consists of its own registers and the table of its oracle. `Serves` is the relation `Compresses`
for registers that are grouped in this way, and this file carries its rules over. -/

noncomputable section
namespace QuantumIdealCipher
open Matrix Shared.Quantum Compressed
open scoped Kronecker
variable {σ : Shape} {s n t : ℕ} {Q Q' M M' W : Type} (e : M × Memory σ s n ≃ M')

/-- Regroups a query register, the world's own memory and the memory of the compressed oracle. -/
abbrev regroup (Q : Type) : (Q × M) × Memory σ s n ≃ Q × M' := (Equiv.prodAssoc _ _ _).trans (.prodCongr (.refl Q) e)

variable [Fintype Q] [DecidableEq Q] [Fintype Q'] [DecidableEq Q'] [Fintype M] [DecidableEq M] [Fintype W]
  [DecidableEq W]

/-- The call `T` is the call `U` with its `t` queries answered by the compressed oracle. -/
def Serves (t : ℕ) (U : Oracle σ (Word n) → Op (Q × M)) (T : Op (Q × M')) : Prop :=
  Compresses t U (T.submatrix (regroup e Q) (regroup e Q))

namespace Serves
variable {e} {U : Oracle σ (Word n) → Op (Q × M)} {T : Op (Q × M')}

/-- A step of the distinguisher. -/
theorem const [DecidableEq M'] {V : Op Q} (hV : IsUnitary V) (t : ℕ) : Serves e t (fun _ => V ⊗ₖ 1) (V ⊗ₖ 1) := by
  have regrouped : (V ⊗ₖ (1 : Op M')).submatrix (regroup e Q) (regroup e Q) = V ⊗ₖ 1 ⊗ₖ 1 := by
    ext a b
    by_cases same : a.2 = b.2 <;> simp [Matrix.one_apply, same]
  rw [Serves, regrouped]
  exact .const (hV.kronecker isUnitary_one) t

variable [Fintype M']

/-- Two interfaces. -/
theorem either {U' : Oracle σ (Word n) → Op (Q' × M)} {T' : Op (Q' × M')} (h : Serves e t U T) (h' : Serves e t U' T') :
    Serves e t (fun O => eitherCall (U O) (U' O)) (eitherCall T T') :=
  Compresses.either (Equiv.sumProdDistrib Q Q' M).symm h h'
    (fun O => (ActsOn.first (U O) (U' O) :))
    (fun O => (ActsOn.second (U O) (U' O) :))
    (.of_submatrix ((ActsOn.first T T').trans (.submatrix T (regroup e Q)) :))
    (.of_submatrix ((ActsOn.second T T').trans (.submatrix T' (regroup e Q')) :))

/-- A call beside the distinguisher's workspace. -/
theorem onOuter (h : Serves e t U T) : Serves e t (fun O => onOuter (W := W) (U O)) (onOuter T) :=
  let workFirst : W × Q × M ≃ (Q × W) × M :=
    ⟨fun p => ((p.2.1, p.1), p.2.2), fun p => (p.1.2, p.1.1, p.2), fun _ => rfl, fun _ => rfl⟩
  Compresses.controlled workFirst (fun _ => h)
    (fun w O => (ActsOn.onOuter (U O) w :))
    fun w => .of_submatrix ((ActsOn.onOuter T w).trans (.submatrix T (regroup e Q)) :)

theorem mul {t' : ℕ} {U' : Oracle σ (Word n) → Op (Q × M)} {T' : Op (Q × M')} (h' : Serves e t' U' T')
    (h : Serves e t U T) : Serves e (t' + t) (fun O => U' O * U O) (T' * T) := by
  rw [Serves, ← submatrix_mul_equiv _ _ _ (regroup e Q)]
  exact Compresses.mul h' h

theorem evolve [DecidableEq M'] {U : ℕ → Oracle σ (Word n) → Op (Q × M)} {T : ℕ → Op (Q × M')} {q : ℕ}
    (h : ∀ j < q, Serves e t (U j) (T j)) : Serves e (q * t) (fun O => evolve (U · O) q) (evolve T q) := by
  induction q with
  | zero => simpa only [one_kronecker_one, evolve_zero] using const (e := e) (isUnitary_one (ι := Q)) (0 * t)
  | succ q ih =>
    rw [Nat.succ_mul, add_comm (q * t)]
    exact (h q q.lt_succ_self).mul (ih fun j lt => h j (Nat.lt_succ_of_lt lt))

/-- Soundness, for an event on the register `Q`. -/
theorem sound (h : Serves e t U T) (room : 2 * t ≤ s) {ψ : Ket Q} {start : Ket M} (hψ : IsState ψ)
    (hstart : IsState start) (E : Q → Prop) :
    |(unif (Oracle σ (Word n))).ex (fun O => outcomeProb (U O *ᵥ tensor ψ start) (E ·.1)) -
      outcomeProb (T *ᵥ tensor ψ (tensor start (emptyTable σ s n) ∘ e.symm)) (E ·.1)| ≤ s * queryError σ s n := by
  have regrouped : (T *ᵥ tensor ψ (tensor start (emptyTable σ s n) ∘ e.symm)) ∘ regroup e Q =
      T.submatrix (regroup e Q) (regroup e Q) *ᵥ tensor (tensor ψ start) (emptyTable σ s n) := by
    funext p
    refine (ActsOn.submatrix T _ _ p).trans (congrFun (congrArg _ (funext fun p => ?_)) p)
    simp [mul_assoc]
  rw [← outcomeProb_comp_equiv (T *ᵥ _) _ (regroup e Q), regrouped]
  exact (Compresses.sound h room (hψ.tensor hstart) (E ·.1)).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast room) queryError_nonneg)

end Serves
end QuantumIdealCipher
