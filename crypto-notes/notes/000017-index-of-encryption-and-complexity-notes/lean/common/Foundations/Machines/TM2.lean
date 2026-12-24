import Mathlib

/-! The total step function `next` of a Turing machine with stacks. -/

noncomputable section

namespace Crypto.Complexity

open Turing TM2

attribute [instance] FinTM2.ΛFin FinTM2.σFin FinTM2.Γk₀Fin

section
variable {K : Type} {Γ : K → Type} {Λ σ : Type} [DecidableEq K] (M : Λ → Stmt Γ Λ σ)

/-- The step function made total: a halted configuration is mapped to itself. -/
def next (c : Cfg Γ Λ σ) : Cfg Γ Λ σ := (step M c).getD c

theorem next_of_halted (c : Cfg Γ Λ σ) (h : c.l = none) : next M c = c := by
  obtain ⟨l, v, S⟩ := c
  subst h
  rfl

theorem iterate_next_of_halted (c : Cfg Γ Λ σ) (h : c.l = none) (n : ℕ) : (next M)^[n] c = c := by
  induction n with
  | zero => rfl
  | succ n ih => exact (congrArg _ (next_of_halted M c h)).trans ih

theorem iterate_bind_none (n : ℕ) : (flip bind (step M))^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem iterate_next_of_bind {c c' : Cfg Γ Λ σ} {n T : ℕ} (h : (flip bind (step M))^[n] (some c) = some c')
    (halted : c'.l = none) (le : n ≤ T) : (next M)^[T] c = c' := by
  induction n generalizing c T with
  | zero => cases h; exact iterate_next_of_halted M _ halted T
  | succ n ih =>
    obtain ⟨_ | l, v, S⟩ := c
    · exact nomatch (iterate_bind_none M n).symm.trans h
    · cases T with
      | zero => omega
      | succ T => exact ih (c := stepAux (M l) v S) (T := T) h (by omega)
end

theorem iterate_next_eq_haltList (tm : FinTM2) {l : List (tm.Γ tm.k₀)} {l' : List (tm.Γ tm.k₁)} {m T : ℕ}
    (h : TM2OutputsInTime tm l (some l') m) (le : m ≤ T) : (next tm.m)^[T] (initList tm l) = haltList tm l' :=
  iterate_next_of_bind tm.m h.evals_in_steps rfl (Nat.le_trans h.steps_le_m le)

/-- The time bound may be increased. -/
def outputsInTime_mono {tm : FinTM2} {l : List (tm.Γ tm.k₀)} {l' : Option (List (tm.Γ tm.k₁))} {m T : ℕ}
    (h : TM2OutputsInTime tm l l' m) (le : m ≤ T) : TM2OutputsInTime tm l l' T :=
  ⟨h.toEvalsTo, Nat.le_trans h.steps_le_m le⟩

end Crypto.Complexity
