import Shared.Complexity.Definitions.Diophantine

/-! # Diophantine conditions: a tactic for Mathlib's closure properties, and polynomials in finitely many variables -/

namespace Complexity

open Dioph MvPolynomial

namespace Diophantine

variable {α β : Type} {P Q : (α → ℕ) → Prop}

theorem dioph_and (hP : Dioph {v | P v}) (hQ : Dioph {v | Q v}) : Dioph {v | P v ∧ Q v} := hP.inter hQ

theorem dioph_or (hP : Dioph {v | P v}) (hQ : Dioph {v | Q v}) : Dioph {v | P v ∨ Q v} := hP.union hQ

theorem dioph_exists {R : (α → ℕ) → ℕ → Prop} (h : Dioph {v : Option α → ℕ | R (fun i => v (some i)) (v none)}) :
    Dioph {v | ∃ n, R v n} := ex1_dioph h

theorem diophFn_const (c : ℕ) : DiophFn fun _ : α → ℕ => c := const_dioph c

theorem diophFn_rename {f : (α → ℕ) → ℕ} (h : DiophFn f) (σ : α → β) : DiophFn fun v => f fun i => v (σ i) :=
  reindex_diophFn σ h

/-- Proves `Dioph {v | …}` from the shape of the condition, by the given rules and Mathlib's. Among Mathlib's is
Matiyasevich's theorem that powers are Diophantine. -/
scoped macro "diophantine" "[" rs:term,* "]" : tactic =>
  `(tactic| repeat' with_reducible first
    | assumption | exact diophFn_const _ | exact proj_dioph _
    $[| apply $rs:term]*
    | refine dioph_and ?_ ?_ | refine dioph_or ?_ ?_ | refine dioph_exists ?_
    | refine eq_dioph ?_ ?_ | refine lt_dioph ?_ ?_ | refine le_dioph ?_ ?_
    | refine add_dioph ?_ ?_ | refine mul_dioph ?_ ?_ | refine pow_dioph ?_ ?_
    | refine sub_dioph ?_ ?_ | refine div_dioph ?_ ?_ | refine mod_dioph ?_ ?_)

/-- The polynomial functions by which Mathlib defines `Dioph` are those of the polynomials with integer coefficients. -/
theorem isPoly_iff {f : (α → ℕ) → ℤ} : IsPoly f ↔ ∃ p : MvPolynomial α ℤ, f = fun v => eval (fun i => (v i : ℤ)) p := by
  constructor
  · intro h
    induction h with
    | proj i => exact ⟨X i, by simp⟩
    | const c => exact ⟨C c, by simp⟩
    | sub _ _ a b =>
      obtain ⟨⟨p, rfl⟩, q, rfl⟩ := And.intro a b
      exact ⟨p - q, by simp⟩
    | mul _ _ a b =>
      obtain ⟨⟨p, rfl⟩, q, rfl⟩ := And.intro a b
      exact ⟨p * q, by simp⟩
  · rintro ⟨p, rfl⟩
    induction p using MvPolynomial.induction_on with
    | C c => simpa using IsPoly.const c
    | add p q a b => simpa [Pi.add_def] using a.add b
    | mul_X p i a => simpa using a.mul (.proj i)

end Diophantine

/-- A Diophantine set consists of the first coordinates of the zeros of a polynomial in finitely many variables. -/
theorem isDiophantine_iff {A : Set ℕ} : IsDiophantine A ↔ ∃ (d : ℕ) (p : MvPolynomial (Fin (d + 1)) ℤ),
    ∀ n, n ∈ A ↔ ∃ x : Fin (d + 1) → ℕ, x 0 = n ∧ eval (fun i => (x i : ℤ)) p = 0 := by
  have move {σ τ : Type} (p : MvPolynomial σ ℤ) (φ : σ → τ) (x : τ → ℕ) (y : σ → ℕ) (h : ∀ i, x (φ i) = y i) :
      eval (fun i => (x i : ℤ)) (rename φ p) = eval (fun i => (y i : ℤ)) p := by
    simp only [eval_rename, Function.comp_def, h]
  constructor
  · rintro ⟨β, ⟨f, hf⟩, h⟩
    obtain ⟨p, rfl⟩ := Diophantine.isPoly_iff.1 hf
    obtain ⟨d, φ, inj, p, rfl⟩ := exists_fin_rename p
    refine ⟨d, rename (fun i => (φ i).elim (fun _ => 0) fun _ => i.succ) p, fun n => (h fun _ => n).trans ⟨?_, ?_⟩⟩
    · rintro ⟨t, zero⟩
      refine ⟨Fin.cons n fun i => (φ i).elim (fun _ => n) t, rfl,
        (move p _ _ _ fun i => ?_).trans ((move p φ _ _ fun _ => rfl).symm.trans zero)⟩
      cases hi : φ i <;> simp [hi]
    · rintro ⟨x, rfl, zero⟩
      refine ⟨fun b => φ.extend (fun i => x i.succ) 0 (.inr b),
        (move p φ _ _ fun i => ?_).trans ((move p _ x _ fun _ => rfl).symm.trans zero)⟩
      cases hi : φ i with
      | inl => rfl
      | inr b => simp only [Sum.elim_inr]; rw [← hi, inj.extend_apply]
  · rintro ⟨d, p, h⟩
    refine ⟨Fin d, ⟨_, Diophantine.isPoly_iff.2 ⟨rename (Fin.cons (.inl ()) .inr : _ → Unit ⊕ Fin d) p, rfl⟩⟩,
      fun v => (h (v ())).trans ⟨?_, ?_⟩⟩
    · rintro ⟨x, first, zero⟩
      exact ⟨Fin.tail x, (move p _ _ x (Fin.cases first.symm fun _ => rfl)).trans zero⟩
    · rintro ⟨t, zero⟩
      exact ⟨Fin.cons (v ()) t, rfl, Eq.trans (move p _ (Sum.elim v t) _ (Fin.cases rfl fun _ => rfl)).symm zero⟩

end Complexity
