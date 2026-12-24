import RandomWiring.Depth
import RandomWiring.RandomMatrix.ShortHints

/-!
# A pseudorandom formula has a short key

The key describes the formula: a truth table for each gate, and an affine function for each leaf. This is Fact 8.11(b),
with a bound on the size in place of one on the depth, which is all that Proposition 17.7 uses.
-/

namespace RandomWiring.RandomMatrix
open Complexity Cryptography Matrix

/-- One small circuit evaluates all formulas of depth `e` from their descriptions. -/
theorem exists_evaluator (μ e : ℕ) : ∃ (ι : Type) (_ : Fintype ι) (eval : (ι → F2) → Str μ → F2) (T : ℕ),
    T + 16 ≤ 2 ^ e * (2 * μ + 17) ∧ Fintype.card ι ≤ T ∧ HasCirc (fun z : (ι → F2) × Str μ => eval z.1 z.2) T ∧
      ∀ ψ, HasDepth e ψ → ∃ key, eval key = ψ := by
  induction e with
  | zero =>
    refine ⟨Option (Fin μ), inferInstance, fun key p => key none + (fun i => key (some i)) ⬝ᵥ p, 2 * μ + 1, by omega,
      by simp; omega, ?_, ?_⟩
    · exact (HasCirc.add (s := 0) (IsProj.hasCirc (by fun_prop))
        (hasCirc_dotProduct_of_isProj (by fun_prop) IsProj.id.snd)).mono (by simp)
    · rintro ψ ⟨⟨i, rfl⟩ | ⟨c, rfl⟩⟩
      · exact ⟨fun o => if o = some i.1 then 1 else 0, funext fun p => show _ = p i.1 by simp [dotProduct]⟩
      · exact ⟨fun o => o.elim c fun _ => 0, funext fun p => by simp [dotProduct]⟩
  | succ e ih =>
    obtain ⟨ι, _, eval, T, bound, short, small, describes⟩ := ih
    refine ⟨F2 × F2 ⊕ ι ⊕ ι, inferInstance,
      fun key p => key (.inl (eval (fun i => key (.inr (.inl i))) p, eval (fun i => key (.inr (.inr i))) p)),
      2 * T + 16,
      by rw [pow_succ, mul_right_comm]; omega, by simp; omega, ?_, fun ψ depth => ?_⟩
    · have child (side : ι → ι ⊕ ι) := small.comp_proj
        (f := fun z : (F2 × F2 ⊕ ι ⊕ ι → F2) × Str μ => (fun i => z.1 (.inr (side i)), z.2)) (by fun_prop)
      exact (HasCirc.lookup (s := 0) (T := fun (z : (F2 × F2 ⊕ ι ⊕ ι → F2) × Str μ) b => z.1 (.inl b))
        (IsProj.hasCirc (by fun_prop)) ((child .inl).prodMk (child .inr))).mono (by simp; omega)
    · obtain ⟨op, f, g, left, right, rfl⟩ := depth.eq_gate
      obtain ⟨first, rfl⟩ := describes f left
      obtain ⟨second, rfl⟩ := describes g right
      exact ⟨Sum.elim (fun b => op b.1 b.2) (Sum.elim first second), rfl⟩

theorem nonempty_keyedFormula {μ e T : ℕ} (formulas : PseudorandomFormulas μ e (2 ^ μ ^ 2))
    (size : 2 ^ e * (2 * μ + 17) ≤ T) : Nonempty (KeyedFormula μ T) := by
  obtain ⟨Ψ, shallow, pseudorandom⟩ := formulas
  obtain ⟨ι, _, eval, T', bound, short, small, describes⟩ := exists_evaluator μ e
  refine ⟨ι, by omega, eval, small.mono (by omega), Ψ.map (Function.invFun eval), ?_⟩
  rwa [Law.map_map, Ψ.map_congr_support (g := fun ψ => ψ) fun ψ mem => Function.invFun_eq (describes ψ (shallow ψ mem)),
    Law.map_id]

end RandomWiring.RandomMatrix
