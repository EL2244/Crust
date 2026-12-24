import SymmetricActions.Calculus.Derivation

/-! # Derivations are sound

If the true claims satisfy one line of a derivation, then they satisfy the next. -/

noncomputable section
namespace SymmetricActions.Cards
open Equiv Complexity

variable {n : ℕ} (K : Subgroup (Perm (Fin n)))

theorem satisfiedBy_iff {A : Formula n} {Λ : Claim n → Prop} :
    A.SatisfiedBy Λ ↔ ∃ c : Var n → F2, A.IsSharing c ∧ c .secret = 1 ∧ ∀ t ρ, c (t, some ρ) ≠ 0 → Λ ρ := by
  refine exists_congr fun c => and_congr .rfl (and_congr .rfl (forall₂_congr fun t ρ => ?_))
  by_cases h : Λ ρ <;> simp [h]

theorem step_sound {A B : Formula n} (step : Step A B) (h : A.SatisfiedBy (·.TrueIn K)) : B.SatisfiedBy (·.TrueIn K) := by
  let J (ρ : Claim n) : Submodule F2 F2 := open Classical in if ρ.TrueIn K then ⊤ else ⊥
  have mem (ρ s) : s ∈ J ρ ↔ (s ≠ 0 → ρ.TrueIn K) := by by_cases h : ρ.TrueIn K <;> simp [J, h]
  refine step F2 F2 J J ⟨AddMonoidHom.mul, mul_comm, ?_, ?_, ?_, ?_⟩ 1 h
  · refine fun ρ τ sub s hs t => (mem ..).2 fun ne => ?_
    obtain ⟨g, hg, maps⟩ := (mem ..).1 hs (left_ne_zero_of_mul ne)
    exact ⟨g, hg, fun p q h => maps p q (sub h)⟩
  · exact fun τ h s => (mem ..).2 fun _ => ⟨1, one_mem _, h⟩
  · refine fun ρ ρ' τ links s hs hs' => (mem ..).2 fun ne => ?_
    obtain ⟨g, hg, maps⟩ := (mem ..).1 hs (left_ne_zero_of_mul ne)
    obtain ⟨g', hg', maps'⟩ := (mem ..).1 hs' (left_ne_zero_of_mul ne)
    refine ⟨g' * g⁻¹, mul_mem hg' (inv_mem hg), fun p q h => ?_⟩
    obtain ⟨o, first, second⟩ := links p q h
    simp [← maps o p first, maps' o q second]
  · intro ρ v s hs
    by_cases zero : s = 0
    · exact ⟨0, by simp [zero], fun _ => zero_mem _⟩
    obtain ⟨g, hg, maps⟩ := (mem ..).1 hs zero
    refine ⟨fun p => if g v = p then s * s else 0, by simp, fun p => (mem ..).2 fun ne => ⟨g, hg, ?_⟩⟩
    grind

end SymmetricActions.Cards
