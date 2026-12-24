import ShallowCiphers.CircularSecurity.Solvers
import ShallowCiphers.Definitions.UniversalHints

/-! # The generalized hint problem

Reductions are easier to write for the generalized hint problem (Definition 7.1), in which the map may also read a public
parameter and a solver is asked for only one hidden bit. This file shows that the plain problem is a special case. The
converse is in `PlainHints`. -/

noncomputable section
namespace ShallowCiphers
open Complexity Cryptography Filter Function

/-- For all large m, some map of polynomial size with labels of m bits has a hidden bit that no solver of size
2^((log m)^γ) finds. -/
def GeneralizedHintProblemIsHard (γ : ℝ) : Prop := ∃ c : ℕ, ∀ᶠ m : ℕ in atTop,
  ∃ (r v : ℕ) (ψ : Str r × Str v → Fin v → Str m) (q : Fin v), 2 ≤ v ∧ r ≤ m ^ c ∧ v ≤ m ^ c ∧ HasCirc ψ (m ^ c) ∧
    ¬HintSolved ψ q (expSize γ m.log2) (1 / expSize γ m.log2)

section
variable {R I P P' : Type} [Bits R] [Finite I] [Bits P] [Finite P] [Nonempty P] [Bits P'] [Finite P'] [Nonempty P']
  {ψ : R × (I → F2) → I → P} {q : I} {Z Z' : ℕ} {η η' : ℝ}

theorem HintSolved.mono (h : HintSolved ψ q Z η) (larger : Z ≤ Z') (less : η' ≤ η) : HintSolved ψ q Z' η' :=
  Solved.mono h larger less

/-- A solver for shorter labels also serves for longer ones, since it can be shown a part of each entry. -/
theorem HintSolved.of_cut {cut : P → P'} (free : IsProj cut) (uniform : law cut = unif P')
    (h : HintSolved (fun p i => cut (ψ p i)) q Z η) : HintSolved ψ q Z η :=
  Solved.of_reduction (T := 0) h (.pure ()) (fun _ x => (x.1, fun i b => cut (x.2 i b)))
    (fun _ => IsProj.hasCirc (by fun_prop)) (fun p => p) (fun _ => rfl) fun p => by
      simp only [← planted_map _ _ uniform, Law.pure_bind, Law.map_map]

end

/-- The parameter and the hidden bits of a hard map can be taken to be strings. We add two hidden bits with the label 0. -/
theorem exists_hard_map_on_strings {R I : Type} [AddCommGroup R] [Bits R] [LinearBits R] [Fintype I] {m T Z : ℕ} {η : ℝ}
    {ψ : R × (I → F2) → I → Str m} {q : I} (hard : ¬HintSolved ψ q Z η) (size : HasCirc ψ T) (short : len R ≤ T)
    (few : Fintype.card I + 2 ≤ T) : ∃ (r v : ℕ) (ψ' : Str r × Str v → Fin v → Str m) (q' : Fin v),
      2 ≤ v ∧ r ≤ T ∧ v ≤ T ∧ HasCirc ψ' T ∧ ¬HintSolved ψ' q' Z η := by
  obtain ⟨write, write_free, read_free, -⟩ := exists_isRenaming R
  obtain ⟨e⟩ : Nonempty (I ↪ Fin (Fintype.card I + 2)) := Embedding.nonempty_of_card_le (by simp)
  refine ⟨len R, _, fun p => extend e (ψ (write.symm p.1, fun i => p.2 (e i))) 0, e q, by omega, short, few,
    IsProj.comp_circ (g := fun y : I → Str m => extend e y 0) (by fun_prop) (size.comp_proj (by fun_prop)),
    fun solved => hard ?_⟩
  exact Solved.of_reduction (T := 0) solved (unif _) (fun noise x => (write x.1, extend e x.2 (plant 0 0 noise)))
    (fun _ => IsProj.hasCirc (by fun_prop)) (fun p => (write p.1, extend e p.2 0))
    (fun _ => e.injective.extend_apply ..) fun p => by
      simp only [Equiv.symm_apply_apply, e.injective.extend_apply, planted_extend _ _ e.injective, Law.bind_map,
        Law.map_map]

theorem HasSolver.mono {m L Z Z' : ℕ} {φ : Str m → Fin m → Str L} (h : HasSolver φ Z) (pos : 0 < Z) (le : Z ≤ Z') :
    HasSolver φ Z' := fun q => (h q).mono le (by gcongr)

theorem HintProblemIsHard.mono {γ γ' : ℝ} (h : HintProblemIsHard γ) (le : γ' ≤ γ) : HintProblemIsHard γ' := by
  filter_upwards [h, tendsto_log2.eventually_ge_atTop 1] with L ⟨m, few, φ, size, hard⟩ large
  exact ⟨m, few, φ, size, fun solver => hard (solver.mono (expSize_pos ..) (expSize_mono large le))⟩

/-- A plain map is one with an empty parameter. -/
theorem HintSolved.plain {m L Z : ℕ} {η : ℝ} {φ : Str m → Fin m → Str L} {q : Fin m}
    (h : HintSolved (fun p : Str 0 × Str m => φ p.2) q Z η) :
    Solved (fun hidden => planted (φ hidden) hidden) (fun hidden => hidden q) Z η :=
  Solved.of_reduction (T := 0) h (.pure ()) (fun _ Y => (0, Y)) (fun _ => IsProj.hasCirc (by fun_prop))
    (fun hidden => (0, hidden)) (fun _ => rfl) fun _ => Law.pure_bind ..

theorem HintProblemIsHard.generalized {γ : ℝ} (h : HintProblemIsHard γ) : GeneralizedHintProblemIsHard γ := by
  refine ⟨3, ?_⟩
  filter_upwards [h, show ∀ᶠ L : ℕ in atTop, L + 2 ≤ L ^ 3 by growth] with L ⟨m, few, φ, size, hard⟩ large
  obtain ⟨q, hard⟩ := not_forall.1 hard
  exact exists_hard_map_on_strings (mt HintSolved.plain hard) (size.comp_proj IsProj.id.snd) (by simp)
    (by rw [Fintype.card_fin]; omega)

end ShallowCiphers
