import NoisyXor.Notions
import Shared.Quantum.Circuits.Attackers
import Shared.Cryptography.ExtraGates.Indist

/-! # First facts about attackers

Coins do not help a classical attacker in a game with a fixed law of inputs, and larger attackers can do more. -/

noncomputable section
namespace NoisyXor
open Complexity Cryptography

theorem pure_injective {X : Type} {x y : X} (h : Law.pure x = Law.pure y) : x = y := by
  simpa [Law.support_pure] using congrArg Law.support h

namespace Attackers
variable {V : Attackers} {X Y Ω : Type} [Bits X] [Bits Y] {S S' : ℕ} {ε : ℝ} {μ ν : Law X}

theorem Computes.mono {A : X → Law Y} (h : V.Computes A S) (le : S ≤ S') : V.Computes A S' := by
  cases V
  · exact Exists.imp (fun C h => ⟨fun f hf => (h.1 f hf).mono le, h.2⟩) h
  · exact Shared.Quantum.HasQCirc.mono h le

theorem computes_classical {f : X → Y} (h : HasCirc f S) : classical.Computes (fun x => .pure (f x)) S :=
  ⟨.pure f, by simpa [Law.support_pure] using h, fun _ => rfl⟩

theorem computes_const (y : Y) : V.Computes (fun _ : X => .pure y) (2 * len Y) := by
  rcases V with _ | ⟨gates, finite, advice⟩
  · exact computes_classical (IsProj.const y).hasCirc
  · exact (((IsProj.const y).hasCirc (s := 0)).hasQCirc finite.contains).mono (by omega)

theorem Indist.mono (h : V.Indist S ε μ ν) (le : S' ≤ S) : V.Indist S' ε μ ν := fun D hD => h D (hD.mono le)

theorem SolveHints.mono {n s : ℕ} [NeZero n] (h : V.SolveHints n s S) (pos : 0 < S) (le : S ≤ S') : V.SolveHints n s S' :=
  h.imp fun _ h => ⟨h.1.mono le, fun g x => le_trans (by gcongr) (h.2 g x)⟩

/-- A bound on the success of all circuits is a bound for random circuits. -/
theorem classical_success_iff (game : Law Ω) (view : Ω → X) (wins : Ω → Y → Prop) (p : ℝ) :
    (∀ A, classical.Computes A S → (game.ex fun ω => (A (view ω)).pr (wins ω)) ≤ p) ↔
      ∀ f, HasCirc f S → (game.pr fun ω => wins ω (f (view ω))) ≤ p := by
  refine ⟨fun h f hf => h _ (computes_classical hf), fun h A ⟨C, small, eq⟩ => ?_⟩
  simp only [eq]
  exact (Law.ex_comm game C _).trans_le (C.ex_le_const_support fun f hf => h f (small f hf))

theorem classical_indist_iff : classical.Indist S ε μ ν ↔ μ ≈[S, ε] ν := by
  refine ⟨fun h f hf => h _ (computes_classical hf), fun h D ⟨C, small, eq⟩ => ?_⟩
  have accepts (μ : Law X) : (μ.bind D).pr (· = 1) = C.ex fun f => μ.pr (f · = 1) := by
    rw [funext eq]
    exact Law.ex_comm μ C _
  rw [advantage, accepts, accepts, ← Law.ex_sub]
  exact (C.abs_ex_le _).trans (C.ex_le_const_support fun f hf => h f (small f hf))

end Attackers

end NoisyXor
