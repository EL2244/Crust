import PermutablePRP.Tests
import Shared.Cryptography.Pseudorandom.OracleCircuits

/-!
# An attacker and its challenger are one test

In each hybrid, Boolean circuits answer the attacker's queries and judge its output. The whole game is then a test of the data
that these circuits read. Nothing else is used about the attacker, so it may be classical or quantum.
-/

noncomputable section
namespace PermutablePRP.Trapdoor
open Complexity Cryptography

variable {Q R X Y : Type} [Bits Q] [Bits R] [Bits X] [Bits Y] {s t u S : ℕ} {p q : X → Prop}

/-- A circuit of size `s` decides `p`. -/
def Decides (p : X → Prop) (s : ℕ) : Prop := ∃ f : X → F2, HasCirc f s ∧ ∀ x, f x = 1 ↔ p x

namespace Decides

theorem mono (h : Decides p s) (le : s ≤ t) : Decides p t := h.imp fun _ h => ⟨h.1.mono le, h.2⟩

theorem comp {g : Y → X} (h : Decides p s) (hg : HasCirc g t) : Decides (fun y => p (g y)) (s + t) :=
  let ⟨_, circ, iff⟩ := h
  ⟨_, circ.comp hg, fun _ => iff _⟩

theorem eq {f g : X → Y} [Faithful Y] (hf : HasCirc f s) (hg : IsProj g) : Decides (fun x => f x = g x) (s + 2 * len Y) := by
  classical
  exact ⟨_, hf.eqTest (hg.hasCirc (s := 0)), fun x => by by_cases h : f x = g x <;> simp [h]⟩

theorem or : Decides p s → Decides q t → Decides (fun x => p x ∨ q x) (s + t + 1)
  | ⟨f, hf, hp⟩, ⟨g, hg, hq⟩ => ⟨_, hf.op (fun a b => a + b + a * b) hg, fun x =>
    ((by decide : ∀ a b : F2, a + b + a * b = 1 ↔ a = 1 ∨ b = 1) (f x) (g x)).trans (or_congr (hp x) (hq x))⟩

theorem ite [DecidablePred p] {f g : X → Y} (h : Decides p u) (hf : IsProj f) (hg : HasCirc g t) :
    HasCirc (fun x => if p x then f x else g x) (u + t + 3 * len Y) :=
  let ⟨_, circ, iff⟩ := h
  (circ.ite (hf.hasCirc (s := 0)) hg).congr fun x => if_congr (iff x).symm rfl rfl

end Decides

/-- The attacker `A`, which has an oracle and an input, counts as one of size `S`. That is, if circuits of size `w` compute the
oracle and check the output from some data `v`, then the probability of passing the check is a test of `v` of size `O(w²)`. -/
def Runs (C : Tests) (A : (Q → R) → X → Law Y) (S : ℕ) : Prop :=
  ∀ ⦃V : Type⦄ [Bits V] (oracle : V → Q → R) (input : V → X) (goal : V → Y → Prop) {w : ℕ},
    S + len V + len Q + len Y < w → HasCirc (fun p : V × Q => oracle p.1 p.2) w → IsProj input →
    Decides (fun p : V × Y => goal p.1 p.2) w → C.Has (fun v => (A (oracle v) (input v)).pr (goal v)) (32 * w ^ 2)

theorem Runs.mono {C : Tests} {A : (Q → R) → X → Law Y} (h : Runs C A s) (le : s ≤ t) : Runs C A t :=
  fun _ _ oracle input goal _ room => h oracle input goal (by omega)

/-- A Boolean circuit with oracle gates is such an attacker. -/
theorem runs_classical {A : (Q → R) → X → Y} (h : HasOracleCirc A S) : Runs .classical (fun O x => .pure (A O x)) S := by
  classical
  rintro V _ oracle input goal w room answers wires ⟨judge, circ, iff⟩
  have output : HasCirc (fun v => A (oracle v) (input v)) (S * (w + 1)) :=
    (h.hasCirc answers).comp_proj (IsProj.id.prodMk wires)
  refine ⟨_, (output.share circ).mono ?_, funext fun v => (Law.pr_pure ..).trans (if_congr (iff (v, _)).symm rfl rfl)⟩
  have : S < w := by omega
  nlinarith

end PermutablePRP.Trapdoor
