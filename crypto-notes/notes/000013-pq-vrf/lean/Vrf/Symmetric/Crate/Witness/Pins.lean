import Vrf.Symmetric.Crate.Proof.Top
import Vrf.Symmetric.Secret.Witness.Games
import Vrf.Vole.AesHide.Main
/-! # The premises hold, and the game of prediction means what it says -/
noncomputable section
namespace Vrf.Symmetric.AsconVrf
open Classical Common Vrf.Core Vole Vole.Cipher Quantum
open Keys (Key)

/-- At each of the crate's sets the types are finite, and an attacker with one slot, one layer on H′ and one request fits. -/
def CratePremises : Prop := ∀ s ∈ [(9, 112, 136), (14, 117, 152), (7, 109, 136)], ∃ u : Setting, u.b = s.2.1 ∧ u.Crate ∧ u.Wired ∧
  Finite (Pt (params Bool u)) ∧ Finite (St Bool) ∧ ∃ A : Foe Bool u, A.Caps Sum.isLeft 1 1 1 0 ∧
    (∀ k, Law.Calls Sum.isRight (A.tree k).skel 1) ∧ ¬ A.Caps Sum.isLeft 1 0 0 0 ∧ ∀ k, ¬ Law.Calls Sum.isRight (A.tree k).skel 0
theorem cratePremises : CratePremises := fun s hs => by
  obtain ⟨u, a, b, c, d⟩ := secretPremises.1 s hs
  have e : Finite (St Bool) := Finite.of_injective (fun s => (s.pk, s.x, s.y, s.d, s.h)) (by rintro ⟨⟩ ⟨⟩ ⟨⟩; rfl)
  let S : Regs := { X := Unit, V := Dg, W := Unit, K := 1 }
  refine ⟨u, a, b, c, finite_pt _, e, ⟨S, Pi.single 0 1, fun k => .layer {0} (fun _ => .ask (.inl (.inr ((k 0, true), 0))) .ret)
    (.ask (.inr (.act (.prove 0 true ()))) fun _ => .ret True)⟩, ⟨?_, fun k => ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, le_rfl, le_rfl, le_rfl,
      fun _ => trivial⟩⟩, fun k => ⟨le_rfl, fun _ => trivial⟩, fun h => absurd (h.2 fun _ => (0 : PK)).2.1 (by simp), fun k h => absurd h.1 (by simp)⟩
  rw [Quantum.mass, Finset.sum_eq_single 0 (fun b _ h => by simp [Pi.single_eq_of_ne h]) (by simp)]; simp
/-- A test passes just for the offset, a check of a value just for the value, and a padded check for a share 2^-128 of the pads. A listed
value wins unless it was asked for. -/
def ProbedPins : Prop := ∀ (In : Type) [Fintype In] (u : Setting) (g) (pk : PK) (k : Key) (x : In), let S := probed In u
  let y := fn k (g (.inl (.inr (pk, x))))
  (∀ a δ, fixed g (S.peek pk (.inl (.inl (x, δ))) (k, a)) = .pure (if offset k = δ then some (k, a x) else none)) ∧
  (∀ a v, fixed g (S.peek pk (.inr (x, v)) (k, a)) = .pure (decide (y = v))) ∧
  (∀ j f v, Core.mass (unif (Padded.Pads (params In u))) {b | fixed g (S.peek pk (.inl (.inr (x, j, f, v))) (k, fun _ => b)) ≠ .pure none} = 1 / 2 ^ 128) ∧
  ∀ a v, fixed g (S.predicts 1 [(x, v)] (pk, (k, a), [])) = .pure (y = v) ∧
    fixed g (S.predicts 1 [(x, v)] (pk, (k, a), [⟨.output x, some y⟩])) = .pure False
theorem probedPins : ProbedPins := fun In _ u g pk k x => by
  refine ⟨fun _ _ => rfl, fun _ _ => congrArg PMF.pure (decide_eq_decide.2 Iff.rfl), fun j f v => ?_, fun a v => ⟨?_, ?_⟩⟩
  · rw [← Padded.share (params In u) ⟨pk, x, 0, 0, 0, ()⟩ j (fun _ => f k) v 0]
    congr 1; ext b
    have one {α : Type} (r : Option α) : (PMF.pure r ≠ .pure none) ↔ r.isSome := by
      cases r; · simp
      · exact iff_of_true (fun e => by have := congrArg PMF.support e; simp at this) rfl
    exact (one _).trans (by simp [Padded.Trial.Passes])
  · exact congrArg PMF.pure (by simp [Core.System.Fresh, System.Opened])
  · exact congrArg PMF.pure (by simp [Core.System.Fresh])
end Vrf.Symmetric.AsconVrf
