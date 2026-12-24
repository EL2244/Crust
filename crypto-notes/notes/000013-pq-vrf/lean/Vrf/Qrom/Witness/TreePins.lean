import Vrf.Qrom.Statement.TreePins
import Vrf.Qrom.Witness.TreesBound
import Vrf.Qrom.Trees
/-! # The pins for proofs in superposition hold, and the claims at the table of three bytes -/
noncomputable section
namespace Vrf.Qrom.Normal.Trees
open Classical Vrf.Core Function Fintype
open Common hiding right
namespace Pins
theorem flaws : Flaws := fun Q R S Sh Rl X g k s v u hs hl ht => by
  unfold Subject.flawed
  rw [hs]
  refine (Vole.fixed_bind_val g (Vole.noDraw_all fun c => by rw [hl]; trivial) _).trans ?_
  have e : Vole.val g (Vole.all fun c => truly k s (X.look k c)) = v := by simp only [Vole.val_all, hl]; rfl
  rw [e]
  refine (Vole.fixed_bind_val g (Vole.noDraw_all fun c => by rw [ht]; trivial) _).trans ?_
  simp only [Vole.val_all, ht]
  refine congrArg PMF.pure (propext ?_)
  simp only [not_forall, not_and_or, ne_eq, not_not, exists_prop]
  rfl
theorem claim : Claim := ⟨fun _ _ _ _ _ _ _ _ => ⟨rfl, rfl, nofun, nofun⟩,
  fun _ _ _ _ _ _ _ X Γ k s κ => ⟨fun c v h => by simp only [proved, h]; rfl, fun _ => rfl, fun _ => rfl, fun _ => bind_ret _⟩, flaws,
  fun _ _ _ _ _ => ⟨fun _ _ _ => rfl, fun _ _ => by rw [price, mul_assoc]⟩⟩
end Pins
namespace Witness
/-- Simulated and Page at the table of Bound, for every counted player: `2^-13` at work `2^100`, and 1/3 at work 16. The reduction
makes three calls for a call. -/
def Plain : Prop := ∀ tree formed e (U : Type) [Fintype U] (owner : _ → U) (j q d h : ℕ), Form (form tree formed) →
  let Γ := whole (form tree formed) e owner; let P := proved pair Γ; let E := beside .closed (.random Γ.ν); let W := work (j * q) d h
  (∀ A, (∀ k, Counted open' onHash j q d h (A k)) → W ≤ 2 ^ 100 → |P.real E A - three.real .closed ((nearby pair Γ).run A)| < 1 / 2 ^ 13) ∧
  (∀ A, Played open' open' j q d h A → Played open' open' (j * 3) q d (3 * h) ((nearby pair Γ).run A)) ∧
  ∀ (Y : Type) (μ : PMF Y) (A : (hashed P Y id fun _ (x : first) => x).Player Prop), (∀ i, Counted open' hashes j q d h (A i)) → W ≤ 16 →
    |(hashed P Y id fun _ (x : first) => x).real (world E _ μ) A - P.real E ((toRandom (S := P) id (fun _ (x : first) => x) μ).run A)| < 1 / 3
theorem plain : Plain := fun tree formed e U _ owner j q d h f => by
  obtain ⟨n, fair, fl, st, dl, cl, pr, num⟩ := bound
  have w := work_nonneg (j * q) d h
  have p (u : work (j * q) d h ≤ 2 ^ 100) := pr tree formed e U owner _ (card pair.C) w u (by positivity) (by rw [n]; norm_num)
  refine ⟨fun A c u => ?_, fun A => ((trees.1 _ U _ three _ e owner pair 1 f fair).2 A j q d h).1, fun Y μ A c u => ?_⟩
  · exact (trees.2.2.1 _ U _ three _ e owner pair 1 .closed A j q d h f fair (Quantum.Lifting.tabled_fixed _ _) c).trans_lt (by
      rw [fl, add_zero]; exact p u)
  · refine ((trees.2.2.2 _ U first Y first _ three _ e owner pair 1 id (fun _ x => x) μ threeSim _ 1 .closed (1 / 256) j q d h f fair st
      (fun _ _ => trivial) (fun _ _ => id) (Quantum.Lifting.tabled_fixed _ _) (by norm_num) (fun _ a => by simp [ZMod.card]) A).1 c).trans_lt ?_
    rw [fl, cl, dl, dl]
    have := p (u.trans (by norm_num))
    have := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right u (show (0 : ℝ) ≤ 1 / 256 by norm_num))
    linarith
end Witness
end Vrf.Qrom.Normal.Trees
