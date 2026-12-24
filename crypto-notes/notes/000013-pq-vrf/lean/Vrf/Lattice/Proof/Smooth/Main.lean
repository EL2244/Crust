import Vrf.Lattice.Proof.Smooth.Layers
import Vrf.Lattice.Proof.Unpred.Main
/-! # Lemma 8: theorems -/
namespace Vrf.Lattice.Smoothing.Main
open Vrf.Lattice.Unpred
theorem smooth {P : Params} [NeZero P.q] {e s : ℕ} (h : Slack P e s) (C : Clashes P (2⁻¹ ^ e)) : Smooth P s :=
  smooth_of h Unpred.Main.redraw C
theorem slack : Slack cat1 1020 400 ∧ Slack cat3 1530 637 ∧ Slack cat5 2040 856 ∧ Slack tight 1020 398 := by
  have l := Streams.Main.sets.1
  refine ⟨⟨l _ (by simp), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨l _ (by simp), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨l _ (by simp), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨l _ (by simp), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> decide +kernel
theorem smoothSets : SmoothSets :=
  let ⟨a, b, c, d⟩ := Unpred.Main.clashes
  ⟨smooth slack.1 a, smooth slack.2.1 b, smooth slack.2.2.1 c, smooth slack.2.2.2 d⟩
end Vrf.Lattice.Smoothing.Main
