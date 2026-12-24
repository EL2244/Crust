import Vrf.Ring.Quantum.Statement.Tables
import Vrf.Ring.Quantum.Proof.AnyKey
import Vrf.Vole.Quantum.Main
import Vrf.Ring.Proof.ComColl
import Vrf.Ring.Proof.SharedFits
import Vrf.Ring.Proof.SharedTwins
import Vrf.Ring.Proof.Final
import Vrf.Ring.Proof.Paths.Stalls
import Vrf.Ring.Proof.Presets
/-! # The figure for soundness, and tables as rings that the verifier reads -/
noncomputable section
namespace Vrf.Ring.Owned
open Vrf.Ring.Scheme
open Common Classical Function Vrf.Ideal Vrf.Vole Vrf.Qrom
open Quantum (Tabled)
open scoped ENNReal
set_option exponentiation.threshold 600 in
theorem wiredFigure : WiredFigure := fun w h0 h1 => by
  have a : 1 + 8 * w ^ 2 / 2 ^ 256 ≤ 1 + 1 / 2 ^ 13 := by
    have : w ^ 2 ≤ (2 ^ 120) ^ 2 := by gcongr
    rw [add_le_add_iff_left, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have s1 : √((3 : ℝ) / 2 ^ 128) ≤ 1.74 / 2 ^ 64 := Real.sqrt_le_iff.2 ⟨by positivity, by norm_num⟩
  have s2 : √w ≤ 2 ^ 60 := Real.sqrt_le_iff.2 ⟨by positivity, h1.trans (by norm_num)⟩
  have s3 : √((2 : ℝ) ^ 256) = 2 ^ 128 := by rw [show (2 : ℝ) ^ 256 = (2 ^ 128) ^ 2 by norm_num]; exact Real.sqrt_sq (by positivity)
  have : Select.chainBound w (3 / 2 ^ 128) (2 ^ 256) 4 ≤ (1 + 1 / 2 ^ 13) ^ 4 * w * (1.74 / 2 ^ 64 + (4 : ℕ) * 2 ^ 60 / 2 ^ 128) ^ 2 := by
    unfold Select.chainBound; rw [s3]; gcongr
  unfold soundErr
  refine (add_le_add le_rfl this).trans ?_
  norm_num; linarith
theorem table_read {W : Ideal.World} {K X M V : Type} {S : Scheme W K X M V} (L : S.Listed) (e : L.ring = S.T.spelled)
    (c : ∀ ω g p v, (S.T.opens ((S.T.root g).val ω) p v).val ω → v ∈ S.T.keys g)
    (i : ∀ ω g g', (S.T.root g).val ω = (S.T.root g').val ω → g = g') : L.Read :=
  ⟨c, fun ω l l' g g' a b u => by
    obtain rfl := i ω g g' u
    exact (Members.spelled_keys (e ▸ a)).symm.trans (Members.spelled_keys (e ▸ b))⟩
end Vrf.Ring.Owned
