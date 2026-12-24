import NashFromLpn.Definitions
import NashFromLpn.Line.AnyStep
import NashFromLpn.Line.Snapshots
import Shared.Complexity.PolyTime.Bits.Renaming
import Shared.Complexity.PolyTime.Circuit.Netlist
import Shared.Cryptography.Noise.Sampling

/-!
# Writing the instance down

If the boxes can be tried in polynomial time, then the three maps on vertices run in polynomial time. So their circuits can be
written down in polynomial time, once the bits of a vertex have been numbered.
-/

noncomputable section
namespace NashFromLpn.Walk
open Complexity Cryptography

/-- The circuits of `I` compute the three maps, where `φ` writes a vertex as a string. This is the paper's `I(E)`. -/
structure Computes {d : ℕ} (boxes : Boxes d) (I : MeteredLine) (φ : Vertex d ≃ Str I.n) : Prop where
  zero : φ 0 = 0
  succ : ∀ v, I.succ.run (φ v) = φ (succ boxes v)
  pred : ∀ v, I.pred.run (φ v) = φ (pred boxes v)
  meter : ∀ v, I.meter (φ v) = meter boxes v

/-- The meter stays in the range that Definition 5.1 allows. -/
theorem meter_le {d : ℕ} (boxes : Boxes d) (v : Vertex d) : meter boxes v ≤ 2 ^ len (Vertex d) := by
  have : 2 ^ (2 * d + 1) ≤ 2 ^ len (Vertex d) := Nat.pow_le_pow_right two_pos (by simp)
  have := num_lt v.1
  unfold meter
  split_ifs <;> omega

variable {α : Type} {e : α → Tree} {d n u : α → ℕ} {boxes : ∀ a, Boxes (d a)}

attribute [local ptime] Noise.btime_num

@[local polytime] private theorem ptime_bin (hn : PTime e n) (hu : BTime e u) : PTime e fun a => bin (n a) (u a) := by
  unfold bin binDigit
  polytime

variable (hd : PTime e d) (hboxes : PTime (ext e fun a => List F2 × Str (d a)) fun p => boxes p.1 p.2.1 p.2.2)
include hd hboxes

theorem pdec_valid : PDec (ext e fun a => Vertex (d a)) fun p => Valid (boxes p.1) p.2 := by
  unfold Valid
  polytime

theorem ptime_update : PTime (ext e fun a => Node × Registers (d a)) fun p => update (boxes p.1) p.2.1 p.2.2 := by
  unfold update
  polytime

/-- The instance is written down in polynomial time. `URenaming` says that `φ` only numbers the bits of a vertex, and that it
and its inverse take polynomial time. -/
theorem exists_circuits : ∃ (I : α → MeteredLine) (φ : ∀ a, Vertex (d a) ≃ Str (I a).n),
    PTime e I ∧ URenaming e φ ∧ ∀ a, Computes (boxes a) (I a) (φ a) := by
  obtain ⟨n, φ, hn, hφ⟩ := (show PSpace e fun a => Vertex (d a) by ptime).exists_rename
  have := hφ.fwd
  have := hφ.bwd
  have := pdec_valid hd hboxes
  have := ptime_update hd hboxes
  obtain ⟨S, hS, runS⟩ := PTime.exists_netlist (e := e) (f := fun a x => φ a (succ (boxes a) ((φ a).symm x))) (by polytime)
  obtain ⟨P, hP, runP⟩ := PTime.exists_netlist (e := e) (f := fun a x => φ a (pred (boxes a) ((φ a).symm x))) (by polytime)
  obtain ⟨M, hM, runM⟩ :=
    PTime.exists_netlist (e := e) (f := fun a x => bin (n a + 1) (meter (boxes a) ((φ a).symm x))) (by polytime)
  have zero (a : α) : φ a 0 = 0 := (hφ.isRenaming a).map_zero
  have fits (a : α) (v : Vertex (d a)) : meter (boxes a) v ≤ 2 ^ n a := by
    simpa only [← (hφ.isRenaming a).len_eq, len_fun, len_F2, Fintype.card_fin, mul_one] using meter_le (boxes a) v
  have reading (a : α) (v : Vertex (d a)) : num ((M a).run (φ a v)) = meter (boxes a) v := by
    simpa [runM] using num_bin ((fits a v).trans_lt (Nat.pow_lt_pow_succ one_lt_two))
  have source (a : α) : (P a).run 0 = 0 ∧ (S a).run 0 ≠ 0 := by simp [← zero, runS, runP, starts_at_zero]
  have start (a : α) : num ((M a).run 0) = 1 := by simp [← zero, reading, starts_at_zero]
  exact ⟨fun a => ⟨⟨n a, S a, P a, source a⟩, M a, start a⟩, φ, (hn.pair (hS.pair hP)).pair hM, hφ,
    fun a => ⟨zero a, by simp [runS], by simp [runP], by simp [MeteredLine.meter, reading, fits]⟩⟩

end NashFromLpn.Walk
