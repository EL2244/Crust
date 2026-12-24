import TowerBytes.ReleaseTest
import TowerBytes.EveryAdviceEnd
/-! The margins of the levels as functions of the image, and the test okGraded. A round of a level with margin x errs at most 2^-(128 + x). -/
set_option maxRecDepth 20000
namespace TowerProofs.ByteImages.FTwoLanes
open SliceQuantum Im
variable (I : Im)
/-- under G: the least margin of the seals and tops -/
def mG : ℕ := ((List.range I.nf).map I.xg).foldr min 12
/-- the batch: word 2 of its format -/
def mH : ℕ := min (r32 (sec I.m 3) 8) 12
/-- the leaf of lane j: head word 50, 114 (0 reads as 4) -/
def mL (j : ℕ) : ℕ := 4 + min (hw I.m (64 * j + 50) - 4) 8
def mK : ℕ := min (mL I 0) (mL I 1)
/-- the two leaves start from different values -/
def cids : Bool := let c := fun j => KeccakPrograms.ByteWires.cid (shpLane I.m j) (sec I.m (6 + 11 * j)) (sec I.m (7 + 11 * j)); let a := c 0; let b := c 1; [0, 1, 2, 3].any fun i => a.getD i 0 ≠ b.getD i 0
variable {σ τ ρ : Type} (a : ListProofImage.Ad σ) (f : ℕ → AdF) (aL : ℕ → AdL τ ρ) (row : ℕ → ℕ) (pin : Rows.D)
/-- The test of the image -/
def okGraded : Bool := cids I && okTie I a f aL row pin
/-- the margins 4, 8, 8 or more of mG, mH, mK; okGraded itself fixes none -/
def margins : Bool := 4 ≤ mG I ∧ 8 ≤ mH I ∧ 8 ≤ mK I
variable {I a f aL row pin}
attribute [local irreducible] cids tie setB okBase in
theorem okGraded_of {m} (x : cids (opn m) = true) (y : (tie m && setB (opn m)) = true) (z : okBase (opn m) a f aL row pin = true) : okGraded (opn m) a f aL row pin = true := Bool.and_eq_true_iff.2 ⟨x, Bool.and_eq_true_iff.2 ⟨y, z⟩⟩
theorem mG_le {i} (l : i < I.nf) : mG I ≤ I.xg i := by
  have := List.mem_map_of_mem (f := I.xg) (List.mem_range.2 l); unfold mG; generalize List.map _ _ = u at this
  induction u with
  | nil => cases this
  | cons _ _ ih => exact (List.mem_cons.1 this).elim (· ▸ min_le_left ..) fun m => (min_le_right ..).trans (ih m)
attribute [local irreducible] Im.lf FOneLane.Im.fdBatch Im.em sec r32 in
theorem mH_le (y) : mH I ≤ ((I.tLanes a f).vk y).f.X := min_le_left ..
attribute [local irreducible] KeccakPrograms.ByteWires.cid sec hw in
theorem mK_le : ∀ j < 2, mK I ≤ 4 + ((I.tLanes a f).lf j).nl.mx := fun j l => by
  rw [lf_eq, min_eq_left (by omega)]; show _ ≤ mL I j; interval_cases j; exacts [min_le_left .., min_le_right ..]
attribute [local irreducible] nlOf KeccakPrograms.ByteWires.cid shpLane sec in
theorem cids_ne (c : cids I = true) : ((I.tLanes a f).lf 0).cid ≠ ((I.tLanes a f).lf 1).cid := fun e => by
  rw [lf_eq, lf_eq] at e; obtain ⟨x, y, z, w⟩ := Rows.D.mk.inj e
  simp only [cids, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq] at c
  exact c.elim (· x) (·.elim (· y) (·.elim (· z) (· w)))
end TowerProofs.ByteImages.FTwoLanes
