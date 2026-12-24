import TowerBytes.TowerImageTest
import TowerZeroKnowledge.NodeSideConditions
/-! The test for hiding of the nodes, on the tower that the image test builds. Definitions only. -/
namespace TowerProofs.ByteImages.MergeTowerImage.Im
open SlotProgramsModel SliceQuantum
variable (I : Im) {σ : Type} (a : Ad σ) (f : ℕ → AdF) (ad : Prog → ℕ → List ℕ → (ℕ → Bool) × (ℕ → ℕ) × (ℕ → Option (ℕ × ℕ)))
/-- the tower of ok -/
def tw (h : I.Inj I.fds) : TU := let t := I.tl a f I.fds h; (I.tu a t (mks a t)).norm
def hz1 (t : TU) (s0 : ℕ) (row : ℕ → ℕ → ℕ) (x : Fin (t.n + 1)) : List Bool :=
  (t.ms x).cs :: decide ((t.q x).lk + ReferenceVerifier.lg (t.q x).nco ≤ 32) :: ReferenceVerifier.hzB (t.f x) (t.P x) (t.pad x) (t.ms x).lm.1.k s0 (t.ms x).po (ad (t.P x) s0 ((ReferenceVerifier.iM (t.f x) (t.pad x)).map (t.pad x).lw)) row
def hzs (h : I.Inj I.fds) : List (Unit → List Bool) := let t := I.tw a f h
  ((List.finRange _).filter t.node).map fun (x : Fin _) _ => hz1 ad t (r32 (I.pb x) 188) (a.ms x (t.f x) (t.P x)).2 x
def hide : Bool := if h : I.Inj I.fds then tasks ((I.hzs a f ad h).map fun y _ => (y ()).all id) else false
end TowerProofs.ByteImages.MergeTowerImage.Im
