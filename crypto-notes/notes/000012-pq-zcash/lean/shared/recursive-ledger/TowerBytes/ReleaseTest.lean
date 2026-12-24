import TowerBytes.EndTheorem
import TowerBytes.SetupLogs
/-! One Boolean for an image: okBase, the set-up test, distinct ids, net and branch in both cids. -/
namespace TowerProofs.ByteImages.FTwoLanes
def tie (m : ByteArray) : Bool := hw m 23 ≠ hw m 87 ∧ hw m 56 = 1 ∧ hw m 120 = 1
variable {σ τ ρ : Type} (I : Im) (a : ListProofImage.Ad σ) (f : ℕ → SliceQuantum.AdF) (aL : ℕ → SliceQuantum.AdL τ ρ) (row : ℕ → ℕ) (pin : Rows.D)
def okTie : Bool := (tie I.m && setB I) && okBase I a f aL row pin
variable {I a f aL row pin}
/-- entries 7, 9, 10 of a shape (id, net, branch) are hashed into the lane's cid -/
theorem okTie_all (o : okTie I a f aL row pin = true) : okBase I a f aL row pin = true ∧ setB I = true ∧ (shpLane I.m 0).getD 7 0 ≠ (shpLane I.m 1).getD 7 0 ∧ ∀ j < 2, (shpLane I.m j).getD 9 0 = hw I.m 8 ∧ (shpLane I.m j).getD 10 0 = hw I.m 9 := by
  obtain ⟨u, v⟩ := Bool.and_eq_true_iff.1 o; obtain ⟨u, w⟩ := Bool.and_eq_true_iff.1 u; obtain ⟨x, y, z⟩ := of_decide_eq_true u
  exact ⟨v, w, x, fun | 0, _ => ⟨(congrArg _ y).trans (mul_one _), (congrArg _ y).trans (mul_one _)⟩ | 1, _ => ⟨(congrArg _ z).trans (mul_one _), (congrArg _ z).trans (mul_one _)⟩⟩
#print axioms okTie_all
end TowerProofs.ByteImages.FTwoLanes
