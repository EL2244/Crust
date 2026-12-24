import Vrf.Core.Statement.RealBudgets
import Vrf.Qrom.Proof.Played.Around
/-! # Attackers within the budgets of the Ascon ring VRF's games: the theorem -/
namespace Vrf.Core
open Common Designs
theorem asconBudgets : AsconBudgets := by
  intro X M _ _ _ u L U Y P q h
  have w (α : Type) (A : L.Player Y U α) (a : ∀ pk, Law.Calls Sum.isLeft (A pk) h) (b : ∀ pk, Law.Calls (fun x => !Sum.isLeft x) (A pk) q) :
      L.Within A q q h q := ⟨(Qrom.plays _ _ _ _ _ _ _ _ _ _).2.2.1 A a, b⟩
  have one : 1 ≤ h := Nat.one_le_two_pow
  refine ⟨⟨[], Classical.arbitrary X, Classical.arbitrary M, none⟩, fun c z => ⟨fun _ => Nat.one_le_two_pow, ?_, ?_⟩,
    fun α a z => w _ _ (fun _ => ⟨one, fun _ => trivial⟩) fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩, w⟩
  all_goals
    refine (Qrom.Counted.classical ?_).mono (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) le_rfl
    exact ⟨one, fun _ => trivial⟩
end Vrf.Core
