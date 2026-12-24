import Vrf.Symmetric.ManyIdeal.Statement
import Vrf.Symmetric.Ideal.Witness.Budgets
import Vrf.Qrom.Played
/-! # The budgets for many owners admit a quantum player -/
noncomputable section
namespace Vrf.Symmetric.AsconVrf
open Common hiding right
open Classical Vrf.Core Qrom _root_.Vrf.Symmetric.Ideal.Witness
/-- A budget for many owners implies the budget for one, and the two agree on a player that does not read the public keys.
One query on both directions of P meets it at one query in one layer, and not at one classical call with no layer. -/
def BudgetsAny : Prop :=
  (∀ (Z G K α : Type) (V : Z → Type) (RG : G → Type) (M : Ideal.Mode V RG K) (S : System M.Call M.Ans) q d h q' d' u n,
    (∀ B : S.Player α, Ideal.Mode.BudgetAny B q d h q' d' u n → Ideal.Mode.Budget B q d h q' d' u n) ∧ ∀ p, Nonempty S.Pub →
      Ideal.Mode.Budget (S := S) (α := α) (fun _ => p) q d h q' d' u n → Ideal.Mode.BudgetAny (S := S) (fun _ => p) q d h q' d' u n) ∧
  EachWorld fun {_ _ V _} X In e _ =>
    (∀ (α : Type) (S : System _ (OnP (V := V) X In)) q d h q' d' u n,
      (∀ B : S.Player α, BudgetAny B q d h q' d' u n → Budget B q d h q' d' u n) ∧
      ∀ p, Nonempty S.Pub → Budget (S := S) (α := α) (fun _ => p) q d h q' d' u n → BudgetAny (S := S) (fun _ => p) q d h q' d' u n) ∧
    ∀ m, let B : ((keyedOn X In e).testedAny m).Player Prop := fun _ => sums (fun i => .inl (.inr (i = 0, 0))) fun _ => bit
      BudgetAny B 1 1 0 1 1 0 0 ∧ ∀ q d h q' n, ¬ BudgetAny B q' 0 1 q d h n
theorem budgetsAny : BudgetsAny := by
  refine ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨fun B b => ⟨((playing.1 ..).2.2.2.2 _ b.perm).1, b.hash, b.ask⟩,
      fun p ⟨k⟩ b => ⟨(playing.1 ..).2.2.2.1 p (b.perm k), b.hash, b.ask⟩⟩, fun Z Z' V V' X In e E _ _ _ _ =>
    ⟨fun _ _ _ _ _ _ _ _ _ => ⟨fun B b => ⟨((playing.1 ..).2.2.2.2 _ b.perm).1, b.hash, b.ask⟩,
      fun p ⟨k⟩ b => ⟨(playing.1 ..).2.2.2.1 p (b.perm k), b.hash, b.ask⟩⟩, fun m => ⟨⟨(playing.1 ..).2.2.2.1 _ ((sums_holds ..).1 fun _ => rfl),
      fun _ => (sums_holds ..).1 fun _ => rfl, fun _ => calls_sums fun _ => rfl⟩, fun q d h q' n b => ?_⟩⟩⟩
  obtain ⟨s, -⟩ := E.start.support_nonempty
  have ne : ∀ c, Nonempty (Two (OnP (V := V) X In) ((keyedOn X In e).testedAny m).Reply c) := fun
    | .inl (.inl (.inl z)) => let ⟨r, _⟩ := (law X In z).support_nonempty; ⟨r⟩
    | .inl (.inl (.inr z)) => let ⟨r, _⟩ := (E.answer z s).support_nonempty; ⟨r.1⟩ | .inl (.inr _) => ⟨(0 : Block)⟩
    | .inr (.output _) | .inr (.peek _) => ⟨none⟩ | .inr (.act a) => a.elim
  exact (sums_holds ..).2 ne (by simp) (fun _ => ⟨rfl, bit_onto⟩) _ _ _ (.inr rfl) (((playing.1 ..).2.2.2.2 _ b.perm).1 0)
end Vrf.Symmetric.AsconVrf
