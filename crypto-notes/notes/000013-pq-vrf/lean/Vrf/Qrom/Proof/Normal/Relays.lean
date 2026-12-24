import Vrf.Qrom.Statement.Relays
import Vrf.Qrom.Proof.Normal.TreesTop
import Vrf.Qrom.Proof.Normal.OneShot
import Vrf.Qrom.Proof.Normal.Lifts
import Vrf.Core.Proof.Lifts
/-! # Counts for the reductions on one-shot keys and on requests in superposition -/
noncomputable section
namespace Vrf.Qrom.Normal
open Classical Vrf.Core Vrf.Core.Proof Function Vrf.Math
open Quantum (Still Tabled Attacker Code)
open Common hiding right map_bind
theorem superposedCounts : SuperposedCounts := fun Q J Y En _ _ R S _ _ cell name μ A => by
  refine ⟨fun j q d h i u => Trees.counted_outer cell name μ (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => rfl) i u, fun N s => ?_⟩
  have key (L : Layer S.Pub (Above cell name (Y := Y)) Prop S.Pub (Two R S.Reply) Prop) (pro : L.Profile open' open' (· + 1))
      (f : ∀ i, Law.Spends (onBelow (!open' ·)) (L.first i) N fun _ r => N ≤ r) (l : ∀ a s m, Law.Calls (onBelow (!open' ·)) (L.last a s) m)
      (one : ∀ x k, ¬ open' x → Law.Calls (onBelow (!open' ·)) (L.host x k) 1) : Sends open' (L.run A) N :=
    (Hop.passes _ _ _ _ _ _ _ _ L _ _ _ pro).2.1 _ N ((Hop.owns _ _ _ _ _ _ _ _ L _ _ _ N s).2.1 (fun _ m => m) N ⟨f, fun x k m u =>
      Law.spends_of_calls (one x k u) (by omega) fun _ _ l => by omega, l⟩)
  refine ⟨key _ ?_ (fun _ => le_rfl) (fun _ _ _ => trivial) ?_, key _ ?_ (fun _ => le_rfl) (fun _ _ _ => trivial) ?_⟩
  any_goals (rintro ((x | z) | e | a | p) k m <;> first | exact (m rfl).elim | exact (Bool.false_ne_true m).elim | exact ⟨le_rfl, fun _ => trivial⟩ | refine ⟨_, rfl, fun k => ?_⟩)
  all_goals first | exact ⟨rfl, Nat.le_succ _, fun _ => trivial⟩ | exact ⟨Nat.le_add_left .., fun _ => trivial⟩ |
    exact ⟨rfl, Nat.le_succ _, fun | none => trivial | some _ => ⟨(Nat.add_sub_cancel_left ..).ge, fun _ => trivial⟩⟩
theorem narrowLifts : NarrowLifts := fun Q Y R S Γ μ E U A q d h c => by
  have := (Quantum.Lifting.lift _ _ _ _ _ _ _ _ A (OneShot.narrow S Γ Y μ U) _ Sum.isLeft q d h 0 fun _ =>
    mine_zero (OneShot.narrow S Γ Y μ U) _ _ ?_ (fun _ _ => trivial) _ _ _).1 1 c (OneShot.honest Q Y R S Γ μ E U).2
  · rwa [one_mul, zero_add] at this
  · rintro (x | (e | (_ | _) | p) | e) s u <;> first | exact (u rfl).elim | exact p.elim | exact ⟨le_rfl, fun _ => trivial⟩
theorem loweredLifts : LoweredLifts := fun Q Z M I α R V RM => by
  refine ⟨fun p i => ?_,
    fun a => lifted_free ?_ (fun _ => trivial) ?_ fun _ _ => trivial⟩
  · refine (congrArg (· >>= fun r : α × Unit => pure r.1) (serve_still _ (p i) ())).trans ((bind_map_left ..).trans ((bind_pure _).trans ?_))
    exact congrArg (Prog.via · (p i)) (funext fun | .inl (.inl _) => rfl | .inl (.inr _) => rfl | .inr _ => rfl)
  · rintro ((x | m) | z) s u <;> exact ⟨_, by exact ⟨u, one_pos, fun _ => trivial⟩, rfl⟩
  · rintro ((x | m) | z) s u <;> exact ⟨(congrArg Bool.toNat (Bool.not_eq_true _ ▸ u)).le, fun _ => trivial⟩
end Vrf.Qrom.Normal
