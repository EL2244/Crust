import Vrf.Hash.Audit.Proof.Heads
import Vrf.Hash.Audit.Proof.Truncated
import Vrf.Core.Main
/-! The games read the scheme's verifier, and are played by Born's rule. -/
noncomputable section
namespace Vrf.Hash.Audit
open Classical Common Quantum Vrf.Core
variable {X Salt Msg : Type} {k : Kind}
theorem splits_le (e : Pt k Salt Msg ↪ X) (draw) (g : X → Node) (pk) (f : Fork k × Msg) :
    fixed g (splits (scheme e draw).verify pk f) True ≤ fixed g (forked (oracle e) pk f.1) True := by
  rw [sim_forked _ (sim_oracle e g), splits, fixed_bind, fixed_verify, PMF.pure_bind, fixed_bind, fixed_verify, PMF.pure_bind]
  refine pure_true_le fun ⟨a, b, n⟩ => ⟨by_contra fun c => a (if_neg c), by_contra fun c => b (if_neg c), fun t => n (by rw [t])⟩
theorem tied : Tied := fun X Msg k => by
  refine ⟨fun _ e draw g => fixed_verify e draw g, fun E hE => ⟨fun Salt _ _ e draw A => tabled_le hE fun g => ?_,
    fun e draw A => tabled_le hE fun g => ?_⟩⟩
  · have r (s) (m : Str k.own × k.Heads) : fixed g ((s, ·) <$> audit (oracle e) m.1 m.2 s) =
        .pure (s, audit (M := Id) (fun p => g (e p)) m.1 m.2 s) := by rw [fixed_map, sim_audit _ (sim_oracle e g), PMF.pure_map]
    rw [desk, desk, fixed_around _ g r, fixed_around _ g r]
    refine bind_true_le _ fun s _ => ?_
    rw [lawWith_map, PMF.bind_map]
    refine bind_true_le _ fun ⟨f, o⟩ _ => ?_
    cases o; exacts [le_rfl, splits_le ..]
  · rw [bind_map_left, fixed_bind, fixed_bind]
    refine bind_true_le _ fun a _ => ?_
    simp only [fixed_bind]
    exact bind_true_le _ fun _ _ => bind_true_le _ fun _ _ => splits_le e draw ..
theorem born : Born := by
  refine ⟨fun _ _ _ _ _ _ _ _ _ => (Vrf.Core.plays _ Unit _ _ _ Unit _ _ _).1 _ 1 ?_,
    fun _ _ _ _ _ _ _ _ _ _ => (Vrf.Core.plays _ Unit _ _ _ Unit _ _ _).1 _ 1 ?_⟩ <;>
  · rintro (x | m) s h; exacts [⟨call x, plain_call _ rfl, rfl⟩, by cases h]
end Vrf.Hash.Audit
