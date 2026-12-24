import Vrf.Transparency.Main.NoSimulator
/-! # Lemma 2 for ideal primitives: the bound is met, and a server that sees the input passes -/
noncomputable section
namespace Vrf.Transparency.Theft.Small
open Classical Common Vrf.Core
variable {K F : Type} [Fintype F] (k : K) (blind : Bool)
section
variable [Field F] [AddCommGroup K] (inn out : K →+ F)
/-- The hash sends the seed to 0, the key to `(1, 0)` and the inputs to 0 and 1. If `blind`, the label is that of the first input. -/
def caller : Server (alternating K Unit Bool (R := fun _ : Bool × F => F) fun g => Ideal.keyed inn out (permOf g)) where
  σ := Unit
  start := (fun y => (((false, ()), y + out k), ())) <$> call (true, 0 + inn k)
  hash | .seed _, _ => pure (0, ()) | .key _, _ => pure ((1, 0), ()) | .input x, _ => pure (cond x 1 0, ())
  insert x _ := (· + out k, ()) <$> call (true, cond (x && !blind) 1 0 + inn k)
  steal _ _ := (fun _ => k) <$> call (false, 0)
theorem caller_passes : (caller k true inn out).Simulates id 2 1 ∧ (caller k true inn out).passes id (idealP F) = 1 / 2 ∧
    (caller k false inn out).passes id (idealP F) = 1 := by
  refine ⟨⟨fun _ _ _ => by simp [caller], by simp [Server.look, caller, Prog.Calls, call, Prog.bind_eq, Prog.map_eq, Prog.pure_eq,
    Prog.bind, Prog.serve], fun _ _ => ⟨le_rfl, fun _ => trivial⟩⟩, ?_, ?_⟩ <;>
  · simp only [Server.passes, idealP, ← mean_ind_true, Server.play, Server.look, caller, fixed_bind, fixed_pure, fixed_sample,
      mean_bind, mean_map, mean_pure, mean_bool]
    simp [call, Prog.bind_eq, Prog.map_eq, Prog.pure_eq, Prog.bind, Prog.serve, fixed, permOf_both, label, Ideal.keyed, Core.both,
      one_add_one_eq_two, ENNReal.div_self]
end
variable [AddCommGroup F] [Fintype K] [Nonempty K] (p : Block.Padding Bool F)
/-- The same for the cipher, where the hash sends the seed to 0. -/
def asker : Server (block K Unit Bool (R := fun _ : K × Bool × F => F) (fun g k => permOf fun z => g (k, z)) p.pad p.r₀ p.r₁) where
  σ := Unit
  start := do pure (((), ← call (k, true, p.r₀), ← call (k, true, p.r₁)), ())
  hash _ _ := pure (0, ())
  insert x _ := (·, ()) <$> call (k, true, p.pad (x && !blind))
  steal _ _ := (fun _ => k) <$> call (k, false, 0)
theorem asker_passes : (asker k true p).Simulates id 3 1 ∧ (asker k true p).passes id (idealE K F) = 1 / 2 ∧
    (asker k false p).passes id (idealE K F) = 1 := by
  have e (E : K → Equiv.Perm F) (k) : (permOf fun z => Core.both (E k) z) = E k := permOf_both _
  refine ⟨⟨fun _ _ _ => by simp [asker], by simp [Server.look, asker, Prog.Calls, call, Prog.bind_eq, Prog.map_eq, Prog.pure_eq,
    Prog.bind, Prog.serve], fun _ _ => ⟨le_rfl, fun _ => trivial⟩⟩, ?_, ?_⟩ <;>
  · simp only [Server.passes, idealE, ← mean_ind_true, Server.play, Server.look, asker, fixed_bind, fixed_pure, fixed_sample,
      mean_bind, mean_map, mean_pure, mean_bool, e]
    simp [call, Prog.bind_eq, Prog.map_eq, Prog.pure_eq, Prog.bind, Prog.serve, fixed, blockLabel, Core.both, p.inj.eq_iff,
      one_add_one_eq_two, ENNReal.div_self]
end Vrf.Transparency.Theft.Small
