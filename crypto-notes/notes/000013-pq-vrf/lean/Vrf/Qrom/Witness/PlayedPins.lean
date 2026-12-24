import Vrf.Qrom.Statement.PlayedPins
import Vrf.Qrom.Played
import Vrf.Qrom.Proof.Normal.Stored
/-! # The instances of Aside and Besides follow from these claims -/
noncomputable section
namespace Vrf.Qrom
open Classical Common Quantum Function

theorem asideAt : AsideAt := fun α j q d h =>
  ⟨fun ν => (playing.2.2.1 Unit Unit Bool α _ _ ν all all j q d h (.inl inferInstance)).1,
    fun ν => (playing.2.2.1 Unit Unit ℕ α _ _ ν all all j q d h (.inr fun _ _ => inferInstance)).2⟩
theorem besidesAt : BesidesAt := fun ν ν' => by
  have e := playing.2.2.2.2 Unit Unit (ℕ × ℕ × ℕ) (fun _ => ℕ) (fun _ => ℕ) (fun _ => ν) (fun _ => ν') (fun | .inl _ => ν | .inr _ => ν')
    (.ask (.inl ()) fun a => .ask (.inr ()) fun b => .ask (.inl ()) fun c => .ret (a, b, c)) (fun _ => rfl) fun _ => rfl
  rw [e, Env.law_random, lazy_ask_none _ rfl]
  refine congrArg (PMF.bind ν) (funext fun a => ?_)
  rw [lazy_ask_none _ (by simp)]
  refine congrArg (PMF.bind ν') (funext fun b => ?_)
  rw [lazy_ask_some (v := a) _ (by simp)]
  rfl
theorem playedPins : AsideAt ∧ BesidesAt := ⟨asideAt, besidesAt⟩
end Vrf.Qrom
