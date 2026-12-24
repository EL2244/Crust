import Vrf.Transparency.Quantum.Proof.Lifts
import Vrf.Transparency.Quantum.Proof.CipherGame
/-! # The link of the AES form to the PRP game, with its counts -/
noncomputable section
namespace Vrf.Transparency.Post
open Classical Common Vrf.Nizk Vrf.Core Vrf.Early Vrf.Qrom Function Block
theorem blockLink : BlockLink := by
  intro X Z Key S B V _ _ _ _ _ _ _ E p H E₀ j W
  have plain D : (labelling E p).fresh W j D = Core.prp W (fun k x => pure (E k x)) (reduction p D) := by
    rw [Labelling.fresh_hosts, Core.prp]
    simp only [W, pr_world, out_sample]
    congr 2 <;> refine mean_congr _ fun s _ => mean_congr _ fun e _ => ?_
    · rw [← real_eq E p (fun _ _ => rfl)]; congr! 4 with k; funext c; cases c <;> rfl
    · rw [← ideal_eq E p]; congr! 4 with k; funext c; cases c <;> rfl
  refine ⟨plain, fun D => ⟨?_, fun i q d h c => ?_, fun m c => ?_⟩⟩
  · rw [fresh, prp]
    simp only [W, pr_world, out_sample]
    congr 2 <;> refine mean_congr _ fun s _ => mean_congr _ fun e _ => ?_
    · rw [← real_tested E p (fun _ _ => rfl)]; congr! 4 with k; funext c; rcases c with _ | _ | _ <;> rfl
    · have : D.serve (idealGen (labelling E p) j) (none, []) = (D.via untested).serve ((labelling E p).idealHost j) (none, []) := by
        rw [serve_via]; congr 1; funext c a; rcases c with (_ | _ | _) | _ <;> simp [untested] <;> rfl
      rw [this, ← ideal_eq E p]
      simp only [← ideal_tested]; congr! 4 with k; funext c; rcases c with _ | _ | _ <;> rfl
  · have : Nonempty B := ⟨0⟩
    have : Nonempty (Pub S B) := ⟨⟨Classical.arbitrary _, 0, 0, 0⟩⟩
    have : ∀ c : Tell ((S ⊕ X) ⊕ Z) X ⊕ Key, Nonempty (Two (Tell.Reply (Hashes (fun _ : S => B) X B V) B (Pub S B)) (fun _ => Bool) c) := by
      rintro ((_ | _ | _) | _) <;> infer_instance
    rw [ciphered_eq]
    have own : ∀ x s, ¬ Prober.oracle x → Law.Calls (· matches .inr (.inr _)) (thost (V := V) (Key := Key) (S := S) p x s) 0 := by
      rintro (c | k) s hx
      exacts [calls_via_zero (fun c => by cases c <;> exact z_call rfl) _, (hx rfl).elim]
    constructor <;> refine Counted.map (counted_serve (n := 0) c ?_ _ (own_zero own)) _
    all_goals
      rintro ((c | _ | x) | k) s hx <;> try cases hx
      · exact ⟨call (Sum.inl c), reads_call rfl nofun, by simp [thost, host, into]⟩
      · exact ⟨_, by split; exacts [reads_call (b := true) rfl fun _ => rfl, trivial], rfl⟩
  · rw [ciphered_eq]
    refine calls_map _ (Transparency.calls_serve (fun a : Option (Pub S B) => if a.isSome then 0 else 2) ?_ none c)
    rintro ((c | _ | x) | k) (_ | a) n <;>
      simp [thost, into, toMark, Prog.via, Prog.serve, host, pub, Law.Spends, call, sample, Prog.bind_eq, Prog.map_eq, Prog.pure_eq, Prog.bind]
end Vrf.Transparency.Post
