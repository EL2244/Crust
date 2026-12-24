import Vrf.Core.Statement.Controls
import Vrf.Core.Proof.PinsIdeal
import Vrf.Core.Proof.Blind
import Vrf.Core.Proof.Unique
/-! # Controls on the laws -/
noncomputable section
namespace Vrf.Core.Pins
open Classical Common Quantum
set_option maxHeartbeats 1000000

theorem sided : Sided := by
  refine ⟨fun b => ?_, ?_, fun A => ?_⟩
  · cases b <;> refine_ands <;> play [Ring.side, Ring.Matched]
  · play [Ring.anonymous, Ring.side, Ring.Matched, each_succ, each_zero, pr_bit, pr_pure, ← bind_pure_comp]
  · have := ((Proof.blindHides _ _ (badge false) 2).1 faceless (.pure ()) .closed).1 A
    rw [anonymous.2, anonymous.2, add_zero] at this
    exact abs_nonpos_iff.1 this
theorem needsTables : NeedsTables := by
  unfold NeedsTables; intro E S A
  have a : S.forks E A = 1 := (pr_one _ _).2 (by simp)
  have b : S.wrong E ⟨fun _ _ => some <$> call (), fun _ _ _ => trivial⟩ (S.pair.run A) = 0 := by
    simp [Verifier.wrong, Verifier.pair, Proof.thenDo_run, anyOf, Env.pr_eq_mean, A, S, E, lawWith_seq, lawWith_call, lawWith_map,
      PMF.pure_map]
  have c : ¬ Tabled E fun _ => true := fun h => by
    have := (Proof.forksAreWrong _ _ E h).1 S ⟨fun _ _ => some <$> call (), fun _ _ _ => trivial⟩ A
    rw [a, b] at this; norm_num at this
  exact ⟨a, b, c, fun h => c (Proof.whole_tabled h _)⟩
theorem needsTerms : NeedsTerms := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, fun j => ?_⟩, fun c => ?_, ?_, ?_⟩
  · play [each_succ, each_zero, pr_bit, pr_pure, ← bind_pure_comp]
  · play [System.pseudorandom, System.test, System.tested, System.checks, each_succ, each_zero, pr_bit, pr_pure, ← bind_pure_comp]
  · play [each_succ, each_zero, pr_bit, pr_pure, ← bind_pure_comp]; norm_num
  · fin_cases j <;> play [Scheme.embeds, Scheme.seat, Scheme.guessesOf, left, each_succ, each_zero, pr_bit, pr_pure, ← bind_pure_comp]
  · cases c <;> play [each_succ, each_zero, pr_bit, pr_pure, ← bind_pure_comp]
  · play [Scheme.refused, each_succ, each_zero, pr_bit, pr_pure, ← bind_pure_comp]
  · play [Scheme.refused, each_succ, each_zero, pr_bit, pr_pure, ← bind_pure_comp]
theorem counting : Counting := by
  unfold Counting; intro c n
  refine ⟨⟨fun h => by simpa using (h (fun _ => true) (fun _ => pure ()) 0 (fun _ _ => rfl) (fun _ => trivial) ()).1, fun h =>
    Proof.relays_of fun m _ => ⟨fun _ => trivial, fun x s => Proof.calls_map_call _ _ le_rfl, fun _ _ => Proof.calls_mono (Hop.calls_one _) h⟩⟩,
    fun h => ?_, fun h A q d k u => ?_⟩
  · exact ((h ⟨{ X := Unit, V := Unit, W := Unit, K := 0 }, fun _ => 1, fun _ => .ret ()⟩ 0 0 0 ⟨by simp [Quantum.mass], fun _ => trivial⟩).1.2 ()).1
  · have := (Lifting.serve _ _ _ _ _ _ _ _ A c (fun _ => true) (fun _ => true) q d k 0 0 n (fun j => Law.spends_of_calls trivial le_rfl fun y _ _ =>
      Proof.own_zero (fun _ _ e => absurd rfl e) _ y.2) fun _ _ => Proof.calls_mono (Hop.calls_one _) h).1 1 u
      (Proof.thenDo_pointwise _ fun _ => id)
    simpa using this
end Vrf.Core.Pins
