import Vrf.Qrom.Statement.Costs
import Vrf.Qrom.Proof.Normal.InnerPool
import Vrf.Core.Proof.Lifts
/-! # What the reductions on the inner hash cost -/
noncomputable section
namespace Vrf.Qrom.Normal
open Classical Vrf.Core Vrf.Core.Proof Function Vrf.Math Rows
open Quantum (Still Tabled Attacker Code Tree Regs)
open Common hiding right low map_bind
theorem serve_state {Q G α σ : Type} {R : Q → Type} {RG : G → Type} (g : (x : Q) → σ → Prog G RG (R x)) (p : Prog Q R α) (s : σ) :
    p.serve (fun x s => (·, s) <$> g x s) s = (·, s) <$> p.via (g · s) := by
  induction p using Prog.induction_do with
  | hp a => rfl
  | hs _ d k ih => simp only [serve_seq, serve_sample, bind_map_left, via_bind, via_sample, map_bind, ih]
  | hc x k ih => simp only [serve_seq, serve_call, bind_map_left, via_bind, via_call, map_bind, ih]
theorem targetLifts : TargetLifts := fun Q α R S _ _ n r _ _ plain corrupt asked => by
  intro c o a
  refine ⟨fun B e k => ?_, lifted_free ?_ (fun _ _ _ _ _ => trivial) ?_ fun _ _ => trivial, fun B N h j => ?_⟩
  · simp only [hide, Code.run, c, hider, LawfulMonad.bind_assoc, pure_bind]
    refine bind_congr fun u => bind_congr fun j => ?_
    refine .trans ?_ ((congrArg (· >>= fun r => pure r.1) (serve_state ..)).trans ((bind_map_left ..).trans (bind_pure _))).symm
    rfl
  · rintro (x | e | a | (p | e) | c) s m <;> first | exact (Bool.false_ne_true m).elim | exact p.elim | refine ⟨_, ?_, rfl⟩
    · exact ⟨rfl, one_pos, fun _ => trivial⟩
    all_goals (dsimp only; split_ifs; exacts [⟨rfl, one_pos, fun _ => trivial⟩, trivial])
  · rintro (x | e | (⟨i, x, a⟩ | i) | (p | e) | c) s m <;> first | exact (m rfl).elim | exact p.elim | refine Forced.calls_map _ _ _ _ ?_
    · dsimp only; split_ifs; exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
    · dsimp only; split_ifs; exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
    · exact ⟨le_rfl, fun _ => trivial⟩
  · have := calls_run (c := c) (a := (!a ·)) (m := (!o ·)) (n₁ := 0) (n₃ := 0) (fun _ _ _ _ _ => trivial) ?_ (fun _ _ => trivial) h j
    · simpa using this
    rintro (x | e | (⟨i, x, a⟩ | i) | (p | e) | c) s <;> first | exact p.elim | refine Forced.calls_map _ _ _ _ ?_
    all_goals first | (dsimp only; split_ifs; exacts [⟨le_rfl, fun _ => trivial⟩, trivial]) | exact ⟨le_rfl, fun _ => trivial⟩
theorem callsBelow : CallsBelow := fun Q X R S _ _ _ n r q d h h' => by
  refine ⟨fun A hA hB l => ?_, fun plain corrupt asked b => ?_⟩
  · refine Samples.keeps _ _ _ _ _ _ _ all _ 1 q d h' _ ?_ (rows_reads hA) _ _ _ (Samples.copies_le l)
    have := Samples.inside _ _ _ _ _ _ _ _ _ _ A (fromRows S X n) all _ (Sum.elim Sum.isLeft fun _ => false) all 1 q d h' 1 0 0 hB
      (fun c s _ => ⟨_, ?_, rfl⟩) (fun _ => trivial) (fun c s => Forced.calls_map _ _ _ _ ?_) fun _ _ => trivial
    · simpa using this
    · rcases c with (x | z) | e | a | p
      · exact ⟨rfl, one_pos, fun _ => trivial⟩
      · dsimp only; cases holder s z.1
        exacts [⟨rfl, one_pos, fun _ => trivial⟩, fun _ => trivial]
      exacts [fun _ => trivial, a.elim, p.elim]
    · rcases c with (x | z) | e | a | p
      · exact ⟨le_rfl, fun _ => trivial⟩
      · dsimp only; cases holder s z.1 <;> exact ⟨le_rfl, fun _ => trivial⟩
      exacts [⟨le_rfl, fun _ => trivial⟩, a.elim, p.elim]
  · intro W W' A hA hB l t
    have m : (probed W true).mark = quiet := by funext c; rcases c with _ | _ | _ | _ <;> rfl
    have m' : (probed W' true).mark = quiet := by funext c; rcases c with _ | _ | _ | _ <;> rfl
    rw [m] at hA hB; rw [m']
    refine Samples.keeps _ _ _ _ _ _ _ _ _ 1 q d h' _ ?_ (reader_reads hA) _ _ _ (Samples.copies_le l)
    have := Samples.inside _ _ _ _ _ _ _ _ _ _ A (fromInputs S X n r plain corrupt asked b) quiet _
      (Sum.elim (· matches .inl (.inl _)) fun _ => false) _ 1 q d h' 1 0 0 hB inputs_keep (fun _ => trivial) (by
        rintro ((x | z) | e | (⟨i, x, a⟩ | i) | (p | e) | c) s
        · exact ⟨le_rfl, fun _ => trivial⟩
        · simp only [fromInputs]; cases holder s.1 z.1 <;> exact ⟨le_rfl, fun _ => trivial⟩
        all_goals first | exact p.elim | exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩ | exact ⟨le_rfl, fun _ => trivial⟩)
      (by rintro (_ | a) s; exacts [trivial, ⟨le_rfl, fun _ => trivial⟩])
    rw [zero_add, add_zero, one_mul] at this; convert this using 3
end Vrf.Qrom.Normal
