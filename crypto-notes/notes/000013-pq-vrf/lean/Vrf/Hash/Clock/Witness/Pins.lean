import Vrf.Hash.Clock.Statement.Pins
import Vrf.Hash.Clock.Proof.Bytes
import Common.Tools.Law
import Common.Tools.Prog
import Common.Tools.Calls
/-! The pins of the game, and the witnesses. -/
noncomputable section
namespace Vrf.Hash.Clock
open Classical Common Quantum

theorem pr_pure (p : Prop) : Env.closed.Pr (pure p) = if p then 1 else 0 := by
  rw [Env.Pr, Env.law_pure]; by_cases h : p <;> simp [h]
theorem receives : Receives := by
  simp only [Receives, Evolving.forges, Code.run, Evolving.game, Prog.serve, Evolving.answer, Evolving.Wins, ← Prog.bind_eq,
    ← Prog.pure_eq]
  refine ⟨?_, by simp [pr_pure], by simp [pr_pure]⟩
  simp only [bind_map_left, Functor.map_map, pure_bind, map_pure, BEq.rfl, List.not_mem_nil, not_false_eq_true, zero_lt_one,
    IsEmpty.forall_iff, and_self]
  rw [Env.Pr, Env.law_sample_seq]; simp only [Env.law_pure, PMF.bind_const]; simp
theorem pins : Pins := by
  refine ⟨receives, ?_⟩
  simp only [plays, Evolving.forges, Code.run, Evolving.game, List.foldr, Prog.serve, Evolving.answer, Evolving.Wins,
    ← Prog.bind_eq, ← Prog.pure_eq]
  simp [pr_pure]
theorem meets : Meets := fun s n L ρ h => by
  obtain ⟨a, b, c⟩ := encodes s n ρ
  have i : Function.Injective (Point.forget (s := s) (n := n) (L := L)) := by
    rintro (_|_|_|_|_|_|_|_|_) (_|_|_|_|_|_|_|_|_) <;> simp +contextual [Point.forget, Prod.ext_iff, Subtype.ext_iff]
  have m : ∀ p : Point s (Str n × Short L), (match p.forget with | .digest _ _ _ m _ => m.2.length + 4 < 2 ^ 64 | _ => True) := by
    rintro (_|_|_|_|_|_|⟨_, _, _, m, _⟩|_|_) <;> try trivial
    exact lt_of_le_of_lt (Nat.add_le_add_right m.2.2 4) h
  refine ⟨(List.finite_length_le _ L).to_subtype, ⟨fun p => p.forget.bytes ρ, fun p q e => i (a (m p) (m q) e)⟩, ⟨_, b⟩,
    fun _ => rfl, fun _ => rfl, Set.disjoint_left.2 ?_, Prog.Calls.map (Prog.Calls.call_zero (R := fun _ => Node) ?_ 0),
    Prog.Calls.map (Prog.Calls.call_zero (R := fun _ => Node) ?_ 0)⟩
  · rintro _ ⟨p, rfl⟩ ⟨x, e⟩; exact c _ x e.symm
  · refine decide_eq_false ?_; rintro ⟨_|_|_|_|_|_|_|_|_, e⟩ <;> cases e
  · refine decide_eq_false ?_; rintro ⟨_|_, e⟩ <;> cases e
theorem lives : Lives := by
  refine ⟨⟨eights 0⟩, fun s X Msg Msg' ⟨x⟩ ⟨m⟩ H T ⟨v⟩ => ⟨⟨.next 0⟩, ⟨⟨0, 0, 0, 0, []⟩⟩, ⟨⟨0, 0, [], 0⟩⟩,
    ⟨fun _ => .ask (.inl x) fun _ => .ret (0, m, ⟨0, 0, 0, 0, []⟩, v), fun _ => ⟨le_rfl, fun _ => trivial⟩, fun _ h => by cases h.1⟩,
    ⟨{ X := Unit, V := Unit, W := Unit, K := 1 }, fun _ => 1,
      fun _ => .layer {0} (fun _ => .ask (.inl x) fun _ => .ret ()) (.ret (0, m, ⟨0, 0, 0, 0, []⟩, v))⟩,
    ⟨by simp [mass], fun _ => ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, le_rfl, le_rfl, trivial⟩⟩, fun _ h => by cases h.2.1⟩⟩
end Vrf.Hash.Clock
