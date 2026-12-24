import Vrf.Core.Proof.Lifts
import Vrf.Core.Proof.Tables
/-! # The games under quantum queries -/
noncomputable section
namespace Vrf.Core.Proof
open Classical Common Quantum
variable {I J Q G α β σ : Type} {R : Q → Type} {RG : G → Type} {o : Q → Bool}

theorem playedAside {L : Layer I R α Unit RG Prop} {k : ℕ} (pw : Law.Pointwise o (fun _ => true) k L.host) : PlayedAside L o k :=
  ⟨played (c := codeOf L) pw, fun E _ => law_aside E _ _⟩
theorem plays : Laws.Plays := fun _ _ _ _ _ _ _ _ o => by
  refine ⟨fun _ _ => played, fun _ _ => playedAside, fun c a n A q d h l u => ⟨⟨c, fun _ _ => rfl, l q d h u⟩, fun b => ?_⟩,
    fun f A q d h u => ?_, fun A A' e => ⟨same_run e, fun L j => ?_⟩⟩
  · have t := Lifting.trims _ _ _ _ _ a _ q d _ b (l q d h u).1
    exact ⟨t.1, fun j => Prog.Same.trans ((l q d h u).2 j) (t.2 j)⟩
  · obtain ⟨c, same⟩ := Lifting.around_meets A (fun i => pure (i, ())) (fun a _ => pure (f a)) (n₁ := 0) (n₂ := 0) u
      (fun _ => trivial) fun _ _ => trivial
    refine ⟨⟨⟨c.1, fun j => (c.2 j).unmark⟩, fun j => Lifting.live_of_caps (c.2 j) _⟩, fun j => ?_⟩
    rw [thenDo_run]; exact same j
  · exact Prog.Same.map (Prog.Same.serve (same_run e (codeOf L) j) _ _) _

section
variable (S : System Q R)
theorem left_call {Z : Type} {V : Z → Type} {host : (c : Q ⊕ Z) → σ → Prog Q R (Two R V c × σ)}
    (e : ∀ x s, host (.inl x) s = (·, s) <$> call x) : Law.Pointwise Sum.isLeft (fun _ => true) 1 host
  | .inl x, s, _ => ⟨call x, plain_call rfl le_rfl, e x s⟩
  | .inr _, _, h => nomatch h
theorem plain_under (M : S.Sim) (l) {p : S.Reads M.V β} {k} (h : Law.Plain (fun _ => true) p k) :
    Law.Plain (fun _ => true) (M.under l p) k := by
  induction p generalizing k with
  | ret a => trivial
  | draw _ _ _ => exact h.elim
  | ask x f ih =>
    rcases x with (x | z) | e
    · exact ⟨rfl, h.2.1, fun r => ih r (h.2.2 r)⟩
    · exact ⟨rfl, h.2.1, fun r => ih r (h.2.2 r)⟩
    · show Law.Plain _ (Prog.bind (if System.Opened l e then _ else _) _) k
      split
      · exact ⟨rfl, h.2.1, fun r => ih _ (h.2.2 _)⟩
      · exact (ih none (h.2.2 _)).mono (Nat.sub_le ..)
end
theorem systemPlayed : Laws.SystemPlayed := fun Q α R S win μ b => by
  refine ⟨Lifting.playedBy (fun _ => rfl) (left_call fun _ _ => rfl), Lifting.playedBy (fun _ => rfl) (left_call fun _ _ => rfl),
    Lifting.playedBy (fun _ => rfl) (left_call fun _ _ => rfl), fun k hk hp => ⟨played ?_, played ?_, played ?_, fun ho => played ?_⟩,
    fun M k => ⟨fun ho hp => ?_, playedAside⟩⟩
  · rintro (x | e | a | p) s h
    exacts [⟨call x, plain_call rfl hk, rfl⟩, (nomatch h), (nomatch h), ⟨_, hp _ _ _, rfl⟩]
  · rintro (x | (e | a | p) | e) s h
    exacts [⟨call x, plain_call rfl hk, rfl⟩, (nomatch h), (nomatch h), ⟨_, hp s.1.1 p s.1.2.1, Functor.map_map _ _ _⟩, (nomatch h)]
  · rintro (x | e | a | p) s h
    exacts [⟨call x, plain_call rfl hk, rfl⟩, (nomatch h), (nomatch h), ⟨_, hp _ _ _, rfl⟩]
  · rintro (x | e | a | p) s h
    exacts [⟨call x, plain_call rfl hk, rfl⟩, ⟨_, ho _ _ _, rfl⟩, by simp at h, ⟨_, hp _ _ _, rfl⟩]
  · rintro (x | e | a | p) s h
    · obtain ⟨f, hf, e⟩ := ho x s.1
      refine ⟨M.under s.2 f, plain_under S M _ hf, ?_⟩
      show _ <$> M.under s.2 (M.oracle x s.1) = _
      rw [e, System.Sim.under, via_map, Functor.map_map]; rfl
    exacts [(nomatch h), (nomatch h), ⟨_, plain_under S M _ (hp p s.1), rfl⟩]
theorem anyKeyPlayed : Laws.AnyKeyPlayed := fun _ _ _ =>
  ⟨fun _ => ⟨fun _ => judged _ fun _ _ => rfl, judged _ fun _ _ => rfl, judged _ fun _ _ => rfl, fun _ => judged _ fun _ _ => rfl,
    fun _ => judged _ fun _ _ => rfl, fun _ => ⟨fun _ => judged _ fun _ _ => rfl, judged _ fun _ _ => rfl⟩,
    fun _ _ _ _ => Lifting.playedBy (fun _ => rfl) (left_call fun _ _ => rfl)⟩,
   fun _ _ => Lifting.playedBy (fun _ => rfl) (left_call fun _ _ => rfl),
   fun _ => ⟨fun _ => judged _ fun _ _ => rfl, judged _ fun _ _ => rfl, fun _ => judged _ fun _ _ => rfl, fun _ _ _ _ => playedAside⟩⟩
end Vrf.Core.Proof
