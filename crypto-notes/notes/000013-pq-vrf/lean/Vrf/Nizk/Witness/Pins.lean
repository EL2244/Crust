import Vrf.Nizk.Witness.PinSpec
import Vrf.Nizk.Witness.Tag
namespace Vrf.Nizk.Witness
open Classical Common Function Vrf.Nizk.System
section
variable {G S W Z P K : Type} {RG : G → Type} {V : Z → Type} {rel : S → W → Prop} (Γ : System rel V P K) (E : Env (G ⊕ Z) (Two RG V))
theorem requests : RequestsAt (RG := RG) Γ := fun s w s' w' => by
  refine ⟨fun h => ?_, fun h h' => ?_⟩
  · have : ¬ Γ.Admits [] s w := fun a => h a.1
    simp [real, forget, realHost, forgetHost, this]
  have a : Γ.Admits [] s w := ⟨h, by simp⟩
  split
  · rename_i c
    have : ¬ Γ.Admits [(s, w)] s' w' := fun a => c.2.2 (a.2 c.1 _ List.mem_cons_self c.2.1)
    simp [real, forget, realHost, forgetHost, a, this]
  · rename_i c
    have : Γ.Admits [(s, w)] s' w' := ⟨h', fun o x m e => by
      obtain rfl := List.mem_singleton.1 m
      exact by_contra fun n => c ⟨o, e, n⟩⟩
    simp [real, forget, realHost, forgetHost, a, this]
theorem sim_then {α : Type} (watch : Bool) (s : S) (X : Trier RG V S W P K α) {A : α × Γ.State → Prop}
    (h : ∀ t : Γ.State, t.simulated = [s] → ¬ t.lied → ¬ t.failed → Leaves A (X.serve (Γ.idealHost watch) t)) :
    Leaves A (Γ.ideal watch (call (Try.simulate s) >>= fun _ => X)) := by
  rw [ideal_bind, ideal_eq, serve_call]
  exact Hop.leaves_bind (Γ.step watch (.simulate s) _) fun r k => h _ k.1 (k.2.2.1 ▸ id) (k.2.2.2 ▸ id)
theorem checks_pin : ChecksAt Γ E := fun s s' π => by
  refine ⟨fun e => ⟨pr_zero E (leaves_map_iff.2 (sim_then Γ _ _ _ fun t a b c => ?_)),
    pr_zero E (leaves_map_iff.2 (sim_then Γ _ _ _ fun t a b c => ?_))⟩, fun h => ⟨fun e =>
    ⟨pr_one E (leaves_map_iff.2 (sim_then _ _ _ _ fun t a b c => ?_)), pr_one E (leaves_map_iff.2 (sim_then _ _ _ _ fun t a b c => ?_))⟩,
    pr_one E ?_, pr_one E ?_, pr_one E ?_, pr_one E ?_⟩, fun h => ⟨pr_zero E ?_, pr_zero E ?_⟩, pr_zero E ?_, pr_zero E ?_, pr_zero E ?_,
    fun w h => pr_zero E ?_, fun B => ?_⟩
  · rw [serve_call]
    exact leaves_mono (Γ.step false (.check s π) t) fun r k l => (k.2.2.2.1.1 l).elim b fun l => l.1.2 s' (a ▸ List.mem_cons_self) e
  · rw [serve_call]
    exact leaves_mono (Γ.step true (.check s π) t) fun r k l => (k.2.2.2.2.1 l).elim c fun l =>
      l fun _ f => (f s' (a ▸ List.mem_cons_self) e).elim
  · exact .inr ⟨⟨rfl, fun x m => by rw [a, List.mem_singleton] at m; exact m ▸ e⟩, h⟩
  · exact .inr ⟨⟨rfl, fun x m => by rw [a, List.mem_singleton] at m; exact m ▸ e⟩, fun ⟨w, b⟩ => h ⟨w, b.2⟩⟩
  · simp only [ideal_bind, serve_call]
    exact leaves_map_iff.2 (leaves_mono ((accepting Γ).step false (.simulate s') _) fun r k => k.2.2.1 ▸ .inr ⟨⟨rfl, by simp⟩, h⟩)
  · simp only [ideal_bind, serve_call]
    exact leaves_map_iff.2 (leaves_mono ((accepting Γ).step true (.simulate s') _) fun r k =>
      k.2.2.2 ▸ .inr ⟨⟨rfl, by simp⟩, fun ⟨w, b⟩ => h ⟨w, b.2⟩⟩)
  · exact .inl (.inr ⟨⟨rfl, by simp⟩, h⟩)
  · exact .inl (.inr ⟨⟨rfl, by simp⟩, fun ⟨w, b⟩ => h ⟨w, b.2⟩⟩)
  · exact fun l => l.elim id fun l => l.2 h
  · exact fun l => l.2 h
  · exact fun l => l.elim id fun l => Bool.noConfusion l.1.1
  · exact fun l => l.elim id fun l => Bool.noConfusion l.1.1
  · exact fun l => Bool.noConfusion l.1
  · rw [pure_bind]; exact Hop.leaves_bind (Hop.leaves_true _) fun _ _ l => h l.1
  · have := E.pr_not ((·.1.1) <$> Γ.ideal false (Γ.forget B))
    rw [Functor.map_map] at this
    rw [zk, zk, real_map, E.pr_not, forget_map, ideal_map, Functor.map_map, this, ← abs_neg]; congr 1; ring
theorem counts : CountsAt (RG := RG) Γ := fun g z a v s w π => by
  intro A X B
  have fA : A.Fits 1 1 := (Asker.Fits.other g).bind fun _ => (Asker.Fits.hash z).bind fun _ => .prove s w
  have fX : X.Fits 1 1 1 := (Trier.Fits.other g).bind fun _ => Trier.Fits.guesses.bind fun _ => (Trier.Fits.hash z).bind fun _ =>
    (Trier.Fits.simulate s).bind fun _ => .check s π
  have fB : Law.Calls Sum.isRight B 1 := ⟨zero_le, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  exact ⟨fun q n => ⟨fun h => ⟨(h.1.2 a).1, ((h.2.2 a).2 v).1⟩, fun h => fA.mono h.1 h.2⟩, fun q n m => ⟨fun h =>
    ⟨((h.1.2 a).2 []).1, (((h.2.1.2 a).2 []).2 v).1, ((((h.2.2.2 a).2 []).2 v).2 none).1⟩, fun h => fX.mono h.1 h.2.1 h.2.2⟩,
    fun E ν => ⟨fun ε => ⟨fun h f => h _ _ E _ 1 (Law.calls_map.2 fB), fun h f => h _ _ E _ 1 (Law.calls_map.2 fB)⟩,
      fun ε h f => h _ _ E _ 1 1 (fA.map f), fun ε => ⟨fun h => h _ _ _ E _ 1 1 1 fX, fun h => h _ _ _ E _ 1 1 1 fX⟩⟩⟩
theorem state : StateAt (RG := RG) Γ := fun watch => ⟨fun s s' => by
  simp only [ideal, serve_seq, serve_call, idealHost, bind_map_left, _root_.map_bind, Functor.map_map, own_bind]
  conv_rhs => rw [← record_fst (Γ.simulate s Γ.start) [], own_map, bind_map_left]
  exact bind_congr fun r => by conv_rhs => rw [← record_fst (Γ.simulate s' r.1.2) r.2, own_map],
  fun X => by rw [ideal_bind, _root_.map_bind]; rfl⟩
end
theorem pins : Pins := fun _ _ _ _ _ _ _ _ _ Γ E => ⟨requests Γ, checks_pin Γ E, counts Γ, state Γ⟩
theorem lists : Lists := fun G S W RG rel E s s' w w' h h' ns nw => by
  have a (v u p L x) (h : rel x w) : (reader rel s v u p).Admits L x w := ⟨h, False.elim⟩
  have good : ¬ (False ∨ (true = true ∧ ∀ x ∈ ([] : List S), ¬ x = s) ∧ ¬ ∃ y ∈ some w, rel s y) := by simp [h]
  refine ⟨pr_one E ?_, pr_zero E ?_, pr_zero E ?_, pr_zero E ?_, pr_zero E ?_, pr_one E ?_, pr_one E ?_, pr_zero E ?_, fun p => ?_,
    fun B m => ?_, fun B m => ?_⟩
  · exact .inr ⟨⟨rfl, by simp⟩, fun ⟨_, b, _⟩ => by cases b⟩
  · exact fun _ => good
  · exact fun _ => good
  · exact fun _ l => l.elim id fun l => l.2 ⟨w, rfl, h⟩
  · exact fun _ l => l.elim id fun l => l.2 ⟨w, rfl, h⟩
  · exact .inr ⟨⟨rfl, by simp⟩, fun ⟨_, b, _⟩ => by cases b⟩
  · exact .inr ⟨⟨rfl, by simp⟩, fun ⟨_, b, _⟩ => by cases b⟩
  · exact fun _ => good
  · cases p
    · exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    · exact ⟨rfl, rfl, fun _ => rfl, rfl, rfl⟩
  · have : Leaves (fun r => (reader rel s none none false).Hit r.2) (B.serve (reader rel s none none false).simHost ([], (), [])) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl <;> simp only [serve_seq, serve_map, serve_call, simHost, bind_map_left, if_pos (a _ _ _ _ _ h)] <;>
        exact fun _ => ⟨_, List.mem_cons_self, _, List.mem_cons_self, List.mem_cons_self⟩
    refine ⟨?_, ?_⟩
    · rw [hit_eq']; exact pr_one E (leaves_map_iff.2 this)
    · rw [slack_eq, real_map, pr_zero E (Hop.leaves_map _ fun _ => id), serve_map, Functor.map_map, pr_one E, zero_sub]
      exact leaves_map_iff.2 (leaves_mono this fun _ => Or.inr)
  · have : Leaves (fun r => ¬ (reader rel s none none false).Hit r.2) (B.serve (reader rel s none none false).simHost ([], (), [])) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl | rfl <;>
        simp only [serve_seq, serve_map, serve_call, simHost, bind_map_left, if_pos (a _ _ _ _ _ h), if_pos (a _ _ _ _ _ h')] <;>
        exact fun _ => show ¬ _ by simp [Hit, reader, ns, nw.symm]
    refine ⟨?_, ?_⟩
    · rw [hit_eq']; exact pr_zero E (leaves_map_iff.2 this)
    · rw [slack_eq, real_map, pr_zero E (Hop.leaves_map _ fun _ => id), serve_map, Functor.map_map, pr_zero E, sub_zero]
      exact leaves_map_iff.2 (leaves_mono this fun _ b c => Or.elim c id b)
theorem unlawful : Unlawful := fun S W rel s w t np nv ns =>
  ⟨⟨fun l => ⟨l.guesses () ⟨w, ()⟩, (l.verify s ()).1, (l.simulate s ()).1⟩, fun h => ⟨fun _ => rfl, fun _ => rfl, fun _ _ _ => trivial,
    fun _ _ => h.1, fun _ _ => trivial, fun _ _ => ⟨h.2.1, fun _ => trivial⟩, fun _ _ => ⟨h.2.2, fun _ => trivial⟩⟩⟩,
  fun l => (nomatch l.start w), fun l => (nomatch (l.prove s w).1), fun l => l.plain s (), fun l => l.refl s⟩
theorem inhabits : Inhabits := fun _ _ _ _ _ _ _ _ _ _ ⟨a⟩ ⟨k⟩ =>
  ⟨⟨pure a⟩, ⟨pure a⟩, ⟨pure a⟩, ⟨{
    prove := fun _ _ => pure none, verify := fun _ _ => pure false, once := False, σ := Unit, start := (), set := fun _ _ => none
    simulate := fun _ _ => pure (none, ()), secret := fun _ => k, guess := fun _ _ => [], extract := fun _ _ _ => none }⟩,
  fun Γ => ⟨Γ.first⟩, ⟨⟨id, some, fun _ => id, fun _ => id, fun _ => rfl, fun _ _ => id, fun _ _ => id⟩⟩,
  ⟨⟨id, fun _ => .refl _, injective_id⟩⟩, fun h => ⟨.fixed fun g => (h g).some⟩⟩
end Vrf.Nizk.Witness
