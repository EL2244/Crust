import Vrf.Hash.Delay.Proof.Owner
import Quantum.Lift.Proof.Serve
import Quantum.Lift.Proof.Layers
import Vrf.Hash.Lottery.Proof.Tables
/-! # The real lottery is the layer on real chain trees -/
noncomputable section
namespace Vrf.Hash.Lottery
open Classical Common Function Common.Prog Quantum Vrf.Core
variable {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type}
/-- A program that a host serves with no change of state. -/
def Sim.served (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) : Sim (Prog Q R) (Prog Q' R') where
  rel p p' := p.serve h s = (·, s) <$> p'
  pure _ := rfl
  bind := fun a b => by rw [serve_seq, a, bind_map_left, _root_.map_bind]; exact congrArg _ (funext b)
def Sim.via (h : (x : Q) → Prog Q' R' (R x)) : Sim (Prog Q R) (Prog Q' R') where
  rel p p' := p.via h = p'
  pure _ := rfl
  bind := fun a b => by rw [via_bind, a]; exact congrArg _ (funext b)
theorem Only.calls {o : Q → Bool} {α : Type} {p : Prog Q R α} (h : Only (o · = false) p) : Law.Calls o p 0 := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b (h b)
  | ask x k ih => exact ⟨by simp [h.1], fun r => by simpa using ih r (h.2 r)⟩
theorem serve_twice {Q'' τ α : Type} {R'' : Q'' → Type} (g : (x : Q) → σ → Prog Q' R' (R x × σ))
    (h : (x : Q') → τ → Prog Q'' R'' (R' x × τ)) (p : Prog Q R α) (s : σ) (t : τ) :
    ((p.serve g s >>= fun r => pure r.1).serve h t >>= fun r => pure r.1) = Prod.fst <$>
      p.serve (fun x (u : σ × τ) => (fun r => (r.1.1, r.1.2, r.2)) <$> (g x u.1).serve h u.2) (s, t) := by
  rw [serve_seq, serve_serve_pair]; simp
namespace Terms
variable {X : Type} (T : Terms) {n : ℕ} (e : Point Node Node Draw ↪ X) (account : Fin n → Node)
theorem only_candidate {P : Q → Prop} {out : T.shape.Pos × Draw → Prog Q R Node} (a β t)
    (h : ∀ v s, s.slot ≤ t → Only P (out (T.input a β v s))) : Only P (T.candidate out a β t) :=
  Only.map _ (T.sim_run (Sim.only P) (skip' := fun _ => (0 : ℕ)) (value' := fun _ _ => 0) (t + 1) (fun _ => True) (fun _ _ _ => trivial)
    (fun s _ l => ⟨(h false s (by omega)).map _, h true s (by omega)⟩) _ trivial)
theorem layer_plays {A : T.Player n X} {q d h} (u : Delay.Plays Sum.isLeft q d h A) :
    Delay.Plays Sum.isLeft q d h ((T.layer e account).run A) := by
  obtain ⟨B, c, s⟩ := u
  refine And.elim (fun w k => ?_) ((Lifting.serve _ _ _ _ _ _ _ _ B (T.layer e account) Sum.isLeft Sum.isLeft q d h 0 0 0
    (fun j => Delay.own_zero (fun x l hx => Only.calls ?a) ..) fun _ _ => trivial).1 1 c fun x l hx => ?b)
  · rw [show 0 + 0 + 0 + 1 * h = h by omega] at w
    obtain ⟨m, t⟩ := Lifting.trims _ _ _ _ _ _ _ q d _ True w
    exact ⟨_, m, fun i => Prog.Same.trans (Prog.Same.right _ fun y =>
      Prog.Same.left (Prog.Same.serve (s y.1) _ _) _) (Prog.Same.trans (k i) (t i))⟩
  case b =>
    rcases x with x | x
    exacts [⟨.ask (Sum.inl x) .ret, by exact ⟨rfl, Nat.one_pos, fun _ => trivial⟩, rfl⟩, by cases hx]
  case a =>
    rcases x with x | b | ⟨i, t⟩ | ⟨i, t, r⟩
    · exact absurd rfl hx
    · trivial
    · simp only [layer]; split_ifs
      exacts [(T.only_candidate _ _ _ fun _ _ _ => by exact ⟨rfl, fun _ => trivial⟩).map _, trivial]
    · simp only [layer]; split_ifs
      · refine (T.only_candidate _ _ _ fun _ _ _ => by exact ⟨rfl, fun _ => trivial⟩).bind fun c => ?_
        cases c with
        | none => trivial
        | some c => dsimp only; split_ifs; exacts [⟨rfl, fun _ => trivial⟩, trivial]
      · trivial
theorem input_fst (a β v) (c : Candidate) : (T.input a β v ⟨c.slot, c.spent⟩).1 = T.position (c.slot / T.window) c.spent := rfl
theorem candidate_slot {out : T.shape.Pos × Draw → Prog Q R Node} (a β t) : Leaves (∀ c ∈ ·, c.slot = t) (T.candidate out a β t) :=
  leaves_map (fun _ c h => by simpa using List.find?_some h) _
theorem real_eq (A : T.Player n X) : (T.trees e n).bare.run ((T.layer e account).run A) () = (T.game e account).run A () := by
  refine (bind_map_left ..).trans ((bind_map_left ..).trans (Eq.trans (congrArg _ (funext fun k => ?_)) (bind_map_left ..).symm))
  refine (serve_twice ..).trans (Eq.symm ((bind_pure_comp ..).trans ?_))
  refine serve_inv (fun s : (Fin n → Node × Node) × List Node => (s.2, fun i => (s.1 i).1, fun i => ((s.1 i).2, (s.1 i).2)))
    (fun _ => True) (fun x s _ => ⟨?_, leaves_all (fun _ => trivial) _⟩) _ (k, []) trivial
  have cand (i) (t : ℕ) := T.sim_candidate (Sim.served (T.trees e n).bare.host (fun i => (s.1 i).1, fun i => ((s.1 i).2, (s.1 i).2)))
    (out := fun x => .ask (.inr (.output (i, x))) fun y => .ret (y.getD fun _ => 0))
    (out' := T.outputs (oracle e) (s.1 i).2 (s.1 i).1)
    (fun x => by simp only [Sim.served, Prog.serve, System.bare, ← Common.bind_eq, bind_map_left]; rfl) (account i) (known s.2) t
  simp only [Sim.served] at cand
  rcases x with x | b | ⟨i, t⟩ | ⟨i, t, r⟩
  · rfl
  · rfl
  · simp only [game, layer]; split_ifs
    · erw [Common.serve_map, cand]; simp only [Functor.map_map]; rfl
    · rfl
  · simp only [game, layer]; split_ifs
    · erw [serve_seq, cand]; simp only [claim, bind_map_left, _root_.map_bind]
      refine bind_leaves (T.candidate_slot ..) fun c hc => ?_
      cases c with
      | none => rfl
      | some c =>
        dsimp only; split_ifs
        · simp only [Prog.serve, System.bare, opening, ← Common.bind_eq, bind_map_left, Functor.map_map, _root_.map_bind, input_fst, hc c rfl]
          rw [← bind_pure_comp]
          refine congrArg _ (funext fun π => ?_)
          simp only [update_eq_self_iff.2 rfl]; rfl
        · rfl
    · rfl
end Terms
end Vrf.Hash.Lottery
