import Vrf.Hash.Lottery.Statement.Late
import Vrf.Hash.Lottery.Proof.Hidden
/-! # Corruption: hosts that seize, the real game, and the ideal chain trees under the layer -/
noncomputable section
namespace Vrf.Hash.Lottery.Terms
open Classical Common Function Common.Prog Quantum Vrf.Core
section
variable {X Z Z' σ τ α : Type} {V : Z → Type} {V' : Z' → Type} {T : Terms} {n : ℕ}
  {h : (c : X ⊕ T.Ask n) → σ → Prog Z V (Two (fun _ => Node) (T.Reply n) c × σ)} {take : Fin n → σ → Prog Z V (Node × σ)}
theorem leaves_on {β} {P : α → Prop} {P' : β → Prop} {p : Prog Z V α} {f : α → β} (k : Leaves P p) (a : ∀ x, P x → P' (f x)) :
    Leaves P' (f <$> p) := by rw [← bind_pure_comp]; exact leaves_bind k a
theorem seize_inv (abs : σ → τ) (I : σ → List (Fin n) → Prop) {h' take'}
    (a : ∀ x s C, I s C → (∀ y, x = .inr y → ¬ y.To C) → (fun r => (r.1, abs r.2)) <$> h x s = h' x (abs s) ∧ Leaves (I ·.2 C) (h x s))
    (b : ∀ i s C, I s C → (fun r => (r.1, abs r.2)) <$> take i s = take' i (abs s) ∧ Leaves (I ·.2 (i :: C)) (take i s))
    (p : Prog _ (Two (fun _ => Node) (T.Raid n)) α) (s C) (hs : I s C) :
    Prod.fst <$> p.serve (seize h take) (s, C) = Prod.fst <$> p.serve (seize h' take') (abs s, C) := by
  refine serve_inv (fun u : σ × List (Fin n) => (abs u.1, u.2)) (fun u => I u.1 u.2) (fun x u hu => ?_) p (s, C) hs
  rcases x with x | y | i <;> simp only [seize]
  · have := a (.inl x) _ _ hu nofun
    exact ⟨by rw [← this.1, map_twice, map_twice], leaves_on this.2 fun _ => id⟩
  · split_ifs with c
    · exact ⟨rfl, hu⟩
    · have := a (.inr y) _ _ hu fun _ k => by cases k; exact c
      exact ⟨by rw [← this.1, map_twice, map_twice], leaves_on this.2 fun _ => id⟩
  · have := b i _ _ hu
    exact ⟨by rw [← this.1, map_twice, map_twice], leaves_on this.2 fun _ => id⟩
theorem seize_twice (g : (x : Z) → τ → Prog Z' V' (V x × τ)) (p : Prog _ (Two (fun _ => Node) (T.Raid n)) α) (s C t) :
    ((p.serve (seize h take) (s, C) >>= fun r => pure r.1).serve g t >>= fun r => pure r.1) = Prod.fst <$>
      p.serve (seize (fun x (u : σ × τ) => (fun r => (r.1.1, r.1.2, r.2)) <$> (h x u.1).serve g u.2)
        fun i u => (fun r => (r.1.1, r.1.2, r.2)) <$> (take i u.1).serve g u.2) ((s, t), C) := by
  refine (serve_twice ..).trans (serve_inv (fun u : (σ × List (Fin n)) × τ => ((u.1.1, u.2), u.1.2)) (fun _ => True)
    (fun x u _ => ⟨?_, leaves_all (fun _ => trivial) _⟩) p _ trivial)
  rcases x with x | y | i <;> simp only [seize]
  · erw [Common.serve_map, map_twice, map_twice, map_twice]
  · split_ifs
    · rfl
    · erw [Common.serve_map, map_twice, map_twice, map_twice]
  · erw [Common.serve_map, map_twice, map_twice, map_twice]
theorem seize_via (f : (z : Z) → Prog Z' V' (V z)) {h' take'} (s : σ × List (Fin n)) (a : ∀ x, (h x s.1).via f = h' x s.1)
    (b : ∀ i, (take i s.1).via f = take' i s.1) (x) : (seize h take x s).via f = seize h' take' x s := by
  rcases x with x | y | i <;> simp only [seize]
  · exact (via_map ..).trans (congrArg _ (a _))
  · split_ifs
    exacts [rfl, (via_map ..).trans (congrArg _ (a _))]
  · exact (via_map ..).trans (congrArg _ (b _))
end
variable {X : Type} (T : Terms) {n : ℕ} (e : Point Node Node Draw ↪ X) (account : Fin n → Node)
theorem relay_only (x l) (hx : ¬ Sum.isLeft x = true) : Only (Sum.isLeft · = false) ((T.relay e account).host x l) := by
  rcases x with x | b | ⟨i, t⟩ | ⟨i, t, r⟩
  · exact absurd rfl hx
  · trivial
  · simp only [relay]; split_ifs
    exacts [(T.only_candidate _ _ _ fun _ _ _ => by exact ⟨rfl, fun _ => trivial⟩).map _, trivial]
  · simp only [relay]; split_ifs
    · refine (T.only_candidate _ _ _ fun _ _ _ => by exact ⟨rfl, fun _ => trivial⟩).bind fun c => ?_
      cases c with
      | none => trivial
      | some c => dsimp only; split_ifs; exacts [⟨rfl, fun _ => trivial⟩, trivial]
    · trivial
theorem raid_plays {A : T.Raider n X} {q d h} (u : Delay.Plays Sum.isLeft q d h A) :
    Delay.Plays Sum.isLeft q d h ((T.raidLayer e account).run A) := by
  obtain ⟨B, c, s⟩ := u
  refine And.elim (fun w k => ?_) ((Lifting.serve _ _ _ _ _ _ _ _ B (T.raidLayer e account) Sum.isLeft Sum.isLeft q d h 0 0 0
    (fun j => Delay.own_zero (fun x l hx => Only.calls ?a) ..) fun _ _ => trivial).1 1 c fun x l hx => ?b)
  · rw [show 0 + 0 + 0 + 1 * h = h by omega] at w
    obtain ⟨m, t⟩ := Lifting.trims _ _ _ _ _ _ _ q d _ True w
    exact ⟨_, m, fun i => Prog.Same.trans (Prog.Same.right _ fun y =>
      Prog.Same.left (Prog.Same.serve (s y.1) _ _) _) (Prog.Same.trans (k i) (t i))⟩
  case b =>
    rcases x with x | x
    exacts [⟨.ask (Sum.inl x) .ret, by exact ⟨rfl, Nat.one_pos, fun _ => trivial⟩, rfl⟩, by cases hx]
  case a =>
    rcases x with x | y | i
    · exact absurd rfl hx
    · simp only [raidLayer, seized, seize]; split_ifs
      exacts [trivial, (T.relay_only e account (.inr y) _ Bool.false_ne_true).map _]
    · exact ⟨rfl, fun _ => trivial⟩
def hand (i : Fin n) (l : List Node) : Prog _ (Two (fun _ : X => Node) (T.prey e n).Reply) (Node × List Node) :=
  .ask (.inr (.act (.corrupt i))) fun s => .ret (s.getD fun _ => 0, l)
theorem raid_run (A : T.Raider n X) (k) : (T.raidLayer e account).run A k =
    ((A k).serve (seize (T.relay e account).host (T.hand e)) (([] : List Node), []) >>= fun r => pure r.1) := rfl
theorem raid_eq (A : T.Raider n X) : (T.prey e n).bare.run ((T.raidLayer e account).run A) () = (T.raid e account).run A () := by
  refine (bind_map_left ..).trans ((bind_map_left ..).trans (Eq.trans (congrArg _ (funext fun k => ?_))
    ((congrArg (· >>= _) (map_twice ..)).trans (bind_map_left ..)).symm))
  rw [raid_run]
  refine (seize_twice ..).trans (Eq.symm ((bind_pure_comp ..).trans ?_))
  refine seize_inv (h := (T.game e account).host) (take := fun i s => pure ((s.1 i).2, s))
    (fun s : (Fin n → Node × Node) × List Node => (s.2, fun i => (s.1 i).1, fun i => ((s.1 i).2, (s.1 i).2)))
    (fun _ _ => True) (fun x s _ _ _ => ⟨?_, leaves_all (fun _ => trivial) _⟩)
    (fun _ _ _ _ => by exact ⟨rfl, trivial⟩) _ (k, []) [] trivial
  have cand (i) (t : ℕ) := T.sim_candidate (Sim.served (T.prey e n).bare.host (fun i => (s.1 i).1, fun i => ((s.1 i).2, (s.1 i).2)))
    (out := fun x => .ask (.inr (.output (i, x))) fun y => .ret (y.getD fun _ => 0))
    (out' := T.outputs (oracle e) (s.1 i).2 (s.1 i).1)
    (fun x => by simp only [Sim.served, Prog.serve, System.bare, ← Common.bind_eq, bind_map_left]; rfl) (account i) (known s.2) t
  simp only [Sim.served] at cand
  rcases x with x | b | ⟨i, t⟩ | ⟨i, t, r⟩
  · rfl
  · rfl
  · simp only [game, relay]; split_ifs
    · erw [Common.serve_map, cand]; simp only [Functor.map_map]; rfl
    · rfl
  · simp only [game, relay]; split_ifs
    · erw [serve_seq, cand]; simp only [claim, bind_map_left, _root_.map_bind]
      refine bind_leaves (T.candidate_slot ..) fun c hc => ?_
      cases c with
      | none => rfl
      | some c =>
        dsimp only; split_ifs
        · simp only [Prog.serve, System.bare, opening, ← Common.bind_eq, bind_map_left, Functor.map_map, _root_.map_bind,
            input_fst, hc c rfl]
          rw [← bind_pure_comp]
          refine congrArg _ (funext fun π => ?_)
          simp only [update_eq_self_iff.2 rfl]; rfl
        · rfl
    · rfl
variable {T e} {M : (T.trees e n).Sim} {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} (W : T.Way e M Z V)
def Way.take (i : Fin n) (s : T.St e M) : Prog Z V (Node × T.St e M) :=
  (fun y => (y.1.getD fun _ => 0, y.2, (.corrupt i, true) :: s.2.1, s.2.2)) <$>
    W.reads s.2.2 ((.corrupt i, true) :: s.2.1) (M.act (.corrupt i) true s.1)
def Way.raid (A : T.Raider n X) : Prog Z V Prop :=
  W.reads [] [] M.start >>= fun y => Prod.fst <$> (A y.1).serve (seize (W.host account) W.take) ((y.2, [], []), [])
theorem Way.seize_via {f : T.Marks e (n := n) → (z : Z) → Prog Z' V' (V z)} {side} (hf : ∀ b w, (W.side w).via (f b) = side w) (x s) :
    (seize (W.host account) W.take x s).via (f s.1.2.2) = seize ((W.via f side).host account) (W.via f side).take x s :=
  Terms.seize_via _ s (fun _ => W.host_via account hf ..) (fun _ => (via_map ..).trans (congrArg _ (W.reads_via hf ..))) x
theorem Way.raid_via (g : (z : Z) → Prog Z' V' (V z)) (A) :
    (W.raid account A).via g = (W.via (fun _ => g) fun w => (W.side w).via g).raid account A := by
  unfold raid
  rw [via_bind, W.reads_via (f := fun _ => g) fun _ _ => rfl]
  refine congrArg _ (funext fun y => ?_)
  rw [via_map, via_serve]
  exact congrArg (fun h => Prod.fst <$> serve h _ _) (funext₂ fun x s => W.seize_via account (f := fun _ => g) (fun _ _ => rfl) x s)
end Vrf.Hash.Lottery.Terms
