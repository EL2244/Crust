import Vrf.Hash.Clock.Proof.Many.Core
import Vrf.Hash.Clock.Proof.Bridge
/-! From the game of the statement to the game on values, for many owners. -/
noncomputable section
namespace Vrf.Hash.Clock.Crowd
open Classical Common Common.Ahead Function Shape Vrf.Ahead Quantum
open scoped ENNReal
variable {s : Shape} {X Msg Pk Aux P α : Type} {n : ℕ}

theorem every_split {σ : Type} (h : (x : X) → σ → PMF (Node × σ)) (other : Calls X Aux) {β : Fin n → Type} (q : ∀ i, Calls X (β i))
    (c : ∀ i, Node → Aux → β i) (hq : ∀ i t φ, mean (lawWith h (q i) t) φ =
      mean (U Node) fun x => mean (lawWith h other t) fun r => φ (c i x r.1, r.2)) (t φ) :
    mean (lawWith h (every n q) t) φ = mean (U (Fin n → Node)) fun x => mean (lawWith h (each n fun _ => other) t)
      fun r => φ (fun i => c i (x i) (r.1 i), r.2) := by
  induction n generalizing t with
  | zero =>
    simp only [every, each, mean_lawWith_pure]
    exact (mean_const ..).symm.trans (mean_congr _ fun _ _ => congrArg (fun f => φ (f, t)) (funext fun i => i.elim0))
  | succ n ih =>
    rw [← U_equiv (Fin.consEquiv fun _ => Node), U_prod]
    simp only [every, each, mean_lawWith_seq, mean_lawWith_pure, hq]
    refine mean_congr _ fun x _ => Eq.trans (mean_congr _ fun r _ => ih (fun i => q i.succ) (fun i => c i.succ)
      (fun i => hq i.succ) _ _) ((mean_comm ..).trans ?_)
    refine mean_congr _ fun _ _ => mean_congr _ fun _ _ => mean_congr _ fun r _ => congrArg (fun f => φ (f, r.2)) (funext fun i => ?_)
    cases i using Fin.cases <;> rfl

variable (E : P ↪ X) (e : Fin n → Point s (Pk × Msg) ↪ X) (other : Calls X Aux) (pk : Aux × s.Roots → Pk)
abbrev Owner (u : Fin n) := Sch (e u) (.listed (Msg := Msg) other pk)
abbrev Said (s : Shape) (Msg : Type) (n : ℕ) (P : Type) := Hide.Call (Tell s Msg (Fin n)) P
abbrev Below : Said s Msg n P ⊕ X → Type := Two (Hide.Call.Reply Tell.Reply fun _ => Node) fun _ => Node
abbrev Down (s : Shape) (Msg : Type) (n : ℕ) (P X : Type) := Prog (Said s Msg n P ⊕ X) Below
def say (c : Tell s Msg (Fin n)) : Down s Msg n P X c.Reply := call (R := Below) (.inl (.send c))
def asks : X → Down s Msg n P X Node := route E fun p => call (R := Below) (.inl (.ask p))
def relay : Relay (Frame.Reply (α := Forgery (Owner e other pk)) (Two (fun _ : X => Node) (Reply (Owner e other pk)))
    ((u : Fin n) → (Owner e other pk u).Pub)) (Hide.Call.Reply (Tell.Reply (s := s) (Msg := Pk × Msg) (O := Fin n)) fun _ : P => Node) where
  σ := Option (Fin n → Pk)
  Z := X
  V _ := Node
  ν _ := unif Node
  start := none
  answer
    | .start, _ => do
      let r ← say .keys; let p ← (each n fun _ => other).via (asks E); pure (fun u => ((p u, r u), r u), some fun u => pk (p u, r u))
    | .call (.inl x), p => (·, p) <$> asks E x
    | .call (.inr (u, .sign m)), p => (·, p) <$> p.elim (pure none) fun p => say (.one u (.sign (p u, m)))
    | .call (.inr (u, .tick)), p => (·, p) <$> say (.one u .tick)
    | .call (.inr (u, .steal)), p => (·, p) <$> say (.one u .steal)
    | .finish f, p => (fun _ => (false, p)) <$> p.elim (pure ()) fun p => say (.one f.1 (.finish (f.2.1, (p f.1, f.2.2.1), f.2.2.2.1)))
variable {E e other pk}
theorem off_each (off : Off E other) : Off E (each n fun _ => other) :=
  (cost_each (Cost.all _ _) (a := fun _ => 0) fun _ => off).mono (by simp)
theorem relay_fits (off : Off E other) (p : Prog _ _ α) {a c : Hide.Call _ _ → Bool}
    (ha : ∀ p, a (.ask p) = true) (hc : ∀ x, c (.send x) = false) : (relay E e other pk).Fits (Frame.mark Sum.isLeft) a c p 1 0 := by
  refine fits_of_own _ ?_ ?_
  · rintro (_ | ⟨x | _⟩ | _) p h <;> cases h
    refine ⟨asks E x, ?_, rfl⟩
    unfold asks route; split_ifs; exacts [⟨ha _, one_pos, fun _ => trivial⟩, ⟨rfl, one_pos, fun _ => trivial⟩]
  · generalize (relay E e other pk).start = τ
    suffices ∀ n, Law.Own _ _ (relay E e other pk).answer p τ n from this 0
    induction p generalizing τ with
    | ret => exact fun _ => trivial
    | draw p k ih => exact fun n b _ => ih b τ n
    | ask x k ih =>
      intro n; unfold Law.Own
      split_ifs with h
      · exact fun r => ih r τ n
      refine spends_of (k := 0) (n := 0) ?_ (fun r m _ => ih _ _ m) (Nat.zero_le _)
      have sy : ∀ x, (say (X := X) x).Calls (Sum.elim c fun _ => false) 0 := fun x => Prog.Calls.call_zero (by exact hc x) _
      rcases x with _ | ⟨x | ⟨u, _ | _ | _⟩⟩ | _
      · exact Prog.Calls.bind (a := 0) (b := 0) (sy _) fun r => Prog.Calls.bind (a := 0) (b := 0)
          (route_calls (fun _ => rfl) (fun _ => Prog.Calls.call_one _) (off_each off)) fun _ => trivial
      · exact absurd rfl h
      all_goals refine Prog.Calls.map ?_
      all_goals first | exact sy _ | (cases τ; exacts [trivial, sy _])

def table (E : P ↪ X) (g : P → Node) : Sim (Calls X) Id where
  rel p a := ∀ t, lawWith (Ahead.split E g) p t = .pure (a, t)
  pure _ _ := rfl
  bind := fun {_ _ _ a _ _} h k t => by rw [lawWith_seq, h, PMF.pure_bind]; exact k a t
variable {L : Place (Fin n) s (Pk × Msg) P} (he : ∀ u p, e u p = E (L.put u p)) {g : P → Node} {y : Vals (Fin n) s}
include he in
theorem table_oracle (u p) : (table E g).rel (oracle (e u) p) ((g ∘ L.put u) p) := fun t => by
  rw [oracle, he]; exact (lawWith_call ..).trans (split_at ..)
variable (L g y) in
abbrev Link (p : Fin n → Aux) (u : Fin n) (τ : (Owner e other pk u).Time) (b : Abs s (Pk × Msg)) : Prop :=
  Tied (g ∘ L.put u) (curry y u) (p u, roots (curry y u)) τ b
theorem link_update {p} {τ : (u : Fin n) → (Owner e other pk u).Time} {b : Fin n → Abs s (Pk × Msg)} (i : ∀ u, Link L g y p u (τ u) (b u))
    {u τ' b'} (j : Link L g y p u τ' b') (v) :
    Link L g y p v (update τ u τ' v) (@update _ _ (fun a b => propDecidable (a = b)) b u b' v) := by
  by_cases c : v = u
  · subst c; simp only [update_self]; exact j
  · simp only [update_of_ne c, @update_of_ne _ _ (fun a b => propDecidable (a = b)) _ _ c]; exact i v
include he in
theorem follow (h : ∀ u, Holds (g ∘ L.put u) (curry y u)) (p : Fin n → Aux) (a : Prog _ _ (Forgery (Owner e other pk))) {τ} {b : All _ _ _} (t)
    (i : ∀ u, Link L g y p u (τ u) (b.1 u)) :
    (mean (lawWith (Ahead.split E g) (a.serve (game (Owner e other pk)).host τ >>= fun r => (game _).last r.1 r.2) t) fun r => ind r.1) ≤
    mean (lawWith (flank (host (send y (grid L g y)) fun _ => g)) (Prod.fst <$> (rest a).serve (relay E e other pk).answer
      (some fun u => pk (p u, roots (curry y u)))) (b, t)) fun r => ind (Paid L g y r.2.1) := by
  generalize hq : (fun u => pk (p u, roots (curry y u))) = q
  have q' : ∀ u, q u = pk (p u, roots (curry y u)) := fun u => (congrFun hq u).symm
  induction a generalizing τ b t with
  | ret f =>
    obtain ⟨u, f⟩ := f
    have j := i u
    refine le_trans (le_of_eq ((mean_lawWith_map ..).trans
      (mean_lawWith_seq _ _ (root (oracle (e u)) f.1 (pk (τ u).pub.1, f.2.1) f.2.2.1) _ t))) ?_
    rw [sim_root (table E g) (table_oracle he u), mean_pure]
    rw [show lawWith (flank (host (send y (grid L g y)) fun _ => g)) (Prod.fst <$> (rest (.ret ⟨u, f⟩)).serve (relay E e other pk).answer (some q))
      (b, t) = .pure (false, (@update _ _ (fun a b => propDecidable (a = b)) b.1 u { b.1 u with last := some (f.1, (q u, f.2.1), f.2.2.1) }, u), t) from PMF.pure_bind .., mean_pure]
    simp only [Paid, update_self, j.pub, ← q']
    cases r : root (M := Id) (g ∘ L.put u) f.1 (q u, f.2.1) f.2.2.1 <;> simp only [Option.elim, mean_lawWith_pure] <;>
      refine ind_mono fun ⟨c, l, k, o⟩ => ?_
    · cases c
    refine ⟨_, rfl, r.trans (congrArg some (of_decide_eq_true c).symm), l, fun m => k ?_, fun m => j.now ▸ o (j.stolen.2 m)⟩
    obtain ⟨v, j, e⟩ := List.mem_map.1 (j.signed ▸ m : _ ∈ List.map _ _)
    rwa [show (f.1, f.2.1) = v from Prod.ext (congrArg Prod.fst e).symm (congrArg (·.2.2) e).symm]
  | draw q k ih => exact (mean_bind ..).trans_le ((mean_mono _ fun c _ => ih c t i).trans_eq (mean_bind ..).symm)
  | ask x k ih =>
    refine le_trans (le_of_eq ((congrArg (fun q => mean (lawWith _ q t) _) (bind_assoc ((game _).host x τ) _ _)).trans (mean_lawWith_seq ..))) ?_
    refine le_trans ?_ (le_of_eq ((congrArg (fun q => mean (lawWith _ q (b, t)) _)
      (_root_.map_bind _ ((relay E e other pk).answer (.call x) (some q)) _)).trans (mean_lawWith_seq ..)).symm)
    rcases x with x | ⟨u, c⟩
    · simp only [relay, game, mean_lawWith_map]
      unfold asks route Ahead.split
      simp only [lawWith_call]
      split_ifs <;> simp only [lawWith_call, flank, mean_pure, mean_map, Ahead.host]
      exacts [ih _ _ i, mean_mono _ fun r _ => ih _ _ i]
    have j := i u
    have sh : ((τ u).stolen ∨ s.N ≤ (τ u).now) ↔ (b.1 u).Shut := by rw [j.stolen, j.now]
    rcases c with m | _ | _ <;> simp only [relay, game, Evolving.answer, mean_lawWith_map, Option.elim, say,
      lawWith_call, flank, mean_pure, Ahead.host, send, Abs.step]
    · by_cases c : (b.1 u).Shut
      · rw [if_pos (sh.2 c), if_pos c, Abs.reply, if_pos c, mean_lawWith_pure]; exact ih _ _ (link_update i j)
      · rw [if_neg (mt sh.1 c), if_neg c, mean_lawWith_map, sim_sign (table E g) (table_oracle he u), mean_pure, j.pub, j.st,
          (h u).sign j.inv c, q']
        refine ih _ _ (link_update i ?_)
        have v := j.inv.sign (not_le.1 fun e => c (.inr e)) (pk (p u, roots (curry y u)), m)
        simp only [Abs.reply, if_neg c, Option.isSome_map]
        show Link L g y p u _ ((b.1 u).sign (rows (g ∘ L.put u) (curry y u)) _)
        unfold Abs.sign at v ⊢
        split_ifs at v ⊢
        · exact ⟨rfl, rfl, congrArg (· + 1) j.now, by simp [j.signed, j.now], j.stolen, v⟩
        · exact ⟨rfl, rfl, j.now, j.signed, j.stolen, v⟩
    · by_cases c : (b.1 u).Shut
      · rw [if_pos (sh.2 c), if_pos c, mean_lawWith_pure]; exact ih _ _ (link_update i j)
      · rw [if_neg (mt sh.1 c), if_neg c, mean_lawWith_map, sim_tick (table E g) (table_oracle he u), mean_pure, j.st,
          (h u).tick' (not_le.1 fun e => c (.inr e))]
        exact ih _ _ (link_update i ⟨j.pub, rfl, congrArg (· + 1) j.now, j.signed, j.stolen, j.inv.tick⟩)
    · rw [mean_lawWith_pure, j.st]
      exact ih _ _ (link_update i ⟨j.pub, rfl, j.now, j.signed, .rfl, j.inv.step .steal⟩)
end Vrf.Hash.Clock.Crowd
