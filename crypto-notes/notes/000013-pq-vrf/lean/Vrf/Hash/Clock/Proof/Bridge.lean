import Vrf.Hash.Clock.Proof.Core
import Vrf.Hash.Proof.Schemes
import Vrf.Math.Ahead.Early
/-! From the game of the statement to the game on values, by a relay. -/
noncomputable section
namespace Vrf.Hash.Clock
open Classical Common Common.Ahead Function Shape Vrf.Ahead Quantum
open scoped ENNReal
variable {s : Shape} {X Msg Msg' α : Type} (e : Point s Msg' ↪ X) (T : Mount s X Msg Msg')

abbrev Sch := clocked (oracle e) T
/-- The end of a run: forgery, state, implied root and verdict. -/
abbrev End := (Sch e T).Forgery × (Sch e T).Time × Option Half × Bool
def view (f : (Sch e T).Forgery) (u : (Sch e T).Time) : Calls X (End e T) := do
  let r ← root (oracle e) f.1 (T.label u.pub.1 f.2.1) f.2.2.1
  (f, u, r, ·) <$> r.elim (pure false) (T.check u.pub.1 (s.tree (f.2.2.1.key f.1)) f.2.2.2)
def first' : Calls X ((Sch e T).Pub × (Sch e T).Time) := ((Sch e T).game (Sch e T).Wins).first ()
def host' : (x : X ⊕ Ask Msg) → (Sch e T).Time → Calls X (Two (fun _ => Node) (Sch e T).Reply x × (Sch e T).Time) :=
  ((Sch e T).game (Sch e T).Wins).host
def full (A : (Sch e T).Thief) : Calls X (End e T) :=
  first' e T >>= fun y => (A y.1).serve (host' e T) y.2 >>= fun r => view e T r.1 r.2
variable {e T}
def End.New (v : End e T) : Prop := v.1.1 < s.N ∧ (v.1.1, v.1.2.1) ∉ v.2.1.signed ∧ (v.2.1.stolen → v.1.1 < v.2.1.now)
def End.Right (v : End e T) : Prop := v.2.2.1 = some (v.2.1.pub.2 (s.tree (v.1.2.2.1.key v.1.1)))
theorem forges_eq (E) (A : (Sch e T).Thief) : (Sch e T).forges E A = E.Pr ((fun v => v.2.2.2 = true ∧ v.New) <$> full e T A) := by
  simp only [Evolving.forges, Code.run, full, _root_.map_bind]
  congr 2; funext y; congr 1; funext r
  simp only [view, _root_.map_bind, Functor.map_map]
  exact _root_.map_bind ..

variable (e T)
abbrev Below : Hide.Call (Say s Msg') (Point s Msg') ⊕ X → Type := Two (Hide.Call.Reply Say.Reply fun _ => Node) fun _ => Node
abbrev Down := Prog (Hide.Call (Say s Msg') (Point s Msg') ⊕ X) Below
def say (c : Say s Msg') : Down (s := s) (Msg' := Msg') (X := X) c.Reply := call (R := Below) (.inl (.send c))
def asks : X → Down (s := s) (Msg' := Msg') (X := X) Node := route e fun p => call (R := Below) (.inl (.ask p))
/-- The relay passes requests on, and answers oracle calls away from the scheme's points from an oracle of its own. -/
def relay : Relay (Frame.Reply (α := (Sch e T).Forgery) (Two (fun _ : X => Node) (Sch e T).Reply) (Sch e T).Pub)
    (Hide.Call.Reply (Say.Reply (s := s) (Msg := Msg')) fun _ : Point s Msg' => Node) where
  σ := Option T.Pub
  Z := X
  V _ := Node
  ν _ := unif Node
  start := none
  answer
    | .start, _ => do let r ← say .key; let p ← (T.publish r).via (asks e); pure ((p, r), some p)
    | .call (.inl x), p => (·, p) <$> asks e x
    | .call (.inr (.sign m)), p => (·, p) <$> p.elim (pure none) fun p => say (.sign (T.label p m))
    | .call (.inr .tick), p => (·, p) <$> say .tick
    | .call (.inr .steal), p => (·, p) <$> say .steal
    | .finish f, p => (fun _ => (false, p)) <$> p.elim (pure ()) fun p => say (.finish (f.1, T.label p f.2.1, f.2.2.1))
variable {e T}
theorem relay_fits (off : ∀ r, Off e (T.publish r)) (p : Prog _ _ α) {a c : Hide.Call _ _ → Bool}
    (ha : ∀ p, a (.ask p) = true) (hc : ∀ x, c (.send x) = false) : (relay e T).Fits (Frame.mark Sum.isLeft) a c p 1 0 := by
  refine fits_of_own _ ?_ ?_
  · rintro (_ | ⟨x | _⟩ | _) p h <;> cases h
    refine ⟨asks e x, ?_, rfl⟩
    unfold asks route; split_ifs; exacts [⟨ha _, one_pos, fun _ => trivial⟩, ⟨rfl, one_pos, fun _ => trivial⟩]
  · generalize (relay e T).start = τ
    suffices ∀ n, Law.Own _ _ (relay e T).answer p τ n from this 0
    induction p generalizing τ with
    | ret => exact fun _ => trivial
    | draw p k ih => exact fun n b _ => ih b τ n
    | ask x k ih =>
      intro n; unfold Law.Own
      split_ifs with h
      · exact fun r => ih r τ n
      refine spends_of (k := 0) (n := 0) ?_ (fun r m _ => ih _ _ m) (Nat.zero_le _)
      have sy : ∀ x, (say (X := X) x).Calls (Sum.elim c fun _ => false) 0 := fun x => Prog.Calls.call_zero (by exact hc x) _
      rcases x with _ | ⟨x | _ | _ | _⟩ | _
      · exact Prog.Calls.bind (a := 0) (b := 0) (sy _) fun r => Prog.Calls.bind (a := 0) (b := 0)
          (route_calls (fun _ => rfl) (fun _ => Prog.Calls.call_one _) (off r)) fun _ => trivial
      · exact absurd rfl h
      all_goals refine Prog.Calls.map ?_
      all_goals first | exact sy _ | (cases τ; exacts [trivial, sy _])

/-- At the points of e a program has the value of the plain function, and leaves the table as it was. -/
def Sim.split (e : Point s Msg' ↪ X) (g : Point s Msg' → Node) : Sim (Calls X) Id where
  rel p a := ∀ t, lawWith (Ahead.split e g) p t = .pure (a, t)
  pure _ _ := rfl
  bind := fun {_ _ _ a _ _} h k t => by rw [lawWith_seq, h, PMF.pure_bind]; exact k a t
theorem split_oracle (g : Point s Msg' → Node) (p) : (Sim.split e g).rel (oracle e p) (g p) := fun t =>
  (lawWith_call ..).trans (split_at ..)
variable {g : Point s Msg' → Node} {y : Name s → Node}
structure Tied (g : Point s Msg' → Node) (y : Name s → Node) (p : T.Pub) (u : (Sch e T).Time) (a : Abs s Msg') : Prop where
  (pub : u.pub = (p, roots y)) (st : u.st = conc y a.now a.rest) (now : u.now = a.now)
  (signed : a.signed = u.signed.map fun v => (v.1, T.label p v.2)) (stolen : u.stolen ↔ a.stolen) (inv : a.Inv (rows g y))
/-- The rest of a framed program. -/
def rest {I Q α : Type} {R : Q → Type} (a : Prog Q R α) : Prog (Frame Q α) (Frame.Reply R I) Bool :=
  (a.serve (fun x _ => .ask (.call x) fun r => .ret (r, ())) ()).bind fun a => .ask (.finish a.1) .ret
theorem follow (h : Holds g y) (inj : ∀ p, Injective (T.label p)) (p : T.Pub) (a : Prog _ _ (Sch e T).Forgery) {u b} (t)
    (i : Tied g y p u b) :
    (mean (lawWith (Ahead.split e g) (a.serve (host' e T) u >>= fun r => view e T r.1 r.2) t) fun r => ind (r.1.Right ∧ r.1.New)) ≤
    mean (lawWith (flank (host (Abs.send y (rows g y)) fun _ => g)) (Prod.fst <$> (rest a).serve (relay e T).answer (some p)) (b, t))
      fun r => ind (∃ f ∈ r.2.1.last, Abs.Accepts g y f ∧ r.2.1.New f) := by
  induction a generalizing u b t with
  | ret f =>
    refine le_trans (le_of_eq (mean_lawWith_seq _ _ (root (oracle e) f.1 (T.label u.pub.1 f.2.1) f.2.2.1) _ t)) ?_
    rw [sim_root (Sim.split e g) (split_oracle g), mean_pure, mean_lawWith_map]
    rw [show lawWith (flank (host (Abs.send y (rows g y)) fun _ => g)) (Prod.fst <$> (rest (.ret f)).serve (relay e T).answer (some p))
      (b, t) = .pure (false, { b with last := some (f.1, T.label p f.2.1, f.2.2.1) }, t) from PMF.pure_bind .., mean_pure]
    refine mean_le _ fun r _ => ind_mono fun ⟨c, l, n, k⟩ => ?_
    simp only [End.Right, i.pub] at c
    refine ⟨_, rfl, c, l, fun m => n ?_, fun m => i.now ▸ k (i.stolen.2 m)⟩
    obtain ⟨v, j, e⟩ := List.mem_map.1 (i.signed ▸ m : _ ∈ List.map _ _)
    rwa [show (f.1, f.2.1) = v from Prod.ext (congrArg Prod.fst e).symm (inj p (congrArg Prod.snd e)).symm]
  | draw q k ih => exact (mean_bind ..).trans_le ((mean_mono _ fun c _ => ih c t i).trans_eq (mean_bind ..).symm)
  | ask x k ih =>
    have l : ∀ φ, mean (lawWith (Ahead.split e g) ((Prog.ask x k).serve (host' e T) u >>= fun r => view e T r.1 r.2) t) φ =
        mean (lawWith (Ahead.split e g) (host' e T x u) t) fun r => mean (lawWith (Ahead.split e g)
          ((k r.1.1).serve (host' e T) r.1.2 >>= fun r => view e T r.1 r.2) r.2) φ := fun φ =>
      (congrArg (fun q => mean (lawWith _ q t) φ) (bind_assoc (host' e T x u) _ _)).trans (mean_lawWith_seq ..)
    have r : ∀ φ, mean (lawWith (flank (host (Abs.send y (rows g y)) fun _ => g))
        (Prod.fst <$> (rest (.ask x k)).serve (relay e T).answer (some p)) (b, t)) φ =
        mean (lawWith (flank (host (Abs.send y (rows g y)) fun _ => g)) ((relay e T).answer (.call x) (some p)) (b, t)) fun r =>
          mean (lawWith (flank (host (Abs.send y (rows g y)) fun _ => g))
            (Prod.fst <$> (rest (k r.1.1)).serve (relay e T).answer r.1.2) r.2) φ := fun φ =>
      (congrArg (fun q => mean (lawWith _ q (b, t)) φ) (_root_.map_bind _ ((relay e T).answer (.call x) (some p)) _)).trans
        (mean_lawWith_seq ..)
    rw [l, r]
    have sh : (u.stolen ∨ s.N ≤ u.now) ↔ b.Shut := by rw [i.stolen, i.now]
    rcases x with x | m | _ | _ <;> simp only [host', relay, Evolving.game, Evolving.answer, mean_lawWith_map, Option.elim, say,
      lawWith_call, flank, mean_pure, Ahead.host, Abs.send, Abs.step]
    · unfold asks route Ahead.split
      split_ifs <;> simp only [lawWith_call, flank, mean_pure, mean_map, Ahead.host]
      exacts [ih _ _ i, mean_mono _ fun r _ => ih _ _ i]
    · by_cases c : b.Shut
      · rw [if_pos (sh.2 c), if_pos c, Abs.reply, if_pos c, mean_lawWith_pure]; exact ih _ _ i
      · rw [if_neg (mt sh.1 c), if_neg c, mean_lawWith_map, sim_sign (Sim.split e g) (split_oracle g), mean_pure, i.pub, i.st,
          h.sign i.inv c]
        refine ih _ _ ?_
        have v := i.inv.sign (not_le.1 fun e => c (.inr e)) (T.label p m)
        simp only [Abs.reply, if_neg c, Option.isSome_map]
        unfold Abs.sign at v ⊢
        split_ifs at v ⊢
        · exact ⟨rfl, rfl, congrArg (· + 1) i.now, by simp [i.signed, i.now], i.stolen, v⟩
        · exact ⟨rfl, rfl, i.now, i.signed, i.stolen, v⟩
    · by_cases c : b.Shut
      · rw [if_pos (sh.2 c), if_pos c, mean_lawWith_pure]; exact ih _ _ i
      · rw [if_neg (mt sh.1 c), if_neg c, mean_lawWith_map, sim_tick (Sim.split e g) (split_oracle g), mean_pure, i.st,
          h.tick' (not_le.1 fun e => c (.inr e))]
        exact ih _ _ ⟨i.pub, rfl, congrArg (· + 1) i.now, i.signed, i.stolen, i.inv.tick⟩
    · rw [mean_lawWith_pure, i.st]
      exact ih _ _ ⟨i.pub, rfl, i.now, i.signed, .rfl, i.inv.step .steal⟩
theorem right_le [Finite Msg'] (off : ∀ r, Off e (T.publish r)) (inj : ∀ p, Injective (T.label p)) (A : (Sch e T).Thief) (v : Gains)
    (hv : v.Bounds Sum.isLeft A) : (rom X).Pr ((fun r => r.Right ∧ r.New) <$> full e T A) ≤ s.bound v := by
  have k := core (rule (by positivity) (((hv 1 0).1 μ (by positivity)).1 _ _ _ _ (relay e T) (relay_fits off _ (fun _ => rfl) fun _ => rfl)))
  have c : 0 ≤ s.clash := by unfold Shape.clash; positivity
  refine Env.pr_le_ofReal _ (by unfold Shape.bound; positivity) (le_trans ?_ k)
  rw [← mean_ind_true, Env.law_map, mean_map, rom, early e]
  let F (g : Point s Msg' → Node) (x : Node) := mean (lawWith (Ahead.split e g) (T.publish (keygen (M := Id) g x).1) fun _ => none) fun p =>
    mean (lawWith (Ahead.split e g) ((A (p.1, (keygen (M := Id) g x).1)).serve (host' e T)
      ⟨(p.1, (keygen (M := Id) g x).1), (keygen (M := Id) g x).2, 0, [], False⟩ >>= fun r => view e T r.1 r.2) p.2)
      fun r => ind (r.1.Right ∧ r.1.New)
  calc _ = mean (U (Point s Msg' → Node)) fun g => mean (U (Name s → Node)) fun n => F g (n (.seed (.ofNat _ 0))) := by
        refine mean_congr _ fun g _ => ?_
        rw [U_eval _ (F g), U_eq]
        simp only [full, first', Evolving.game, mean_lawWith_seq, mean_lawWith_map, mean_lawWith_sample,
          sim_keygen (Sim.split e g) (split_oracle g) _ _, mean_pure, mean_lawWith_pure, F]
    _ ≤ _ := by
      rw [← U_sum]
      refine mean_mono _ fun H _ => ?_
      have hs := (sol_iff H _).2 rfl
      have h := holds_of hs
      rw [show (H ∘ .inr) (.seed (.ofNat _ 0)) = sd (sol H) 0 from congrFun hs (.seed (.ofNat _ 0)), value, Relay.run]
      refine le_trans ?_ (val_aside ..).ge
      simp only [F, h.keygen]
      rw [show Prod.fst <$> (framed A).serve (relay e T).answer (relay e T).start = say .key >>= fun r =>
        (T.publish r).via (asks e) >>= fun p => Prod.fst <$> (rest (A (p, r))).serve (relay e T).answer (some p) from ?_]
      · refine le_trans ?_ (le_of_eq (congrArg (Common.mean · _) (PMF.pure_bind _ _)).symm)
        refine le_trans ?_ ((mean_lawWith_seq _ _ ((T.publish (roots (sol H))).via (asks e)) _ _).trans
          (route_off _ _ (H ∘ .inl) (off _) ..)).ge
        exact mean_mono _ fun p _ => follow h inj _ _ _ ⟨rfl, rfl, rfl, rfl, .rfl, Abs.inv_start⟩
      · have : ∀ K : (Sch e T).Pub × Option T.Pub → Down (Bool × Option T.Pub), Prod.fst <$> ((say .key >>= fun r =>
            (T.publish r).via (asks e) >>= fun p => pure ((p, r), some p)) >>= K) = say .key >>= fun r =>
            (T.publish r).via (asks e) >>= fun p => Prod.fst <$> K ((p, r), some p) := fun K => by
          simp only [_root_.map_bind, LawfulMonad.bind_assoc, pure_bind]
        exact this fun r => (rest (A r.1)).serve (relay e T).answer r.2
end Vrf.Hash.Clock
