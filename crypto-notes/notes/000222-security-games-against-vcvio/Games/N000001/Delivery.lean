import Games.N000001.Committee
import Games.N000001.QuantumGames
import Common.Threshold.Abort
/-! A network that reaches a signature in the sense of note 000001 makes the committee a signer whose first signature verifies. -/
open Sylvanite Common Common.Threshold Classical
namespace Games.N000001
variable {τ : Types} {O α β : Type} {RO : O → Type} {S : Threshold.Scheme τ O RO}

/-- A network that names the session of a coordinator in place of a signature. -/
structure Relay (S : Threshold.Scheme τ O RO) where
  Memory : Type
  start : Adversary S Memory
  named : Memory → Holding τ
  session : τ.Msg → Memory → Prog (Move S) Move.Reply ((Session τ × Request τ) × Memory)

variable (Z : Relay S)

/-- The start and one session, as `Model.Reaches` reads a network. -/
noncomputable def Relay.once (m : τ.Msg) : Adversary S (Session τ × Request τ) := fun i => do Prod.fst <$> Z.session m (← Z.start i)

/-- Makes a move and lists the first note of a step with its party and run. -/
noncomputable def listen : (x : Move S) → List (τ.Id × ℕ × Note τ) → Prog (Move S) Move.Reply (x.Reply × List (τ.Id × ℕ × Note τ))
  | .step i n x, l => .ask (.step i n x) fun r => .ret (r, ((r.elim [] (·.2)).take 1).map (i, n, ·) ++ l)
  | x, l => .ask x fun r => .ret (r, l)

/-- The first signature in the list that verifies. -/
noncomputable def firstValid (pub : τ.Pub) (k : τ.Key) (m : τ.Msg) : List (τ.Id × ℕ × Note τ) → Prog (Move S) Move.Reply (Option τ.Sig)
  | [] => pure none
  | (_, _, .signature s) :: l => do if ← (S.verify pub k m s).via fun x => call (.oracle x) then pure (some s) else firstValid pub k m l
  | _ :: l => firstValid pub k m l

/-- The network that runs the session and hands out a valid signature that a party noted in it. -/
noncomputable def Relay.network : Network S where
  Memory := Z.Memory × τ.Pub × τ.Key
  start i := (fun x => (Z.named x, x, i.1, (Z.named x).key)) <$> Z.start i
  sign m x := do
    let ((_, y), l) ← (Z.session m x.1).serve listen []
    pure (← firstValid x.2.1 x.2.2 m l, y, x.2)

/-- The start steps in the runs `K` and asks for no signature. A session steps in other runs, generates no key, signs only the given message, and
coordinates only for it and the named key. -/
structure Relay.Plain (K : τ.Id → ℕ → Prop) : Prop where
  start : ∀ i, Asks (fun x => ∀ j n y, x = .step j n y → K j n ∧ ∀ r, y ≠ .inl (.sign r)) (Z.start i)
  session : ∀ m x, Asks (fun z => Serves (· = m) z ∧ ∀ j n y, z = .step j n y → ¬ K j n ∧ (∀ c a, y ≠ .inl (.keygen c a)) ∧
    ∀ r, y = .inl (.coordinate r) → r.share.key = (Z.named x).key ∧ r.msg = m) (Z.session m x)
  names : ∀ m x, Leaves (fun o => ¬ K o.1.1.i o.1.1.run ∧ o.1.1.origin.com = (Z.named x).com) (Z.session m x)

/-- A step that notes a signature notes nothing else. -/
def Single (S : Threshold.Scheme τ O RO) : Prop := ∀ i n x c s, Leaves (fun o => ∀ σ, .signature σ ∈ o.1.2 → o.1.2 = [.signature σ]) (S.step i n x c s)

theorem Asks.mono {Q} {R : Q → Type} {P P' : Q → Prop} {p : Prog Q R α} (h : Asks P p) (e : ∀ x, P x → P' x) : Asks P' p := by
  induction p with
  | ret => trivial
  | draw p k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨e _ h.1, fun r => ih r (h.2 r)⟩

theorem asks_oracle {P : Move S → Prop} (h : ∀ x, P (.oracle x)) (p : Prog O RO α) : Asks P (p.via fun x => call (R := Move.Reply) (.oracle x)) := by
  induction p with
  | ret => trivial
  | draw p k ih => exact ih
  | ask x k ih => exact ⟨h x, ih⟩

theorem asks_listen {P : Move S → Prop} {p : Prog (Move S) Move.Reply α} (h : Asks P p) (l) : Asks P (p.serve listen l) := by
  induction p generalizing l with
  | ret => trivial
  | draw p k ih => exact fun b => ih b (h b) l
  | ask x k ih => cases x <;> exact ⟨h.1, fun r => ih r (h.2 r) _⟩

theorem network_start (i) : Z.network.start i = (fun x => (Z.named x, x, i.1, (Z.named x).key)) <$> Z.start i := rfl
theorem network_sign (m x) : Z.network.sign m x = (Z.session m x.1).serve listen [] >>= fun o =>
    firstValid x.2.1 x.2.2 m o.2 >>= fun s => pure (s, o.1.2, x.2) := rfl

variable {Z} {K : τ.Id → ℕ → Prop}

/-- Its network is honest. -/
theorem Relay.Plain.honest (h : Z.Plain K) : Z.network.Honest := by
  refine ⟨fun i => ((h.start i).mono fun x e j n r c => (e _ _ _ c).2 r rfl).bind fun _ => trivial,
    fun m x => (asks_listen ((h.session m _).mono fun _ e => e.1) _).bind fun o => Asks.bind ?_ fun _ => trivial⟩
  induction o.2 with
  | nil => trivial
  | cons y l ih =>
    unfold firstValid; split
    · trivial
    · rename_i e; cases e; exact (asks_oracle (fun _ => trivial) _).bind fun _ => by split; exacts [trivial, ih]
    · rename_i e; cases e; exact ih

variable (M : Model S)

theorem listen_forget (p : Prog (Move S) Move.Reply α) (l g) (u : α × Config S → Comp O RO β) :
    (up (p.serve M.answer g)).bind u = (up ((p.serve listen l).serve M.answer g)).bind fun o => u (o.1.1, o.2) := by
  induction p generalizing l g with
  | ret => rfl
  | draw p k ih => exact congrArg _ (funext fun b => ih b l g)
  | ask x k ih =>
    simp only [up_serve] at ih
    cases x <;> simp only [up_serve, up, Comp.sim, listen, Comp.bind, bind_assoc] <;> exact congrArg _ (funext fun o => ih ..)

/-- The list holds each signature that was noted in a run outside `K`. -/
def Heard (K : τ.Id → ℕ → Prop) (w : Threshold.Log S) (l : List (τ.Id × ℕ × Note τ)) : Prop :=
  ∀ i n x o ns, .step i n x o ns ∈ w.events → ¬ K i n → ∀ σ, .signature σ ∈ ns → (i, n, .signature σ) ∈ l

theorem ends_serve {Q σ} {R : Q → Type} {P : α → Prop} {p : Prog Q R α} (h : Leaves P p) (g : ∀ x, σ → Prog O RO (R x × σ)) (s) : Ends (P ·.1) (up (p.serve g s)) := by
  induction p generalizing s with
  | ret => exact h
  | draw p k ih => exact fun b => ih b (h b) s
  | ask x k ih => exact up_bind .. ▸ (Ends.all _).bind fun _ _ => ih _ (h _) _

theorem listen_heard (one : Single S) {P : α → Prop} {p : Prog (Move S) Move.Reply α} (hp : Leaves P p) (l) (g : Config S) (h : Heard K g.log l) :
    Ends (fun o => P o.1.1 ∧ Heard K o.2.log o.1.2) (up ((p.serve listen l).serve M.answer g)) := by
  induction p generalizing l g with
  | ret => exact ⟨hp, h⟩
  | draw p k ih => exact fun b => ih b (hp b) l g h
  | ask x k ih =>
    have other (hx : ∀ i n y, x ≠ .step i n y) : Ends (fun o => Heard K o.2.log l) (up (M.answer x g)) :=
      (answer_extends M x g).mono fun o ⟨_, l', ev, e⟩ i n y o ns a => h i n y o ns ((List.mem_append.1 (ev ▸ a)).resolve_left fun a => hx _ _ _ (e _ a).symm)
    cases x with
    | step i n y =>
      refine up_bind .. ▸ Ends.bind (P := fun o => Heard K o.2.log (((o.1.elim [] (·.2)).take 1).map (i, n, ·) ++ l)) ?_ fun o e => ih _ (hp _) _ _ e
      rw [Model.answer]; split
      · simp only [up_bind]
        refine (Ends.all _).bind fun _ _ => (ends_serve (one _ _ _ _ _) _ _).bind fun _ e _ _ _ _ _ a b y c => List.mem_append.2 ?_
        rcases List.mem_cons.1 a with a | a
        · cases a; exact .inl (by simp [e y c])
        · exact .inr (h _ _ _ _ _ a b y c)
      · exact h
    | _ => exact up_bind .. ▸ (other nofun).bind fun o e => ih _ (hp _) _ _ e

theorem serve_oracle (p : Prog O RO α) (g : Config S) : (p.via fun x => call (R := Move.Reply) (.oracle x)).serve M.answer g = (·, g) <$> p := by
  induction p with
  | ret => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg _ (funext ih)

section
variable {H : ∀ x, RO x} {pub k m} {V : τ.Sig → Prop} (hV : ∀ s, (up (S.verify pub k m s)).eval H = PMF.pure (V s))
include hV

theorem run_firstValid (l) (g : Config S) : ∃ o, (up ((firstValid pub k m l).serve M.answer g)).eval H = PMF.pure (o, g) ∧
    ∀ i n s, (i, n, .signature s) ∈ l → V s → ∃ s, o = some s ∧ V s := by
  induction l with
  | nil => exact ⟨none, rfl, nofun⟩
  | cons y l ih =>
    obtain ⟨o, e, h⟩ := ih
    unfold firstValid; split
    · contradiction
    · rename_i s _ c; cases c
      have := congrArg up (serve_oracle M (S.verify pub k m s) g)
      simp only [up_serve, up_map] at this e
      simp only [up_serve, up_bind, sim_bind, this, bind_assoc, Comp.bind, eval_bind, hV, PMF.pure_bind]
      split
      · exact ⟨some s, rfl, fun _ _ _ _ _ => ⟨s, rfl, ‹_›⟩⟩
      · exact ⟨o, e, fun _ _ _ a b => h _ _ _ ((List.mem_cons.1 a).resolve_left fun a => by cases a; contradiction) b⟩
    · rename_i no c; cases c
      exact ⟨o, e, fun _ _ _ a b => h _ _ _ ((List.mem_cons.1 a).resolve_left fun a => no _ _ _ a.symm) b⟩

theorem run_notes (l : List (Note τ)) : ∃ ok : List Prop, (up (l.mapM fun | .signature s => S.verify pub k m s | _ => pure False)).eval H =
    PMF.pure ok ∧ ((∃ v ∈ ok, v) → ∃ s, .signature s ∈ l ∧ V s) := by
  induction l with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons y l ih =>
    obtain ⟨ok, e, h⟩ := ih
    simp only [List.mapM_cons, up_bind, eval_bind]
    cases y <;> simp only [hV, up_pure, Comp.eval, PMF.pure_bind, e] <;> refine ⟨_, rfl, ?_⟩ <;> simpa using by aesop
end

theorem noDraw_eval (H : ∀ x, RO x) {p : Prog O RO α} (h : NoDraw p) : ∃ v, (up p).eval H = PMF.pure v := by
  induction p with
  | ret a => exact ⟨a, rfl⟩
  | draw => exact h.elim
  | ask x k ih => exact ih _ (h (H x))

theorem Ends.eval_le (H : ∀ x, RO x) {P : α → Prop} {c : Comp O RO α} (h : Ends P c) {u v : α → Comp O RO Bool}
    (uv : ∀ a, P a → (u a).eval H true ≤ (v a).eval H true) : (c.bind u).eval H true ≤ (c.bind v).eval H true := by
  induction c with
  | pure a => exact uv _ h
  | sample p k ih => exact bind_le fun b => ih b (h b)
  | query x k ih => exact ih _ (h _)

variable {M} in
/-- A key that is protected after the session was protected before it. -/
theorem before (hM : ¬ M.mobile) {P} {w w' : Threshold.Log S} (old : ∀ i n x o ns, .step i n x o ns ∈ w.events → K i n)
    (e : Extends (fun z => Serves P z ∧ ∀ j n y, z = .step j n y → ¬ K j n ∧ ∀ c a, y ≠ .inl (.keygen c a)) w w') {h} (p : M.Protects w' false h) :
    M.Protects w false h := by
  obtain ⟨pub, l, ev, hl⟩ := e
  have more {e} (a : e ∈ w.events) : e ∈ w'.events := ev ▸ List.mem_append_right _ a
  have split {e} (a : e ∈ w'.events) := List.mem_append.1 (ev ▸ a)
  refine ⟨p.1.imp (pub ▸ id) ?_, fun h' a => ?_⟩
  · rintro ⟨c, x, i, y, n, aux, ⟨_, _, u⟩, _, _, _, v, z⟩
    have u := (split u).resolve_left fun u => ((hl _ u).2 _ _ _ rfl).2 _ _ rfl
    exact ⟨c, x, i, pub ▸ y, n, aux, ⟨_, _, u⟩, _, _, _, (split v).resolve_left fun v => ((hl _ v).2 _ _ _ rfl).1 (old _ _ _ _ _ u), z⟩
  · have : M.Reach w' false h h' := by
      induction a with
      | first => exact .first
      | next _ a ih => obtain ⟨aux, c, x, i, y, n, _, _, u⟩ := a; exact ih.next ⟨aux, c, x, i, pub ▸ y, n, _, _, more u⟩
    have bad (i) : w.Corrupt i ↔ w'.Corrupt i := ⟨more, fun a => (split a).resolve_left fun a => (hl _ a).1⟩
    have := p.2 _ this
    simp only [Model.Fit, Model.Honest, Threshold.Log.Party, hM, false_and, pub, ← bad] at this ⊢
    exact this

/-- If the relay reaches a signature on `m` but for `ε`, the first signature of the committee verifies but for `ε`. -/
theorem Relay.Plain.signs [∀ x, Countable (RO x)] (h : Z.Plain K) (hM : ¬ M.mobile) (one : Single S) (hv : ∀ pub k m s, NoDraw (S.verify pub k m s)) (ν C m ε)
    (r : M.Reaches (.random ν) C (Z.once m) ε) : 1 - ε ≤ (law (.random ν) ((Z.network.scheme M C).first m) true).toReal := by
  have l (c : Prog O RO Prop) : (Env.random ν).law c = lazy ν c (Log.get []) := by rw [law_eq, law_random, lazy_eq]; rfl
  have back (E) (c : Comp O RO Bool) : law E c true = law E (up ((· = true) <$> down c)) True := by
    rw [up_map, up_down, law_bind_pure, PMF.map_apply, tsum_eq_single true] <;> simp
  have forth (E) (c : Comp O RO Prop) : law E c True = law E (bit c) true := by
    rw [bit, law_bind_pure, PMF.map_apply, tsum_eq_single True] <;> simp +contextual
  refine r.trans (ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_)
  rw [back, ← law_eq, l, l]
  refine Witness.lazy_le_lazy _ _ _ _ fun H => ?_
  rw [fixed_eq, fixed_eq, ← law_fixed, ← law_fixed, ← back, forth, law_fixed, law_fixed]
  simp only [Stateful.first, show (Z.network.scheme M C).keygen = Comp.bind _ _ from rfl, sign_eq, network_start,
    network_sign, bit, Model.game, Model.play, Relay.once, up_bind, up_map, up_serve, up_pure, sim_bind, bind_assoc, Comp.bind, Comp.sim]
  dsimp only [Relay.network]
  simp only [up_bind, up_map, up_serve, up_pure, sim_bind, bind_assoc, Comp.bind, Comp.sim]
  refine (Ends.all _).eval_le H fun y _ => Ends.eval_le H (up_serve .. ▸ serve_extends M (h.start _) _) ?_
  rintro o ⟨pub, l, ev, hl⟩
  have old (i n x a ns) (u : Event.step i n x a ns ∈ o.2.log.events) : K i n := (List.mem_append.1 (ev ▸ u)).elim (fun u => (hl _ u _ _ _ rfl).1) (by simp)
  simp only [← up_serve]
  rw [listen_forget M _ []]
  refine ((listen_heard (K := K) M one (h.names m o.1) [] o.2 fun _ _ _ _ _ a b => (b (old _ _ _ _ _ a)).elim).and
    (serve_extends M (asks_listen (h.session m o.1) []) _)).eval_le H ?_
  rintro ⟨⟨⟨⟨p, q⟩, x⟩, l⟩, g⟩ ⟨⟨⟨free, com⟩, heard⟩, e⟩
  choose V hV using fun s => noDraw_eval H (hv y.1 (Z.named o.1).key m s)
  by_cases live : M.Live g.log true p q
  · obtain ⟨_, _, u⟩ := live.2.1
    obtain ⟨key, msg⟩ : q.share.key = (Z.named o.1).key ∧ q.msg = m := by
      obtain ⟨-, l', ev', hl'⟩ := e
      exact (List.mem_append.1 (ev' ▸ u)).elim (fun u => ((hl' _ u).2 _ _ _ rfl).2.2 _ rfl) fun u => (free (old _ _ _ _ _ u)).elim
    have origin : p.origin = Z.named o.1 := by
      have {h'} (a : M.Line g.log true p.origin h') : h'.key = p.origin.key := by
        induction a with
        | first => rfl
        | next _ _ _ _ ih => exact ih
      have := (this live.2.2.2.2.2).symm.trans key
      revert this com; cases p.origin; cases Z.named o.1; simp +contextual
    have good := before hM old (e.trans (.refl (fun _ => False) _) (fun _ a => ⟨a.1, fun j n y b => ⟨(a.2 j n y b).1, (a.2 j n y b).2.1⟩⟩) nofun) (origin ▸ live.2.2.2.2.1)
    obtain ⟨a, ea, ha⟩ := run_firstValid M hV l g
    obtain ⟨ok, eo, ho⟩ := run_notes hV (g.log.notes p.i p.run)
    simp only [Model.delivered, Threshold.Log.signed, up_bind, up_pure, eval_bind, key, msg, show g.log.pub = y.1 from e.1.trans pub, ea, PMF.pure_bind, Comp.eval,
      if_pos good, pub]
    erw [eo, PMF.pure_bind, PMF.pure_bind]
    by_cases some : ∃ v ∈ ok, v
    · obtain ⟨σ, u, v⟩ := ho some
      obtain ⟨ev, u, u'⟩ := List.mem_flatMap.1 u
      obtain ⟨σ, rfl, v⟩ := ha p.i p.run σ (by
        cases ev with
        | corrupt => cases u'
        | step =>
          simp only [List.mem_ite_nil_right] at u'
          obtain ⟨⟨rfl, rfl⟩, u'⟩ := u'
          exact heard _ _ _ _ _ u free _ u') v
      refine (PMF.coe_le_one ..).trans ?_
      simp [Network.scheme, bit, eval_bind, hV, Comp.eval, v]
    · simp [some]
  · simp [Model.delivered, up_bind, up_pure, eval_bind, Comp.eval, live, up]

theorem cost_ends {Q} {R : Q → Type} {w : Q → ℕ} {P : α → Prop} {c : Comp Q R α} {f : α → Comp Q R β} {n m} (h : c.Cost w n) (hP : Ends P c)
    (hf : ∀ a, P a → (f a).Cost w m) : (c.bind f).Cost w (n + m) := by
  induction h with
  | pure a n => have := cost_bind (hf a hP) fun x => Comp.Cost.pure x n; rwa [bind_pure, add_comm] at this
  | sample p k n _ ih => exact .sample _ _ _ fun b => ih b (hP b)
  | query q k n _ ih => rw [add_assoc]; exact .query _ _ _ fun r => ih r (hP r)

theorem calls_oracle (o : Move S → Bool) {p : Prog O RO α} {n} (h : p.Calls (fun _ => true) n) : (p.via fun x => call (R := Move.Reply) (.oracle x)).Calls o n := by
  rw [calls_iff] at h ⊢
  refine cost_le (w := fun _ => 1) (fun _ => Bool.toNat_le _) (up_via .. ▸ cost_subst (fun x => ?_) h)
  exact .query (w := fun _ => 1) _ _ 0 fun _ => .pure _ _

/-- The network makes the moves of the relay, and one verification for each of the `k` steps of a session. -/
theorem network_calls (Z : Relay S) (o : Move S → Bool) {a b c k} (ha : ∀ i, (Z.start i).Calls o a) (hb : ∀ m x, (Z.session m x).Calls o b)
    (hk : ∀ m x, (Z.session m x).Calls (· matches .step ..) k) (hc : ∀ pub key m s, (S.verify pub key m s).Calls (fun _ => true) c) :
    (∀ i, (Z.network.start i).Calls o a) ∧ ∀ m x, (Z.network.sign m x).Calls o (b + c * k) := by
  have long {α} (p : Prog (Move S) Move.Reply α) (k l) (h : p.Calls (· matches .step ..) k) : Ends (·.2.length ≤ l.length + k) (up (p.serve listen l)) := by
    induction p generalizing k l with
    | ret => exact Nat.le_add_right ..
    | draw p _ ih => exact fun b => ih b _ _ (h b)
    | ask x _ ih =>
      cases x <;> refine fun r => (ih r _ _ (h.2 r)).mono fun _ e => e.trans ?_ <;> have := h.1 <;> simp at this ⊢
      omega
  have check (pub key m l) : (up (firstValid (S := S) pub key m l)).Cost (fun x => (o x).toNat) (c * l.length) := by
    induction l with
    | nil => exact .pure _ _
    | cons y l ih =>
      rw [List.length_cons, mul_add_one, add_comm]
      unfold firstValid; split
      · exact .pure _ _
      · rename_i e; cases e
        refine up_bind .. ▸ cost_bind ((calls_iff ..).1 (calls_oracle o (hc ..))) fun _ => ?_
        split
        exacts [.pure _ _, ih]
      · rename_i e; cases e; exact cost_bind (.pure () c) fun _ => ih
  refine ⟨fun i => calls_map _ (ha i), fun m x => ?_⟩
  refine (calls_iff ..).2 ?_
  erw [network_sign, up_bind]
  refine cost_ends ((calls_iff ..).1 (calls_serve _ (fun x s => .inr (by cases x <;> exact ⟨_, _, rfl, id⟩)) (hb ..) _)) (long _ k [] (hk ..)) fun y e => ?_
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show y.2.length ≤ k by simpa using e)
  erw [up_bind, mul_add]
  exact cost_bind (check ..) fun _ => .pure _ _

end Games.N000001
