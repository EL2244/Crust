import Common.Threshold
import Games.N000001.Signature
/-! VCVio has no game for threshold signatures. With one party and threshold 1, the game of note 000001 is EUF-CMA at each of its five levels,
counted at approval or at release. -/
open Sylvanite Common Common.Threshold Classical
namespace Games.N000001
variable {Q α β : Type} {R : Q → Type} (Γ : SigScheme Q R)

abbrev types : Types := { Id := Unit, Card := Unit, Pub := Γ.PK, Key := Γ.PK, Msg := Bytes, Sig := Γ.Sig }
def held (pk : Γ.PK) : Holding (types Γ) := ⟨pk, 1, {()}, (0 : ℕ)⟩

/-- The request is for the dealt key and names the party. -/
def Own (pk : Γ.PK) (r : Request (types Γ)) : Prop := r.share = held Γ pk ∧ () ∈ r.signers

/-- One party holds a dealt key and signs each request of its own. It notes a release also where the signer gives up. -/
noncomputable abbrev solo : Threshold.Scheme (types Γ) Q R where
  In := Empty
  Out := Option Γ.Sig
  State := Γ.PK × Γ.SK
  setup := (fun k => (k.1, fun _ => k, ())) <$> Γ.keygen
  card _ _ := ()
  given pk h := h = held Γ pk
  coins := PMF.pure ()
  step _ _ x _ k := match x with
    | .inl (.sign r) => if Own Γ k.1 r then (fun s => ((s, [.release ()]), k)) <$> onOracles (Γ.sign k.2 r.msg) else pure ((none, []), k)
    | _ => pure ((none, []), k)
  ideal _ _ x := nomatch x
  verify _ := Γ.verify

variable {Γ} (f : Committee (types Γ) → ℕ) (E : Env Q R) (release : Bool) (level : Fin 5)

/-- The note counts a party at its approval or at its release. -/
def did (w : Threshold.Log (solo Γ)) : Bool → Unit → Request (types Γ) → Prop | false => w.Approved | true => w.Answered
noncomputable def goal : Goal (solo Γ) (Forgery (types Γ)) := match release with
  | false => (Model.static f).unapproved level | true => (Model.static f).unanswered level

def request (pk : Γ.PK) (m : Bytes) : Request (types Γ) := ⟨held Γ pk, {()}, m, ()⟩

/-- Each signing query starts a new run. -/
def moves (pk : Γ.PK) : (x : Q ⊕ Bytes) → ℕ → Prog (Move (solo Γ)) Move.Reply (Two R (fun _ => Option Γ.Sig) x × ℕ)
  | .inl x, n => (·, n) <$> call (R := Move.Reply) (.oracle x)
  | .inr m, n => (fun r => (r.bind (·.1), n + 1)) <$> call (R := Move.Reply) (.step () n (.inl (.sign (request pk m))))

/-- A forger as an adversary. -/
noncomputable def plays (B : Γ.Forger (Bytes × Γ.Sig)) : Adversary (solo Γ) (Forgery (types Γ)) := fun i =>
  (fun o => ⟨held Γ i.1, o.1.1, o.1.2⟩) <$> (B i.1).serve (moves i.1) 0

/-- Answers the moves of an adversary with a signing oracle. -/
noncomputable def relay : (x : Move (solo Γ)) → Threshold.Log (solo Γ) →
    Prog (Q ⊕ Bytes) (Two R fun _ => Option Γ.Sig) (x.Reply × Threshold.Log (solo Γ))
  | .oracle x, w => .ask (.inl x) fun r => .ret (r, w)
  | .step i n (.inl t), w => if ∀ t, ¬ w.Started i n t then match t with
      | .sign r => if Own Γ w.pub r then .ask (.inr r.msg) fun s => .ret (some (s, [.release ()]), w.add (.step i n (.inl (.sign r)) s [.release ()]))
        else .ret (some (none, []), w.add (.step i n (.inl (.sign r)) none []))
      | t => .ret (some (none, []), w.add (.step i n (.inl t) none []))
    else .ret (none, w)
  | .corrupt _, w => .ret (none, w)

/-- An adversary as a forger. -/
noncomputable def forges (A : Adversary (solo Γ) (Forgery (types Γ))) : Γ.Forger (Bytes × Γ.Sig) := fun pk =>
  (fun o => (o.1.msg, o.1.sig)) <$> (A (pk, fun _ => none)).serve relay ⟨pk, []⟩

theorem own (pk : Γ.PK) (m) : Own Γ pk (request pk m) := ⟨rfl, Finset.mem_singleton_self _⟩

theorem same_ask {x : Q} {k k' : R x → Comp Q R α} (h : ∀ r, Same (k r) (k' r)) : Same (.query x k) (.query x k') :=
  fun _ _ _ => congrArg _ (funext fun _ => h ..)
theorem same_draw {p : PMF β} {k k' : β → Comp Q R α} (h : ∀ r, Same (k r) (k' r)) : Same (.sample p k) (.sample p k') :=
  fun _ _ _ => congrArg _ (funext fun _ => h ..)
theorem same_unit (b : β) (k : β → Comp Q R α) : Same (.sample (PMF.pure b) k) (k b) := fun _ _ _ => PMF.pure_bind ..

theorem link (bad) (p : Prog Q R α) : (onOracles p).serve ((solo Γ).link bad ()) () = (·, ()) <$> p := by
  induction p with
  | ret => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg _ (funext ih)

/-- The messages that were signed, with the answers. -/
noncomputable def signed (pk : Γ.PK) (l : List (Event (solo Γ))) : List (Bytes × Option Γ.Sig) := l.filterMap fun
  | .step _ _ (.inl (.sign r)) s _ => if Own Γ pk r then some (r.msg, s) else none
  | _ => none

/-- Nobody is corrupt, no key is announced, and each request of the party's own was answered. -/
def Calm (w : Threshold.Log (solo Γ)) : Prop := ∀ e ∈ w.events, ∃ n x o l, e = .step () n x o l ∧ (∀ k, .key k ∉ l) ∧
  ∀ r, x = .inl (.sign r) → Own Γ w.pub r → .release () ∈ l

theorem answer_eq (k : Γ.PK × Γ.SK) (w : Threshold.Log (solo Γ)) (hw : ¬ w.Corrupt ()) (n t) (fresh : ∀ t, ¬ w.Started () n t) :
    (Model.static f).answer (.step () n (.inl t)) ⟨w, fun _ => k, ()⟩ = .draw (PMF.pure ()) fun _ =>
      (fun x => (some x.1.1, ⟨w.add (.step () n (.inl t) x.1.1.1 x.1.1.2), fun _ => x.1.2, ()⟩)) <$>
        ((solo Γ).step () n (.inl t) () k).serve ((solo Γ).link w.Corrupt ()) () := by
  rw [Model.answer, if_pos ⟨hw, trivial, fun _ => fresh⟩]
  refine congrArg _ (funext fun _ => congrArg (Prog.bind _) (funext fun x => ?_))
  obtain ⟨⟨y, s⟩, ⟨⟩⟩ := x
  dsimp only [Function.comp]; congr; funext ⟨⟩; simp

theorem answer_step (k : Γ.PK × Γ.SK) (w : Threshold.Log (solo Γ)) (hw : ¬ w.Corrupt ()) (n r) (fresh : ∀ t, ¬ w.Started () n t) (own : Own Γ k.1 r) :
    Same (up ((Model.static f).answer (.step () n (.inl (.sign r))) ⟨w, fun _ => k, ()⟩)) ((up (Γ.sign k.2 r.msg)).bind fun s =>
      .pure (some (s, [.release ()]), ⟨w.add (.step () n (.inl (.sign r)) s [.release ()]), fun _ => k, ()⟩)) := by
  rw [answer_eq f k w hw n _ fresh]
  refine (same_unit () _).trans ?_
  have := congrArg up (link w.Corrupt (Γ.sign k.2 r.msg))
  simp only [if_pos own, up_serve, up_map, sim_bind, bind_assoc] at this ⊢
  rw [this, bind_assoc]
  exact .refl _

theorem relayed (k : Γ.PK × Γ.SK) (A : Prog (Move (solo Γ)) Move.Reply α) (w : Threshold.Log (solo Γ)) (pub : w.pub = k.1) (calm : Calm w) :
    Same (up ((A.serve relay w).serve (Γ.oracle k.2) (signed k.1 w.events)))
      ((up (A.serve (Model.static f).answer ⟨w, fun _ => k, ()⟩)).bind fun o => .pure ((o.1, o.2.log), signed k.1 o.2.log.events)) ∧
    Leaves (fun o => o.2.pub = k.1 ∧ Calm o.2) (A.serve relay w) := by
  induction A generalizing w with
  | ret a => exact ⟨.refl _, pub, calm⟩
  | draw p g ih => exact ⟨same_draw fun b => (ih b w pub calm).1, fun b => (ih b w pub calm).2⟩
  | ask x g ih =>
    have clean : ¬ w.Corrupt () := fun h => by obtain ⟨_, _, _, _, h, _⟩ := calm _ h; cases h
    have more (n x o l) (hl : (∀ k, Note.key k ∉ l) ∧ ∀ r, x = .inl (.sign r) → Own Γ w.pub r → .release () ∈ l) : Calm (w.add (.step () n x o l)) := fun e he => by
      rcases List.mem_cons.1 he with rfl | he
      exacts [⟨_, _, _, _, rfl, hl⟩, calm e he]
    have idle (n t) (fresh : ∀ t, ¬ w.Started () n t) (h : (solo Γ).step () n (.inl t) () k = pure ((none, []), k))
        (h' : signed k.1 (.step () n (.inl t) none [] :: w.events) = signed k.1 w.events) (no : ∀ r, t = .sign r → ¬ Own Γ w.pub r) (g : _ → Prog _ _ α)
        (ih : ∀ r w, w.pub = k.1 → Calm w → Same (up (((g r).serve relay w).serve (Γ.oracle k.2) (signed k.1 w.events)))
          ((up ((g r).serve (Model.static f).answer ⟨w, fun _ => k, ()⟩)).bind fun o => .pure ((o.1, o.2.log), signed k.1 o.2.log.events))) :
        Same (up (((g (some (none, []))).serve relay (w.add (.step () n (.inl t) none []))).serve (Γ.oracle k.2) (signed k.1 w.events)))
          ((up ((Prog.ask (R := Move.Reply) (.step () n (.inl t)) g).serve (Model.static f).answer ⟨w, fun _ => k, ()⟩)).bind
            fun o => .pure ((o.1, o.2.log), signed k.1 o.2.log.events)) := by
      rw [← h']
      refine (ih _ (w.add _) pub (more _ _ _ _ (by simpa))).trans ?_
      rw [Prog.serve, answer_eq f k w clean n _ fresh, h]
      exact .symm (same_unit () _)
    match x, g, ih with
    | .oracle x, g, ih => exact ⟨same_ask fun r => (ih r w pub calm).1, fun r => (ih r w pub calm).2⟩
    | .corrupt (), g, ih =>
      refine ⟨?_, (ih _ w pub calm).2⟩
      rw [Prog.serve, Prog.serve, Model.answer, if_neg fun h => h.1]; exact (ih _ w pub calm).1
    | .step () n (.inl t), g, ih =>
      by_cases fresh : ∀ t, ¬ w.Started () n t
      · cases t with
        | sign r =>
          by_cases own : Own Γ k.1 r
          · simp only [Prog.serve, relay, if_pos fresh, pub, if_pos own]
            refine ⟨?_, fun s => (ih _ (w.add _) pub (more _ _ _ _ (by simp))).2⟩
            refine .trans ?_ (.symm (.bind (((up_bind _ _).symm ▸ (answer_step f k w clean n r fresh own).bind fun _ => .refl _ :) ) fun _ => .refl _))
            simp only [Prog.bind, Prog.serve, SigScheme.oracle, bind_assoc, Comp.bind]
            erw [up_bind, up_map, bind_assoc]
            refine (Same.refl _).bind fun s => ?_
            have := (ih (some (s, [.release ()])) (w.add (.step () n (.inl (.sign r)) s [.release ()])) pub (more _ _ _ _ (by simp))).1
            simpa [signed, Log.add, own, Comp.bind] using this
          · have := idle n (.sign r) fresh (if_neg own) (by simp [signed, own]) (by simpa [pub]) g fun r w a b => (ih r w a b).1
            simp only [Prog.serve, relay, if_pos fresh, pub, if_neg own] at this ⊢
            exact ⟨this, (ih _ (w.add _) pub (more _ _ _ _ (by simpa [pub]))).2⟩
        | _ =>
          rw [Prog.serve, relay, if_pos fresh]; swap; · exact nofun
          exact ⟨idle n _ fresh rfl rfl (fun _ h => by cases h) g fun r w a b => (ih r w a b).1, (ih _ (w.add _) pub (more _ _ _ _ (by simp))).2⟩
      · simp only [Prog.serve, relay, if_neg fresh]
        rw [Model.answer, if_neg fun h => fresh (h.2.2 rfl)]
        exact ih _ w pub calm

theorem moved (k : Γ.PK × Γ.SK) (B : Prog (Q ⊕ Bytes) (Two R fun _ => Option Γ.Sig) α) (n : ℕ) (w : Threshold.Log (solo Γ)) (pub : w.pub = k.1)
    (old : ∀ m t, w.Started () m t → m < n) :
    Same ((up (((B.serve (moves k.1) n).serve relay w).serve (Γ.oracle k.2) (signed k.1 w.events))).bind fun o => .pure (o.1.1.1, o.2))
      (up (B.serve (Γ.oracle k.2) (signed k.1 w.events))) := by
  induction B generalizing n w with
  | ret a => exact .refl _
  | draw p g ih => exact same_draw fun b => ih b n w pub old
  | ask x g ih =>
    rcases x with x | m
    · exact same_ask fun r => ih r n w pub old
    · have fresh : ∀ t, ¬ w.Started () n t := fun t h => (old _ _ h).false
      simp only [Prog.serve, moves, call, Functor.map, Prog.bind, relay, if_pos fresh, pub, if_pos (own k.1 m), Function.comp]
      erw [up_bind, bind_assoc, up_bind (Γ.oracle k.2 (.inr m) _), up_map, bind_assoc, bind_assoc]
      refine (Same.refl _).bind fun s => ?_
      have := ih s (n + 1) (w.add (.step () n (.inl (.sign (request k.1 m))) s [.release ()])) pub fun m t ⟨_, _, h⟩ => by
        rcases List.mem_cons.1 h with h | h
        · cases h; omega
        · exact (old _ _ ⟨_, _, h⟩).trans n.lt_succ_self
      simpa [signed, Log.add, own, Comp.bind] using this

/-- In a calm log, a win is a valid signature under the dealt key on a message that was not signed. -/
theorem wins (w : Threshold.Log (solo Γ)) (calm : Calm w) (F : Forgery (types Γ)) :
    (Model.static f).Protects w (strictAt level) F.origin ∧ (Model.static f).New w (did w release) release level F →
      F.origin = held Γ w.pub ∧ F.msg ∉ (signed w.pub w.events).map Prod.fst := by
  rintro ⟨⟨born, -⟩, new⟩
  obtain e : F.origin = held Γ w.pub := born.resolve_right fun ⟨_, _, _, _, _, _, _, _, _, _, h, hk⟩ => by
    obtain ⟨_, _, _, _, h', no⟩ := calm _ h; cases h'; exact no.1 _ hk
  refine ⟨e, fun h => new _ .first ?_⟩
  simp only [signed, List.mem_map, List.mem_filterMap] at h
  obtain ⟨⟨m, s⟩, ⟨ev, hev, h⟩, hm⟩ := h
  split at h
  · rename_i i n r o l
    split_ifs at h with own
    obtain ⟨msg, -⟩ := Prod.mk.inj (Option.some.inj h)
    have did : did w release () r := by
      obtain ⟨_, _, _, _, h', no⟩ := calm _ hev; cases h'
      cases release
      exacts [⟨(), rfl, n, o, l, hev⟩, ⟨(), (), rfl, n, ⟨o, l, hev⟩, _, o, l, hev, no.2 _ rfl own⟩]
    have For : r.share = F.origin ∧ r.msg = F.msg := ⟨own.1.trans e.symm, msg.trans hm⟩
    have enough (P : Unit → Prop) (h : P ()) : (Model.static f).Enough w F.origin P := by
      rw [e, Model.Enough]; exact Finset.card_pos.2 ⟨(), by simp [held, h]⟩
    fin_cases level
    exacts [⟨r, For, (), by simp [e, held], did⟩, enough _ ⟨r, For, did⟩, ⟨r, For, enough _ did⟩,
      ⟨r, For, enough _ did, fun _ _ _ _ => did, fun _ _ _ _ => ⟨own.2, fun _ => nofun⟩⟩, ⟨r, For, enough _ did, fun _ _ _ => did, fun _ _ _ _ => ⟨own.2, nofun⟩⟩]
  · cases h

/-- Only requests for the dealt key were made. -/
def Plain (w : Threshold.Log (solo Γ)) : Prop := ∀ e ∈ w.events, ∃ n m s, e = .step () n (.inl (.sign (request w.pub m))) s [.release ()]

theorem plain (pk : Γ.PK) (B : Prog (Q ⊕ Bytes) (Two R fun _ => Option Γ.Sig) α) (n : ℕ) (w : Threshold.Log (solo Γ)) (pub : w.pub = pk)
    (old : ∀ m t, w.Started () m t → m < n) (h : Plain w) : Leaves (fun o => o.2.pub = pk ∧ Plain o.2) ((B.serve (moves pk) n).serve relay w) := by
  induction B generalizing n w with
  | ret a => exact ⟨pub, h⟩
  | draw p g ih => exact fun b => ih b n w pub old h
  | ask x g ih =>
    rcases x with x | m
    · exact fun r => ih r n w pub old h
    · have fresh : ∀ t, ¬ w.Started () n t := fun t h => (old _ _ h).false
      simp only [Prog.serve, moves, call, Functor.map, Prog.bind, relay, if_pos fresh, pub, if_pos (own pk m), Function.comp]
      refine fun s => ih s (n + 1) (w.add _) pub (fun m t ⟨_, _, h⟩ => ?_) fun e he => ?_
      · rcases List.mem_cons.1 h with h | h
        · cases h; omega
        · exact (old _ _ ⟨_, _, h⟩).trans n.lt_succ_self
      · rcases List.mem_cons.1 he with rfl | he
        exacts [⟨n, m, s, by subst pub; rfl⟩, h e he]

theorem wins' (w : Threshold.Log (solo Γ)) (h : Plain w) (m s) (new : m ∉ (signed w.pub w.events).map Prod.fst) :
    (Model.static f).Protects w (strictAt level) (held Γ w.pub) ∧ (Model.static f).New w (did w release) release level ⟨held Γ w.pub, m, s⟩ := by
  have honest (H) : (Model.static f).Honest w H () := ⟨⟨(), rfl, trivial⟩, fun ⟨_, _, c, _⟩ => by obtain ⟨_, _, _, c⟩ := h _ c; cases c⟩
  have enough (P : Unit → Prop) : (Model.static f).Enough w (held Γ w.pub) P → P () := fun e => by
    obtain ⟨⟨⟩, e⟩ := Finset.card_pos.1 e; exact (Finset.mem_filter.1 e).2.resolve_right (not_not.2 (honest _))
  have stay (b new) : ¬ (Model.static f).Agreed w b (held Γ w.pub) new := fun ⟨aux, a⟩ => by
    have no : ¬ w.Party () fun i => ∃ run, w.Started i run (.reshare (held Γ w.pub) new aux) := fun ⟨_, _, _, _, _, c⟩ => by
      obtain ⟨_, _, _, c⟩ := h _ c; cases c
    cases b
    · obtain ⟨⟨⟩, _, a⟩ := a; exact no a
    · exact no (enough _ a)
  have app (r : Request (types Γ)) (e : r.msg = m) : ¬ w.Approved () r := fun ⟨_, _, _, o, _, c⟩ => by
    obtain ⟨_, _, _, c'⟩ := h _ c; cases c'
    exact new (List.mem_map.2 ⟨(_, o), List.mem_filterMap.2 ⟨_, c, if_pos (own ..)⟩, e⟩)
  have did (r : Request (types Γ)) (e : r.msg = m) : ¬ did w release () r := by
    cases release
    exacts [app r e, fun ⟨_, i, c, n, a, _⟩ => app r e ⟨i, c, n, a⟩]
  refine ⟨⟨.inl rfl, fun H r => ?_⟩, fun H r => ?_⟩
  · obtain rfl : H = held Γ w.pub := by
      induction r with
      | first => rfl
      | next _ a ih => exact (stay _ _ (ih ▸ a)).elim
    have : Finset.filter (fun c => ¬ (Model.static f).Honest w (held Γ w.pub) c) (held Γ w.pub).com.parties = ∅ :=
      Finset.filter_eq_empty_iff.2 fun _ _ => not_not.2 (honest _)
    rw [Model.Fit, this]; exact ⟨Nat.one_pos, Nat.zero_le _⟩
  · obtain rfl : H = held Γ w.pub := by
      induction r with
      | first => rfl
      | next _ a _ _ ih => exact (stay _ _ (ih ▸ a)).elim
    fin_cases level
    exacts [fun ⟨r, F, _, _, d⟩ => did r F.2 d, fun e => let ⟨r, F, d⟩ := enough _ e; did r F.2 d, fun ⟨r, F, e⟩ => did r F.2 (enough _ e),
      fun ⟨r, F, e, _⟩ => did r F.2 (enough _ e), fun ⟨r, F, e, _⟩ => did r F.2 (enough _ e)]

theorem law_same {c c' : Comp Q R α} (h : Same c c') : law E c = law E c' := by
  unfold law; congr; funext s; rw [h]

theorem serve_map {G σ : Type} {RG : G → Type} (h : ∀ x, σ → Prog Q R (RG x × σ)) (g : α → β) (p : Prog G RG α) (s) :
    (g <$> p).serve h s = (fun o => (g o.1, o.2)) <$> p.serve h s := up_bijective.1 <| by
  simp only [up_serve, up_map, sim_bind, Comp.sim]

theorem leaves_le {G σ τ : Type} {RG : G → Type} (h : ∀ x, τ → Prog Q R (RG x × τ)) (o : ∀ x, σ → PMF (R x × σ)) {P : α → Prop} {p : Prog G RG α}
    (hp : Leaves P p) {u v : α × τ → Comp Q R Bool} (uv : ∀ a s, P a.1 → ((u a).run o s).map Prod.fst true ≤ ((v a).run o s).map Prod.fst true) (t s) :
    (((up (p.serve h t)).bind u).run o s).map Prod.fst true ≤ (((up (p.serve h t)).bind v).run o s).map Prod.fst true := by
  induction p generalizing t s with
  | ret a => exact uv _ _ hp
  | draw p k ih => simp only [Prog.serve, up, Comp.bind, Comp.run, PMF.map_bind]; exact bind_le fun b => ih b (hp b) t s
  | ask x k ih =>
    rw [Prog.serve]; erw [up_bind]; simp only [bind_assoc]; rw [run_bind, run_bind, PMF.map_bind, PMF.map_bind]
    exact bind_le fun r => ih _ (hp _) _ _

/-- The adversary under the relay and the signing oracle, and then a verdict on a signature under `key`. -/
noncomputable def judged (A : Adversary (solo Γ) (Forgery (types Γ))) (key : Γ.PK → Forgery (types Γ) → Γ.PK)
    (P : Γ.PK → Forgery (types Γ) → Threshold.Log (solo Γ) → Prop) : Comp Q R Bool :=
  (up Γ.keygen).bind fun k => (up (((A (k.1, fun _ => none)).serve relay ⟨k.1, []⟩).serve (Γ.oracle k.2) [])).bind fun o =>
    bit ((up (Γ.verify (key k.1 o.1.1) o.1.1.msg o.1.1.sig)).bind fun v => .pure (v ∧ P k.1 o.1.1 o.1.2))

theorem adv_judged (A) : (Model.static f).adv E ∅ (goal f release level) A = (law E (judged A (fun _ F => F.origin.key) fun _ F w =>
    (Model.static f).Protects w (strictAt level) F.origin ∧ (Model.static f).New w (did w release) release level F) true).toReal := by
  rw [show goal f release level = (Model.static f).forged level fun w => (Model.static f).New w (did w release) release level by cases release <;> rfl,
    Model.adv, pr_eq, law_same E (c' := judged ..)]
  simp only [bit, Model.game, Model.play, up_bind, up_map, bind_assoc, Comp.bind, judged]
  refine (Same.refl _).bind fun k => .symm (((relayed f k _ ⟨k.1, []⟩ rfl nofun).1.bind fun _ => .refl _).trans ?_)
  simp only [bind_assoc, Comp.bind, Model.forged, Model.valid, up_bind, up_pure, and_assoc, Finset.toList_empty, List.map_nil,
    Finset.notMem_empty, if_false]
  exact .refl _

theorem euf_judged (A) : Γ.euf E (forges A) =
    (law E (judged A (fun pk _ => pk) fun pk F w => F.msg ∉ (signed pk w.events).map Prod.fst) true).toReal := by
  rw [SigScheme.euf, pr_eq, law_same E (c' := judged ..)]
  simp only [bit, forges, serve_map, up_map, up_bind, up_pure, bind_assoc, Comp.bind, judged]
  refine (Same.refl _).bind fun k => ?_
  have h := (relayed (fun _ => 0) k (A (k.1, fun _ => none)) ⟨k.1, []⟩ rfl nofun).1
  refine (h.bind fun _ => .refl _).trans (.symm ((h.bind fun _ => .refl _).trans ?_))
  simp only [bind_assoc, Comp.bind]; exact .refl _

theorem verdict_le {σ} (o : ∀ x, σ → PMF (R x × σ)) (c : Comp Q R Prop) {P P' : Prop} (h : P → P') (s) :
    ((bit (c.bind fun v => .pure (v ∧ P))).run o s).map Prod.fst true ≤ ((bit (c.bind fun v => .pure (v ∧ P'))).run o s).map Prod.fst true := by
  simp only [bit, bind_assoc, Comp.bind, run_bind, Comp.run, PMF.map_bind, PMF.pure_map]
  exact bind_le fun v => by by_cases a : v.1 <;> by_cases b : P <;> simp [a, b, h]

/-- A threshold forger against one party is an EUF-CMA forger. -/
theorem solo_le (A) : (Model.static f).adv E ∅ (goal f release level) A ≤ Γ.euf E (forges A) := by
  rw [adv_judged, euf_judged]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (bind_le fun s => ?_)
  simp only [judged]; rw [run_bind, run_bind, PMF.map_bind, PMF.map_bind]
  refine bind_le fun k => leaves_le _ _ (relayed f k.1 _ ⟨k.1.1, []⟩ rfl nofun).2 (fun a s ⟨pub, calm⟩ => ?_) _ _
  by_cases e : a.1.1.origin.key = k.1.1
  · rw [e]; exact verdict_le _ _ (fun h => pub ▸ (wins f release level _ calm _ h).2) _
  · refine (verdict_le _ _ (P' := False) (fun h => e (pub ▸ congrArg (·.key) (wins f release level _ calm _ h).1)) _).trans ?_
    simp [bit, run_bind, Comp.run, PMF.map_bind, PMF.pure_map]

/-- An EUF-CMA forger wins the threshold game against one party as often. -/
theorem solo_eq (B) : (Model.static f).adv E ∅ (goal f release level) (plays B) = Γ.euf E B := by
  have back : Γ.euf E (forges (plays B)) = Γ.euf E B := by
    rw [SigScheme.euf, SigScheme.euf, pr_eq, pr_eq, law_same E]
    simp only [bit, forges, plays, serve_map, up_map, up_bind, up_pure, bind_assoc, Comp.bind]
    refine (Same.refl _).bind fun k => .trans ?_ ((moved k (B k.1) 0 ⟨k.1, []⟩ rfl fun _ _ ⟨_, _, h⟩ => nomatch h).bind fun _ => .refl _)
    simp only [bind_assoc, Comp.bind]; exact .refl _
  refine le_antisymm (back ▸ solo_le f E release level _) ?_
  rw [← back, adv_judged, euf_judged]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (bind_le fun s => ?_)
  simp only [judged, plays, serve_map, up_map, bind_assoc, Comp.bind]; rw [run_bind, run_bind, PMF.map_bind, PMF.map_bind]
  refine bind_le fun k => leaves_le _ _ (plain k.1.1 (B _) 0 ⟨k.1.1, []⟩ rfl (fun _ _ ⟨_, _, h⟩ => nomatch h) nofun) (fun a s ⟨pub, h⟩ => ?_) _ _
  exact verdict_le _ _ (fun new => pub ▸ wins' f release level _ h _ _ (pub ▸ new)) _

/-- With one mark, counting by marks changes nothing. -/
theorem unreleased_eq : (Model.static f : Model (solo Γ)).unreleased level = (Model.static f).unanswered level := by
  have e (w : Threshold.Log (solo Γ)) : w.Answered = w.Released () := funext₂ fun _ _ => propext ⟨fun ⟨_, h⟩ => h, fun h => ⟨_, h⟩⟩
  simp only [Model.unreleased, Model.unanswered, e, Unique.forall_iff]

theorem calls_map {G : Type} {RG : G → Type} {o} {p : Prog G RG α} {n} (g : α → β) (h : p.Calls o n) : (g <$> p).Calls o n := by
  rw [calls_iff, up_map, cost_map, ← calls_iff]; exact h

theorem calls_serve {G G' σ : Type} {RG : G → Type} {RG' : G' → Type} {o o'} (h : ∀ x, σ → Prog G' RG' (RG x × σ))
    (one : ∀ x s, (∃ a, h x s = .ret a) ∨ ∃ (y : G') (g : RG' y → _), h x s = .ask y (fun r => .ret (g r)) ∧ (o' y → o x)) {p : Prog G RG α} {n}
    (hp : p.Calls o n) (s) : (p.serve h s).Calls o' n := by
  have mono {p : Prog G' RG' (α × σ)} {m n} (e : m ≤ n) (h : p.Calls o' m) : p.Calls o' n := by
    induction p generalizing m n with
    | ret => trivial
    | draw p k ih => exact fun b => ih b e (h b)
    | ask x k ih => exact ⟨h.1.trans e, fun r => ih r (Nat.sub_le_sub_right e _) (h.2 r)⟩
  induction p generalizing n s with
  | ret => trivial
  | draw p k ih => exact fun b => ih b (hp b) s
  | ask x k ih =>
    change Prog.Calls _ (Prog.bind (h x s) _) _
    obtain ⟨a, e⟩ | ⟨y, g, e, le⟩ := one x s <;> rw [e]
    · exact mono (Nat.sub_le ..) (ih _ (hp.2 _) _)
    · have : (o' y).toNat ≤ (o x).toNat := by revert le; cases o' y <;> cases o x <;> simp
      exact ⟨this.trans hp.1, fun r => mono (Nat.sub_le_sub_left this _) (ih _ (hp.2 _) _)⟩

/-- Both translations keep the counts of oracle calls (`b = true`) and of signing queries against other moves (`b = false`). -/
theorem solo_calls (b : Bool) (n) :
    (∀ (B : Γ.Forger (Bytes × Γ.Sig)) i, (B i.1).Calls (·.isLeft == b) n → (plays B i).Calls (·.isOracle == b) n) ∧
    ∀ A (pk : Γ.PK), (A (pk, fun _ => none)).Calls (·.isOracle == b) n → (forges A pk).Calls (·.isLeft == b) n := by
  refine ⟨fun B i h => calls_map _ (calls_serve _ (fun x s => .inr ?_) h _), fun A pk h => calls_map _ (calls_serve _ (fun x s => ?_) h _)⟩
  · cases x <;> exact ⟨_, _, rfl, id⟩
  · unfold relay
    repeat' split
    all_goals first | exact .inl ⟨_, rfl⟩ | exact .inr ⟨_, _, rfl, id⟩

end Games.N000001
