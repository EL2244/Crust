import Games.N000001.Committee
/-! With one party and threshold 1, the strong goal of note 000001 is SUF-CMA at each level, if no two signatures have the same mark. -/
open Sylvanite Common Common.Threshold Classical
namespace Games.N000001.Strong
variable {Q Y α β : Type} {R : Q → Type} (Γ : SigScheme Q R)

abbrev types (Y : Type) : Types := { Id := Unit, Card := Unit, Pub := Γ.PK, Key := Γ.PK, Msg := Bytes, Sig := Γ.Sig, Mark := Y }
variable {Γ} (μ : Γ.Sig → Y)
def held (pk : Γ.PK) : Holding (types Γ Y) := ⟨pk, 1, {()}, (0 : ℕ)⟩

/-- The message of a request for the dealt key that names the party. -/
noncomputable def asked (pk : Γ.PK) : Command (types Γ Y) ⊕ Empty → Option Bytes
  | .inl (.sign r) => if r.share = held pk ∧ () ∈ r.signers then some r.msg else none
  | _ => none
def marks (s : Option Γ.Sig) : List (Note (types Γ Y)) := s.toList.map fun s => .release (μ s)

/-- One party holds a dealt key, signs each request of its own and notes the mark of the signature. -/
noncomputable abbrev solo : Threshold.Scheme (types Γ Y) Q R where
  In := Empty
  Out := Option Γ.Sig
  State := Γ.PK × Γ.SK
  setup := (fun k => (k.1, fun _ => k, ())) <$> Γ.keygen
  card _ _ := ()
  given pk h := h = held pk
  coins := PMF.pure ()
  step _ _ x _ k := (asked k.1 x).elim (pure ((none, []), k)) fun m => (fun s => ((s, marks μ s), k)) <$> onOracles (Γ.sign k.2 m)
  ideal _ _ x := nomatch x
  verify _ := Γ.verify
def marking : Marking (solo μ) := { mark _ _ _ s := pure (μ s) }

def request (pk : Γ.PK) (m : Bytes) : Request (types Γ Y) := ⟨held pk, {()}, m, ()⟩
def moves (pk : Γ.PK) : (x : Q ⊕ Bytes) → ℕ → Prog (Move (solo μ)) Move.Reply (Two R (fun _ => Option Γ.Sig) x × ℕ)
  | .inl x, n => (·, n) <$> call (R := Move.Reply) (.oracle x)
  | .inr m, n => (fun r => (r.bind (·.1), n + 1)) <$> call (R := Move.Reply) (.step () n (.inl (.sign (request pk m))))

/-- A forger as an adversary, which names its signature twice. -/
noncomputable def plays (B : Γ.Forger (Bytes × Γ.Sig)) : Adversary (solo μ) (Forgery (types Γ Y) × Γ.Sig) := fun i =>
  (fun o => (⟨held i.1, o.1.1, o.1.2⟩, o.1.2)) <$> (B i.1).serve (moves μ i.1) 0

/-- Answers the moves of an adversary with a signing oracle. -/
noncomputable def relay : (x : Move (solo μ)) → Threshold.Log (solo μ) →
    Prog (Q ⊕ Bytes) (Two R fun _ => Option Γ.Sig) (x.Reply × Threshold.Log (solo μ))
  | .oracle x, w => .ask (.inl x) fun r => .ret (r, w)
  | .step i n x, w => if x.isLeft → ∀ t, ¬ w.Started i n t then (asked w.pub x).elim (.ret (some (none, []), w.add (.step i n x none []))) fun m =>
      .ask (.inr m) fun s => .ret (some (s, marks μ s), w.add (.step i n x s (marks μ s))) else .ret (none, w)
  | .corrupt _, w => .ret (none, w)

/-- An adversary as a forger, which outputs the first signature. -/
noncomputable def forges (A : Adversary (solo μ) (Forgery (types Γ Y) × Γ.Sig)) : Γ.Forger (Bytes × Γ.Sig) := fun pk =>
  (fun o => (o.1.1.msg, o.1.1.sig)) <$> (A (pk, fun _ => none)).serve (relay μ) ⟨pk, []⟩

variable {μ} (f : Committee (types Γ Y) → ℕ) (E : Env Q R) (level : Fin 5)

/-- The messages that were signed, with the answers. -/
noncomputable def signed (w : Threshold.Log (solo μ)) : List (Bytes × Option Γ.Sig) := w.events.filterMap fun
  | .step _ _ x s _ => (asked w.pub x).map (·, s)
  | _ => none

/-- Each event is a step that notes the mark of its answer, and a run starts once. -/
def Calm (w : Threshold.Log (solo μ)) : Prop := (∀ e ∈ w.events, ∃ n t s, e = .step () n (.inl t) s (marks μ s) ∧ (asked w.pub (.inl t) = none → s = none)) ∧
  ∀ n x s l x' s' l', .step () n x s l ∈ w.events → .step () n x' s' l' ∈ w.events → x = x' ∧ s = s'

theorem link (bad) (p : Prog Q R α) : (onOracles p).serve ((solo μ).link bad ()) () = (·, ()) <$> p := by
  induction p with
  | ret => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg _ (funext ih)

theorem Calm.add {w : Threshold.Log (solo μ)} (h : Calm w) {n t} (fresh : ∀ t, ¬ w.Started () n t) (s) (hs : asked w.pub (.inl t) = none → s = none) :
    Calm (w.add (.step () n (.inl t) s (marks μ s))) := by
  have no (x s l) (a : Event.step () n x s l ∈ w.events) : False := by
    obtain ⟨_, _, _, e, -⟩ := h.1 _ a; cases e; exact fresh _ ⟨_, _, a⟩
  refine ⟨List.forall_mem_cons.2 ⟨⟨n, t, s, rfl, hs⟩, h.1⟩, fun _ _ _ _ _ _ _ a b => ?_⟩
  rcases List.mem_cons.1 a with c | a <;> rcases List.mem_cons.1 b with d | b
  · cases c; cases d; exact ⟨rfl, rfl⟩
  · cases c; exact (no _ _ _ b).elim
  · cases d; exact (no _ _ _ a).elim
  · exact h.2 _ _ _ _ _ _ _ a b

/-- The state of the game while the party holds the key `k`. -/
def Holds (k : Γ.PK × Γ.SK) (g : Config (solo μ)) : Prop := g = ⟨g.log, fun _ => k, ()⟩ ∧ g.log.pub = k.1 ∧ Calm g.log

theorem holds (k : Γ.PK × Γ.SK) : Holds (μ := μ) k ⟨⟨k.1, []⟩, fun _ => k, ()⟩ := ⟨rfl, rfl, nofun, fun _ _ _ _ _ _ _ => nofun⟩

theorem answer_eq (k : Γ.PK × Γ.SK) (x : Move (solo μ)) (w : Threshold.Log (solo μ)) (pub : w.pub = k.1) (calm : Calm w) :
    Same (up ((relay μ x w).serve (Γ.oracle k.2) (signed w))) ((up ((Model.static f).answer x ⟨w, fun _ => k, ()⟩)).bind fun o => .pure ((o.1, o.2.log), signed o.2.log)) ∧
    Ends (fun o => Holds k o.2) (up ((Model.static f).answer x ⟨w, fun _ => k, ()⟩)) := by
  match x with
  | .oracle x => exact ⟨.refl _, fun _ => ⟨rfl, pub, calm⟩⟩
  | .corrupt () => rw [Model.answer, if_neg fun h => h.1]; exact ⟨.refl _, rfl, pub, calm⟩
  | .step () n (.inl t) =>
    rw [Model.answer, relay]
    by_cases fresh : (Sum.inl t : _ ⊕ Empty).isLeft → ∀ t, ¬ w.Started () n t
    · rw [if_pos fresh, if_pos ⟨fun h => (by obtain ⟨_, _, _, h, _⟩ := calm.1 _ h; cases h), trivial, fresh⟩, pub]
      have u (i : DecidableEq Unit) : @Function.update _ _ i (fun _ => k) () k = fun _ => k := by funext ⟨⟩; simp
      cases e : asked k.1 (.inl t) with
      | none =>
        simp only [e, Option.elim, up_bind, up_sample, Comp.bind]
        refine ⟨.symm ((same_unit () _).trans ?_), fun _ => ⟨congrArg (Config.mk _ · _) (u _), pub, calm.add (fresh rfl) none fun _ => rfl⟩⟩
        simp only [Prog.serve, pure, up, Comp.bind, signed, Log.add, pub, e, List.filterMap_cons, Option.map]
        exact .refl _
      | some m =>
        have := congrArg up (link (μ := μ) w.Corrupt (Γ.sign k.2 m))
        simp only [e, Option.elim, up_bind, up_sample, Comp.bind, up_serve, up_map, sim_bind, bind_assoc, Comp.sim, up_pure] at this ⊢
        simp only [this, bind_assoc, Comp.bind]
        refine ⟨.symm ((same_unit () _).trans ?_), fun _ => (Ends.all _).bind fun s _ =>
          ⟨congrArg (Config.mk _ · _) (u _), pub, calm.add (fresh rfl) s (by simp [pub, e])⟩⟩
        simp only [up, Comp.sim, SigScheme.oracle, up_map, bind_assoc, Comp.bind, signed, Log.add, pub, e, List.filterMap_cons, Option.map]
        exact .refl _
    · rw [if_neg fresh, if_neg fun h => fresh h.2.2]; exact ⟨.refl _, rfl, pub, calm⟩

theorem relayed (k : Γ.PK × Γ.SK) (A : Prog (Move (solo μ)) Move.Reply α) (g : Config (solo μ)) (h : Holds k g) :
    Same (up ((A.serve (relay μ) g.log).serve (Γ.oracle k.2) (signed g.log)))
      ((up (A.serve (Model.static f).answer g)).bind fun o => .pure ((o.1, o.2.log), signed o.2.log)) ∧
    Ends (fun o => Holds k o.2) (up (A.serve (Model.static f).answer g)) := by
  induction A generalizing g with
  | ret a => exact ⟨.refl _, h⟩
  | draw p c ih => exact ⟨same_draw fun b => (ih b g h).1, fun b => (ih b g h).2⟩
  | ask x c ih =>
    obtain ⟨a, b⟩ := answer_eq f k x g.log h.2.1 h.2.2
    rw [← h.1] at a b
    refine ⟨?_, up_bind .. ▸ b.bind fun o e => (ih _ _ e).2⟩
    simp only [up_serve, up, Comp.sim, sim_bind, bind_assoc] at a ih ⊢
    refine (a.bind fun _ => .refl _).trans ?_
    rw [bind_assoc]
    exact b.same fun o e => (ih _ _ e).1

theorem moved (k : Γ.PK × Γ.SK) (B : Prog (Q ⊕ Bytes) (Two R fun _ => Option Γ.Sig) α) (n : ℕ) (w : Threshold.Log (solo μ)) (pub : w.pub = k.1)
    (old : ∀ m t, w.Started () m t → m < n) :
    Same ((up (((B.serve (moves μ k.1) n).serve (relay μ) w).serve (Γ.oracle k.2) (signed w))).bind fun o => .pure (o.1.1.1, o.2))
      (up (B.serve (Γ.oracle k.2) (signed w))) := by
  induction B generalizing n w with
  | ret a => exact .refl _
  | draw p g ih => exact same_draw fun b => ih b n w pub old
  | ask x g ih =>
    rcases x with x | m
    · exact same_ask fun r => ih r n w pub old
    · have fresh : (Sum.inl (Command.sign (request (Y := Y) k.1 m)) : _ ⊕ Empty).isLeft → ∀ t, ¬ w.Started () n t := fun _ t h => (old _ _ h).false
      have e : asked (Y := Y) k.1 (.inl (.sign (request k.1 m))) = some m := by simp [asked, request]
      simp only [Prog.serve, moves, call, Functor.map, Prog.bind, relay, if_pos fresh, pub, e, Option.elim, Function.comp]
      erw [up_bind, bind_assoc, up_bind (Γ.oracle k.2 (.inr m) _), up_map, bind_assoc, bind_assoc]
      refine (Same.refl _).bind fun s => ?_
      have := ih s (n + 1) (w.add (.step () n (.inl (.sign (request k.1 m))) s (marks μ s))) pub fun m t ⟨_, _, h⟩ => by
        rcases List.mem_cons.1 h with h | h
        · cases h; omega
        · exact (old _ _ ⟨_, _, h⟩).trans n.lt_succ_self
      simpa [signed, Log.add, e, pub, Comp.bind] using this

theorem wins (w : Threshold.Log (solo μ)) (calm : Calm w) (F : Forgery (types Γ Y)) (p : (Model.static f).Protects w (strictAt level) F.origin) :
    F.origin = held w.pub ∧ ((Model.static f).New w (w.Released (μ F.sig)) true level F → (F.msg, some F.sig) ∉ signed w) := by
  obtain e : F.origin = held w.pub := p.1.resolve_right fun ⟨_, _, _, _, _, _, _, _, _, _, h, hk⟩ => by
    obtain ⟨_, _, _, h', -⟩ := calm.1 _ h; cases h'; simp [marks] at hk
  refine ⟨e, fun new h => new _ .first ?_⟩
  obtain ⟨ev, hev, h⟩ := List.mem_filterMap.1 h
  obtain ⟨n, t, s, rfl, -⟩ := calm.1 _ hev
  obtain ⟨m, a, h⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  cases t <;> simp only [asked, reduceCtorEq, Option.ite_none_right_eq_some, Option.some.injEq] at a
  rename_i r; obtain ⟨own, msg⟩ := a
  have did : w.Released (μ F.sig) () r := ⟨(), rfl, n, ⟨_, _, hev⟩, _, _, _, hev, by simp [marks]⟩
  have For : r.share = F.origin ∧ r.msg = F.msg := ⟨own.1.trans e.symm, msg⟩
  have enough (P : Unit → Prop) (h : P ()) : (Model.static f).Enough w F.origin P := by
    rw [e, Model.Enough]; exact Finset.card_pos.2 ⟨(), by simp [held, h]⟩
  fin_cases level
  exacts [⟨r, For, (), by simp [e, held], did⟩, enough _ ⟨r, For, did⟩, ⟨r, For, enough _ did⟩,
    ⟨r, For, enough _ did, fun _ _ _ _ => did, fun _ _ _ _ => ⟨own.2, fun _ => nofun⟩⟩, ⟨r, For, enough _ did, fun _ _ _ => did, fun _ _ _ _ => ⟨own.2, nofun⟩⟩]

theorem wins' (w : Threshold.Log (solo μ)) (calm : Calm w) (e : Extends (Serves fun _ => True) ⟨w.pub, []⟩ w) (m s) :
    (Model.static f).Protects w (strictAt level) (held w.pub) ∧
      ((∀ s', μ s' = μ s → (m, some s') ∉ signed w) → (Model.static f).New w (w.Released (μ s)) true level ⟨held w.pub, m, s⟩) := by
  have p : (Model.static f).Protects (⟨w.pub, []⟩ : Threshold.Log (solo μ)) false (held w.pub) := ⟨.inl rfl, fun H r => ?_⟩
  refine ⟨(still (bears f).1 e p level (m := m) s (did := fun _ _ => False) (fun _ _ _ => id) true).1,
    fun new => (still (bears f).1 e p level s (fun _ r msg ⟨_, _, n, ⟨_, _, a⟩, _, _, _, b, c⟩ => ?_) true).2⟩
  swap
  · obtain rfl : H = held w.pub := by
      induction r with
      | first => rfl
      | next _ a => obtain ⟨_, _, _, _, _, _, _, _, a⟩ := a; cases a
    have : Finset.filter (fun c => ¬ (Model.static f).Honest (⟨w.pub, []⟩ : Threshold.Log (solo μ)) (held w.pub) c) (held w.pub).com.parties = ∅ :=
      Finset.filter_eq_empty_iff.2 fun _ _ => not_not.2 ⟨⟨(), rfl, trivial⟩, fun ⟨_, _, c, _⟩ => nomatch c⟩
    rw [Model.Fit, this]; exact ⟨Nat.one_pos, Nat.zero_le _⟩
  · obtain ⟨rfl, rfl⟩ := calm.2 _ _ _ _ _ _ _ a b
    obtain ⟨_, _, o, h, k⟩ := calm.1 _ b
    obtain ⟨s', rfl, same⟩ : ∃ s', o = some s' ∧ μ s' = μ s := by
      cases h; simpa only [marks, List.mem_map, Option.mem_toList, Note.release.injEq] using c
    cases h
    refine new s' same (List.mem_filterMap.2 ⟨_, b, ?_⟩)
    simp only [asked, reduceCtorEq, imp_false, ite_eq_right_iff, Classical.not_imp] at k ⊢
    simp [not_not.1 k, msg]

/-- Both games run the adversary in the threshold game, and differ in the verdict. -/
theorem suf_forges (A) : Γ.suf E (forges μ A) = (law E ((up Γ.keygen).bind fun k =>
    (up ((A (k.1, fun _ => none)).serve (Model.static f).answer ⟨⟨k.1, []⟩, fun _ => k, ()⟩)).bind fun o =>
      (up (Γ.verify k.1 o.1.1.msg o.1.1.sig)).bind fun v => .pure (decide (v ∧ (o.1.1.msg, some o.1.1.sig) ∉ signed o.2.log))) true).toReal := by
  rw [SigScheme.suf, pr_eq, law_same E]
  simp only [bit, forges, serve_map, up_map, up_bind, up_pure, bind_assoc, Comp.bind]
  refine (Same.refl _).bind fun k => (((relayed f k _ ⟨⟨k.1, []⟩, fun _ => k, ()⟩ (holds k)).1).bind fun _ => .refl _).trans ?_
  simp only [bind_assoc, Comp.bind]; convert Same.refl _

theorem adv_strong (A) : (Model.static f).adv E ∅ ((Model.static f).strong (marking μ) level) A = (law E ((up Γ.keygen).bind fun k =>
    (up ((A (k.1, fun _ => none)).serve (Model.static f).answer ⟨⟨k.1, []⟩, fun _ => k, ()⟩)).bind fun o =>
      (up (Γ.verify o.1.1.origin.key o.1.1.msg o.1.1.sig)).bind fun v => (up (Γ.verify o.1.1.origin.key o.1.1.msg o.1.2)).bind fun v' =>
        .pure (decide ((v ∧ (Model.static f).Protects o.2.log (strictAt level) o.1.1.origin) ∧
          ((Model.static f).New o.2.log (o.2.log.Released (μ o.1.1.sig)) true level o.1.1 ∨ v' ∧ μ o.1.1.sig = μ o.1.2 ∧ o.1.1.sig ≠ o.1.2)))) true).toReal := by
  rw [Model.adv, pr_eq]
  simp only [bit, Model.game, Model.play, Model.strong, Model.valid, marking, up_bind, up_map, up_pure, bind_assoc, Comp.bind, Finset.toList_empty, List.map_nil,
    Finset.notMem_empty, if_false]
  congr!

theorem last_le {σ} (o : ∀ x, σ → PMF (R x × σ)) (c : Comp Q R α) (P : α → Prop) [DecidablePred P] (b : Prop) [Decidable b] (s) :
    ((∀ a, P a → b) → ((c.bind fun a => .pure (decide (P a))).run o s).map Prod.fst true ≤ (PMF.pure (decide b)) true) ∧
    ((∀ a, b → P a) → (PMF.pure (decide b)) true ≤ ((c.bind fun a => .pure (decide (P a))).run o s).map Prod.fst true) := by
  simp only [run_bind, Comp.run, PMF.map_bind, PMF.pure_map]
  rw [← PMF.bind_const (c.run o s) (PMF.pure (decide b))]
  constructor <;> refine fun h => bind_le fun a => ?_ <;> have := h a.1 <;> by_cases P a.1 <;> by_cases b <;> simp_all

variable (hμ : μ.Injective)
include hμ

/-- A winner of the strong goal against one party is an SUF-CMA forger. -/
theorem strong_le (A) : (Model.static f).adv E ∅ ((Model.static f).strong (marking μ) level) A ≤ Γ.suf E (forges μ A) := by
  rw [adv_strong, suf_forges f]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (bind_le fun s => (Ends.all _).le _ (fun k s _ =>
    (relayed f k _ _ (holds k)).2.le _ (fun a s ⟨_, pub, calm⟩ => ?_) _) _)
  by_cases e : a.1.1.origin.key = k.1
  · rw [e]
    refine (Ends.all _).le _ (fun v s _ => ((last_le ..).1 fun v' h => ?_).trans_eq (by rw [Comp.run, PMF.pure_map])) _
    exact ⟨h.1.1, (wins f level _ calm _ h.1.2).2 (h.2.resolve_right fun h => h.2.2 (hμ h.2.1))⟩
  · refine ((Ends.all _).le _ (v := fun _ => .pure false) (fun v s _ => ((last_le (b := False) ..).1 fun v' h => ?_).trans (by simp)) _).trans ?_
    · exact e (pub ▸ congrArg (·.key) (wins f level _ calm _ h.1.2).1)
    · simp [run_bind, Comp.run, PMF.map_bind, PMF.pure_map]

/-- An SUF-CMA forger reaches the strong goal against one party as often. -/
theorem strong_eq (B) : (Model.static f).adv E ∅ ((Model.static f).strong (marking μ) level) (plays μ B) = Γ.suf E B := by
  have back : Γ.suf E (forges μ (plays μ B)) = Γ.suf E B := by
    rw [SigScheme.suf, SigScheme.suf, pr_eq, pr_eq, law_same E]
    simp only [bit, forges, plays, serve_map, up_map, up_bind, up_pure, bind_assoc, Comp.bind]
    refine (Same.refl _).bind fun k => .trans ?_ ((moved (μ := μ) k (B k.1) 0 ⟨k.1, []⟩ rfl fun _ _ ⟨_, _, h⟩ => nomatch h).bind fun _ => .refl _)
    simp only [bind_assoc, Comp.bind]; exact .refl _
  refine le_antisymm (back ▸ strong_le f E level hμ _) ?_
  rw [← back, adv_strong, suf_forges f]
  simp only [plays, serve_map, up_map, bind_assoc, Comp.bind]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (bind_le fun s => (Ends.all _).le _ (fun k s _ =>
    ((relayed f k _ _ (holds k)).2.and (serve_extends _ (P := Serves fun _ => True) (.serve ?_ ..) _)).le _ (fun a s ⟨⟨_, pub, calm⟩, e⟩ => ?_) _) _)
  · rintro (x | m) n <;> exact ⟨trivial, fun _ => trivial⟩
  · refine (Ends.all _).le _ (fun v s _ => le_of_eq_of_le (by rw [Comp.run, PMF.pure_map]) ((last_le ..).2 fun v' h => ?_)) _
    have := (wins' f level _ calm (pub ▸ e) a.1.1.1 a.1.1.2).imp_right fun n => n fun _ e => hμ e ▸ h.2
    rw [pub] at this
    exact ⟨⟨h.1, this.1⟩, .inl this.2⟩

omit hμ in
/-- Both translations keep the counts of oracle calls (`b = true`) and of signing queries against other moves (`b = false`). -/
theorem strong_calls (b : Bool) (n) :
    (∀ (B : Γ.Forger (Bytes × Γ.Sig)) i, (B i.1).Calls (·.isLeft == b) n → (plays μ B i).Calls (·.isOracle == b) n) ∧
    ∀ A (pk : Γ.PK), (A (pk, fun _ => none)).Calls (·.isOracle == b) n → (forges μ A pk).Calls (·.isLeft == b) n := by
  refine ⟨fun B i h => calls_map _ (calls_serve _ (fun x s => .inr ?_) h _), fun A pk h => calls_map _ (calls_serve _ (fun x s => ?_) h _)⟩
  · cases x <;> exact ⟨_, _, rfl, id⟩
  · unfold relay Option.elim
    repeat' split
    all_goals first | exact .inl ⟨_, rfl⟩ | exact .inr ⟨_, _, rfl, id⟩

end Games.N000001.Strong
