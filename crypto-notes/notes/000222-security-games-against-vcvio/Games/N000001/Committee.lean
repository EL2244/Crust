import Games.N000001.Threshold
import Games.Layer.Stateful
import Games.Layer.Cost
/-! For any number of parties, the threshold game of note 000001 contains EUF-CMA of the scheme whose signer is the committee, driven by an
honest network. -/
open Sylvanite Common Common.Threshold Classical
namespace Games.N000001
variable {τ : Types} {O Q α β : Type} {RO : O → Type} {R : Q → Type} {S : Threshold.Scheme τ O RO}

/-- Each call of the program meets `P`. -/
def Asks (P : Q → Prop) : Prog Q R α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Asks P (k b)
  | .ask x k => P x ∧ ∀ r, Asks P (k r)

/-- A network leads the parties to a key, which it names, and then to a signature on each message that it is given. -/
structure Network (S : Threshold.Scheme τ O RO) where
  Memory : Type
  start : Adversary S (Holding τ × Memory)
  sign : τ.Msg → Memory → Prog (Move S) Move.Reply (Option τ.Sig × Memory)

/-- The move corrupts nobody, moves no key, and asks for signatures on messages in `P` only. -/
def Serves (P : τ.Msg → Prop) : Move S → Prop
  | .step _ _ (.inl (.sign r)) => P r.msg
  | .step _ _ (.inl (.reshare ..)) | .corrupt _ => False
  | _ => True

/-- The network asks for no signature before it names the key, and later only for one on the given message. -/
structure Network.Honest (N : Network S) : Prop where
  start : ∀ i, Asks (fun x => ∀ j n r, x ≠ .step j n (.inl (.sign r))) (N.start i)
  sign : ∀ m x, Asks (Serves (· = m)) (N.sign m x)

/-- A committee bears fewer corrupt parties than its threshold, and any part of a set that it bears. -/
def Bears (M : Model S) : Prop := ∀ c B, M.tolerates c B → B.card < c.T ∧ ∀ B' ⊆ B, M.tolerates c B'

variable (N : Network S) (M : Model S) (C : Finset τ.Id)

/-- The committee as one signer, whose state is that of the network and of the game. A key that the model does not protect is left out. -/
noncomputable def Network.scheme : Stateful O RO τ.Msg (τ.Pub × Option (Holding τ)) (N.Memory × Config S) (Option τ.Sig) where
  keygen := (up (M.play C N.start)).bind fun o => .pure ((o.2.log.pub, if M.Protects o.2.log false o.1.1 then some o.1.1 else none), o.1.2, o.2)
  sign _ k m := (up ((N.sign m k.1).serve M.answer k.2)).bind fun o => .pure (o.1.1, o.1.2, o.2)
  verify
    | (pub, some h), m, some s => bit (up (S.verify pub h.key m s))
    | _, _, _ => .pure false

def Network.moves : ∀ q : O ⊕ τ.Msg, N.Memory → Comp (Move S) Move.Reply (SumR RO (fun _ => Option τ.Sig) q × N.Memory)
  | .inl q, x => .query (.oracle q) fun r => .pure (r, x)
  | .inr m, x => up (N.sign m x)

/-- A standard forger as an adversary; it outputs `s₀` in place of `none`. -/
noncomputable def Network.plays (s₀ : τ.Sig) (A : Forger O RO τ.Msg (τ.Pub × Option (Holding τ)) (Option τ.Sig)) : Adversary S (Forgery τ) := fun i => do
  let (h, x) ← N.start i
  let ((m, s), _) ← down ((A (i.1, some h)).sim N.moves x)
  pure ⟨h, m, s.getD s₀⟩

/-! ### Logs -/
theorem Asks.bind {P : Q → Prop} {p : Prog Q R α} {k : α → Prog Q R β} (h : Asks P p) (hk : ∀ a, Asks P (k a)) : Asks P (p >>= k) := by
  induction p with
  | ret a => exact hk a
  | draw p k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩

theorem Asks.serve {σ} {P : O → Prop} {g : ∀ x, σ → Prog O RO (R x × σ)} (h : ∀ x s, Asks P (g x s)) (p : Prog Q R α) (s) : Asks P (p.serve g s) := by
  induction p generalizing s with
  | ret a => trivial
  | draw p k ih => exact fun b => ih b s
  | ask x k ih => exact (h x s).bind fun _ => ih ..

def Ends (P : α → Prop) : Comp Q R α → Prop
  | .pure a => P a
  | .sample _ k => ∀ b, Ends P (k b)
  | .query _ k => ∀ r, Ends P (k r)

theorem Ends.bind {P : α → Prop} {P' : β → Prop} {c : Comp Q R α} {f : α → Comp Q R β} (h : Ends P c) (hf : ∀ a, P a → Ends P' (f a)) :
    Ends P' (c.bind f) := by
  induction c with
  | pure a => exact hf a h
  | sample p k ih => exact fun b => ih b (h b)
  | query x k ih => exact fun b => ih b (h b)

theorem Ends.all (c : Comp Q R α) : Ends (fun _ => True) c := by induction c <;> simp_all [Ends]

theorem Ends.mono {P P' : α → Prop} {c : Comp Q R α} (h : Ends P c) (e : ∀ a, P a → P' a) : Ends P' c := bind_pure c ▸ h.bind (f := .pure) e

theorem Ends.same {P : α → Prop} {c : Comp Q R α} (h : Ends P c) {u v : α → Comp Q R β} (uv : ∀ a, P a → Same (u a) (v a)) : Same (c.bind u) (c.bind v) := by
  induction c with
  | pure a => exact uv _ h
  | sample p k ih => exact same_draw fun b => ih b (h b)
  | query x k ih => exact same_ask fun b => ih b (h b)

theorem Ends.and {P P' : α → Prop} {c : Comp Q R α} (h : Ends P c) (h' : Ends P' c) : Ends (fun a => P a ∧ P' a) c := by
  induction c with
  | pure a => exact ⟨h, h'⟩
  | sample p k ih => exact fun b => ih b (h b) (h' b)
  | query x k ih => exact fun b => ih b (h b) (h' b)

theorem Ends.le {σ} (o : ∀ x, σ → PMF (R x × σ)) {P : α → Prop} {c : Comp Q R α} (h : Ends P c) {u v : α → Comp Q R Bool}
    (uv : ∀ a s, P a → ((u a).run o s).map Prod.fst true ≤ ((v a).run o s).map Prod.fst true) (s) :
    ((c.bind u).run o s).map Prod.fst true ≤ ((c.bind v).run o s).map Prod.fst true := by
  induction c generalizing s with
  | pure a => exact uv _ _ h
  | sample p k ih => simp only [Comp.bind, Comp.run, PMF.map_bind]; exact bind_le fun b => ih b (h b) s
  | query x k ih => simp only [Comp.bind, Comp.run, PMF.map_bind]; exact bind_le fun r => ih _ (h _) _

def move : Event S → Move S | .step i n x _ _ => .step i n x | .corrupt i => .corrupt i

/-- The log `w'` continues `w` with events whose moves meet `P`. -/
def Extends (P : Move S → Prop) (w w' : Threshold.Log S) : Prop := w'.pub = w.pub ∧ ∃ l, w'.events = l ++ w.events ∧ ∀ e ∈ l, P (move e)

theorem Extends.refl (P) (w : Threshold.Log S) : Extends P w w := ⟨rfl, [], rfl, nofun⟩
theorem Extends.trans {P P' P'' : Move S → Prop} {w w' w''} (h : Extends P w w') (h' : Extends P' w' w'') (a : ∀ x, P x → P'' x) (b : ∀ x, P' x → P'' x) :
    Extends P'' w w'' := by
  obtain ⟨p, l, e, h⟩ := h; obtain ⟨p', l', e', h'⟩ := h'
  exact ⟨p'.trans p, l' ++ l, by rw [e', e, List.append_assoc], fun e he => (List.mem_append.1 he).elim (fun x => b _ (h' e x)) fun x => a _ (h e x)⟩

theorem answer_extends (x : Move S) (g : Config S) : Ends (fun o => Extends (· = x) g.log o.2.log) (up (M.answer x g)) := by
  cases x with
  | oracle x => exact fun _ => ⟨rfl, [], rfl, nofun⟩
  | step i n x =>
    rw [Model.answer]; split
    · simp only [up_bind]
      exact (Ends.all _).bind fun _ _ => (Ends.all _).bind fun _ _ => ⟨rfl, [_], rfl, by simp [move]⟩
    · exact ⟨rfl, [], rfl, nofun⟩
  | corrupt i =>
    rw [Model.answer]; split
    exacts [⟨rfl, [_], rfl, by simp [move]⟩, ⟨rfl, [], rfl, nofun⟩]
  | ideal c x =>
    rw [Model.answer]; split
    · rw [up_map]; exact (Ends.all _).bind fun _ _ => ⟨rfl, [], rfl, nofun⟩
    · exact ⟨rfl, [], rfl, nofun⟩

theorem serve_extends {P : Move S → Prop} {p : Prog (Move S) Move.Reply α} (h : Asks P p) (g : Config S) :
    Ends (fun o => Extends P g.log o.2.log) (up (p.serve M.answer g)) := by
  induction p generalizing g with
  | ret a => exact .refl ..
  | draw p k ih => exact fun b => ih b (h b) g
  | ask x k ih =>
    refine up_bind .. ▸ (answer_extends M x g).bind fun o e => (ih _ (h.2 _) _).mono fun _ e' => e.trans e' (fun _ e => e ▸ h.1) fun _ => id

theorem Serves.mono {P P' : τ.Msg → Prop} (h : ∀ m, P m → P' m) (x : Move S) : Serves P x → Serves P' x := by
  unfold Serves; split <;> simp_all

variable {M} in
/-- A protected key stays protected, and a message for which nobody took part is new. -/
theorem still (hM : Bears M) {P} {w w' : Threshold.Log S} (e : Extends (Serves P) w w') {h} (p : M.Protects w false h)
    (level : Fin 5) {m} (s) {did} (not : ∀ c (r : Request τ), r.msg = m → ¬ did c r) (exact) :
    M.Protects w' (strictAt level) h ∧ M.New w' did exact level ⟨h, m, s⟩ := by
  obtain ⟨pub, l, ev, hl⟩ := e
  have more {e} (a : e ∈ w.events) : e ∈ w'.events := ev ▸ List.mem_append_right _ a
  have old {e} (a : e ∈ w'.events) (b : ¬ Serves P (move e)) : e ∈ w.events := (List.mem_append.1 (ev ▸ a)).resolve_left fun c => b (hl _ c)
  have party {c} {P P' : τ.Id → Prop} (a : ∀ i, P i → P' i) : (w.Party c P → w'.Party c P') ∧ (w'.Party c P → w.Party c P') :=
    ⟨fun ⟨i, x, y⟩ => ⟨i, pub ▸ x, a i y⟩, fun ⟨i, x, y⟩ => ⟨i, pub ▸ x, a i y⟩⟩
  have honest (h c) (a : M.Honest w h c) : M.Honest w' h c := ⟨(party fun _ => id).1 a.1, fun b => a.2 <| (party fun i ⟨x, y⟩ =>
    ⟨old x id, fun ⟨z, n, _, _, _, u, v⟩ => y ⟨z, n, _, _, _, more u, v⟩⟩).2 b⟩
  have fit (h) (a : M.Fit w h) : M.Fit w' h := (hM _ _ a).2 _ (Finset.monotone_filter_right _ fun c _ x y => x (honest h c y))
  have one (h) (a : M.Fit w' h) (P) (b : M.Enough w' h P) : ∃ c ∈ h.com.parties, P c := by
    by_contra! no
    exact ((hM _ _ a).1.trans_le b).not_ge (Finset.card_le_card fun c x => by
      simp only [Finset.mem_filter] at x ⊢; exact ⟨x.1, x.2.resolve_left (no c x.1)⟩)
  have agreed (b h new) (a : M.Fit w' h) : M.Agreed w' b h new → M.Agreed w false h new := fun ⟨aux, x⟩ => by
    obtain ⟨c, y, z⟩ : ∃ c ∈ h.com.parties, w'.Party c fun i => ∃ run, w'.Started i run (.reshare h new aux) := by
      cases b; exacts [x, one h a _ x]
    exact ⟨aux, c, y, (party fun i ⟨n, _, _, u⟩ => ⟨n, _, _, old u id⟩).2 z⟩
  have reach (b h') (a : M.Reach w' b h h') : M.Reach w false h h' := by
    induction a with
    | first => exact .first
    | next _ a ih => exact ih.next (agreed _ _ _ (fit _ (p.2 _ ih)) a)
  have line (b h') (a : M.Line w' b h h') : M.Reach w' b h h' := by
    induction a with
    | first => exact .first
    | next _ a _ _ ih => exact ih.next a
  refine ⟨⟨p.1.imp (pub ▸ id) fun ⟨c, x, y⟩ => ⟨c, x, (party fun i ⟨n, aux, ⟨_, _, u⟩, _, _, _, v, z⟩ =>
    ⟨n, aux, ⟨_, _, more u⟩, _, _, _, more v, z⟩).1 y⟩, fun h' a => fit _ (p.2 _ (reach _ _ a))⟩, fun h' a => ?_⟩
  replace one := one h' (fit _ (p.2 _ (reach _ _ (line _ _ a))))
  fin_cases level
  exacts [fun ⟨r, F, _, _, d⟩ => not _ r F.2 d, fun e => let ⟨_, _, r, F, d⟩ := one _ e; not _ r F.2 d, fun ⟨r, F, e⟩ => let ⟨_, _, d⟩ := one _ e; not _ r F.2 d,
    fun ⟨r, F, e, _⟩ => let ⟨_, _, d⟩ := one _ e; not _ r F.2 d, fun ⟨r, F, e, _⟩ => let ⟨_, _, d⟩ := one _ e; not _ r F.2 d]

/-! ### The two games -/
theorem sign_eq (pk k m) : (N.scheme M C).sign pk k m = (up ((N.sign m k.1).serve M.answer k.2)).bind fun o => .pure (o.1.1, o.1.2, o.2) := rfl

theorem signer_moves (pk) (c : Comp (O ⊕ τ.Msg) (SumR RO fun _ => Option τ.Sig) α) (l x g) (K : (α × N.Memory) × Config S → Comp O RO β) :
    ((c.sim N.moves x).sim (fun y g => up (M.answer y g)) g).bind K =
      (c.sim ((N.scheme M C).signer pk) (l, x, g)).bind fun o => K ((o.1, o.2.2.1), o.2.2.2) := by
  induction c generalizing l x g with
  | pure a => rfl
  | sample p k ih => exact congrArg _ (funext fun b => ih b l x g)
  | query q k ih =>
    rcases q with q | m
    · exact congrArg _ (funext fun r => ih r l x g)
    · simp only [Comp.sim, Network.moves, sim_bind, bind_assoc, Stateful.signer, sign_eq, up_serve, Comp.bind]
      exact congrArg _ (funext fun o => ih _ _ _ _)

variable {N} in
theorem signer_extends (hN : N.Honest) (pk) (c : Comp (O ⊕ τ.Msg) (SumR RO fun _ => Option τ.Sig) α) (w) (t) (h : Extends (Serves (· ∈ t.1.map Prod.fst)) w t.2.2.log) :
    Ends (fun o => Extends (Serves (· ∈ o.2.1.map Prod.fst)) w o.2.2.2.log) (c.sim ((N.scheme M C).signer pk) t) := by
  induction c generalizing t with
  | pure a => exact h
  | sample p k ih => exact fun b => ih b t h
  | query q k ih =>
    rcases q with q | m
    · exact fun r => ih r t h
    · simp only [Comp.sim, Stateful.signer, sign_eq, bind_assoc, Comp.bind]
      exact (serve_extends M (hN.sign m _) _).bind fun o e => ih _ _ (h.trans e (Serves.mono (by simp +contextual)) (Serves.mono (by simp +contextual)))

variable {N M} (hN : N.Honest) (hM : Bears M) (E : Env O RO) (level : Fin 5) (s₀ : τ.Sig) (A)
include hN hM

theorem forged_le (P : Threshold.Log S → Forgery τ → Prop)
    (hP : ∀ w f, (∀ c (r : Request τ), r.msg = f.msg → ¬ w.Approved c r) → (∀ did exact, (∀ c r, did c r → w.Approved c r) → M.New w did exact level f) → P w f) :
    (law E ((N.scheme M C).euf A) true).toReal ≤ M.adv E C (M.forged level P) (N.plays s₀ A) := by
  rw [Model.adv, pr_eq]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (bind_le fun s => ?_)
  simp only [Stateful.euf, Stateful.forge, bit, Model.game, Model.play, Network.plays, up_bind, up_serve, up_down, up_pure, sim_bind, bind_assoc,
    Comp.bind, Comp.sim, show (N.scheme M C).keygen = Comp.bind _ _ from rfl]
  refine (Ends.all _).le _ (fun y s _ => Ends.le _ (up_serve .. ▸ serve_extends M (hN.start _) _) (fun o s ⟨pub, l, ev, hl⟩ => ?_) _) _
  split_ifs with p
  · rw [pub, signer_moves N M C (y.1, some o.1.1) _ []]
    refine (signer_extends M C hN _ _ _ ([], _) (.refl ..)).le _ (fun t s e => ?_) _
    obtain ⟨⟨m, _ | σ⟩, t⟩ := t
    · simp [Network.scheme, Comp.bind, Comp.run, PMF.pure_map]
    · have not (hm : m ∉ t.1.map Prod.fst) (c) (r : Request τ) (a : r.msg = m) : ¬ t.2.2.log.Approved c r := fun ⟨_, _, _, _, _, u⟩ => by
        obtain ⟨-, l', ev', hl'⟩ := e
        rw [ev', ev, List.mem_append, List.mem_append] at u
        exact u.elim (fun u => hm (a ▸ show r.msg ∈ t.1.map Prod.fst from hl' _ u)) fun u => u.elim (fun u => hl _ u _ _ _ rfl) (by simp)
      have := verdict_le E.answer (up (S.verify y.1 o.1.1.key m σ)) (s := s) fun hm : m ∉ t.1.map Prod.fst =>
        And.intro (still hM e p level σ (not hm) false).1 (hP _ _ (not hm) fun did exact hd => (still hM e p level σ (fun c r a b => not hm c r a (hd c r b)) exact).2)
      simpa only [Network.scheme, Model.forged, Model.valid, bit, bind_assoc, Comp.bind, up_bind, up_pure, show t.2.2.log.pub = y.1 from e.1.trans pub, Option.getD_some, and_assoc, Bool.decide_and,
        Bool.and_comm] using this
  · rw [run_bind, PMF.map_bind]
    refine (bind_le (g := fun _ => PMF.pure false) fun t => ?_).trans (by simp)
    simp [Network.scheme, Comp.bind, Comp.run, PMF.pure_map]

/-- A standard forger against the committee wins the threshold game at least as often, at each level, counted at approval, at release or by marks. -/
theorem committee_le : ∀ win ∈ [M.unapproved level, M.unanswered level, M.unreleased level],
    (law E ((N.scheme M C).euf A) true).toReal ≤ M.adv E C win (N.plays s₀ A) := by
  have a {w : Threshold.Log S} (y c r) : w.Released y c r → w.Approved c r := fun ⟨i, x, n, z, _⟩ => ⟨i, x, n, z⟩
  simp only [List.forall_mem_cons]
  exact ⟨forged_le C hN hM E level s₀ A _ fun w f _ h => h _ _ fun _ _ => id, forged_le C hN hM E level s₀ A _ fun w f _ h => h _ _ fun _ _ ⟨_, x⟩ => a _ _ _ x,
    forged_le C hN hM E level s₀ A _ fun w f _ h y => h _ _ (a y), nofun⟩

omit hN hM in
/-- Of moves that `o` marks, it makes those of the network, `a` at the start and `b` a signature, and the oracle calls of the forger. -/
theorem plays_calls (o : Move S → Bool) {a b n qs} (ha : ∀ i, (N.start i).Calls o a) (hb : ∀ m x, (N.sign m x).Calls o b)
    (hn : ∀ k, (A k).Cost (Sum.elim (fun q => (o (.oracle q)).toNat) fun _ => 0) n) (hs : ∀ k, (A k).Cost signs qs) (i) :
    (N.plays s₀ A i).Calls o (a + (n + b * qs)) := by
  simp only [calls_iff, Network.plays, up_bind, up_down] at *
  refine cost_bind (ha i) fun k => (cost_map ..).2 (cost_sim b ?_ (hn _) (hs _) _)
  rintro (q | m) x
  · exact .query (w := fun x => (o x).toNat) _ _ _ fun _ => .pure _ _
  · exact (show b = 0 + b * 1 by omega) ▸ hb m x

omit hN hM in
/-- The models of static, adaptive and mobile corruption meet `Bears`. -/
theorem bears (f) : Bears (Model.static f : Model S) ∧ Bears (Model.adaptive f : Model S) ∧ Bears (Model.roaming f : Model S) := by
  have : Bears (Model.static f : Model S) := fun c B h => ⟨h.1, fun _ e => ⟨(Finset.card_le_card e).trans_lt h.1, (Finset.card_le_card e).trans h.2⟩⟩
  exact ⟨this, this, this⟩

end Games.N000001
