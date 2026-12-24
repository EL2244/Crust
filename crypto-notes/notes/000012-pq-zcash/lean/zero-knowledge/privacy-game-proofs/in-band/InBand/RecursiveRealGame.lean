import InBand.RecursiveRealGiveBlock
/-! The play on terms, evaluated, is the real game unless it stops -/
namespace PrivacyGame.Recursive
open PrunedLedger Hide
set_option synthInstance.maxSize 4000
variable {U : Nat} {P : Params} {S : PrunedLedger.Scheme Nat} {R : Pubr} {ω : K Tag Nat → Nat} {s t : Bool}
  {C : Pub (sig U)} {h : Hon U} {σ : Priv (sig U)}
local notation "G" => sig U
local notation "ET" => envT (U := U) S (rsOf ω U)
local notation "ER" => envR (U := U) S ω
local notation "EV" => Tm.ev ω
variable {K : Book (sig U)} {ps : List (Nat × (Bool → Side (sig U)))} {fs : List Frm} {L : Chain} {ld : List Nat} {τ : Nat}
  {a : Aux} {V : View U}
local notation "RI" => RInv P S R ω s
local notation "SC" => scheme (U := U) P S R
variable {rq : Nat → Option (List (Nat × Nat))}
def rqs (σ : Priv G) (w : Fin U) := ((view σ).cur w).reqs
/-- the wallet of a seen session holds the request that A was shown -/
def Heard (s : Bool) (C : Pub G) (σ : Priv G) (rq : Nat → Option (List (Nat × Nat))) : Prop :=
  (∀ w x, C.t ≤ x → (rqs σ w).lookup x = none) ∧
  ∀ z ∈ (C.K s).seen, z.1 < C.t ∧ (z.2.head?.bind fun w => (rqs σ w).lookup z.1) = rq z.1
theorem run_rq {α ws} {m : Alg G α} (g : ∀ z ∈ (ws.map (view σ).held).zip (m ω C.t C.L (ws.map (view σ).held) σ.box).2.1,
    z.2.reqs = z.1.1.reqs) : rqs (σ.run SC ω C ws m).2 = rqs σ := by
  funext w; simp only [rqs, (run_eq (P := P) (S := S) (R := R) (ω := ω) (C := C) (σ := σ) (ws := ws) (m := m) rfl).2]
  cases c : (ws.zip _).lookup w; rfl
  exact g (_, _) (List.zip_map_left ▸ List.mem_map_of_mem (look_mem c))
theorem fold_rq {α} {f : Priv G → α → Priv G} (g : ∀ σ a, rqs (f σ a) = rqs σ) : ∀ (l : List α) σ, rqs (l.foldl f σ) = rqs σ
  | [], _ => rfl | a :: l, σ => (fold_rq g l _).trans (g σ a)
theorem take_rq (x w y) : rqs (σ.take SC ω C x w y).2 = rqs σ := run_rq (ws := [w]) (m := (SC).take y) nofun
theorem rel_rq {E e y L x} (g : release P S E e y L = some x) : x.reqs = ([] : List (sig U).Req) := by
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 g; rfl
theorem exec_rq (i) : (∀ w x, x ≠ C.t → (rqs (σ.exec SC ω s C i).2 w).lookup x = (rqs σ w).lookup x) ∧
    ((∀ w, (rqs σ w).lookup C.t = none) → ∀ z, (σ.exec SC ω s C i).1 = some z →
      (((C.K s).who i).head?.bind fun w => (rqs (σ.exec SC ω s C i).2 w).lookup C.t) = z.reqs.head?) := by
  simp only [Priv.exec]
  cases c : σ.alg SC C i with
  | none => exact ⟨fun _ _ _ => rfl, nofun⟩
  | some m =>
  generalize (C.K s).who i = ws
  obtain ⟨e1, e2⟩ := run_eq (P := P) (S := S) (R := R) (ω := ω) (C := C) (σ := σ) (ws := ws) (m := m) rfl
  have keep : (∀ l : List (Wal U × _), (∀ z ∈ l.zip (m ω C.t C.L l σ.box).2.1, z.2.reqs = z.1.1.reqs) ∧
      ∀ z, (m ω C.t C.L l σ.box).1 = some z → z.reqs = []) ∨ ∃ z lo hi, m = (SC).ask z lo hi := by
    rcases i with _ | _ | _ | _ | ⟨_, _, _ | _ | _⟩ <;>
      simp only [Priv.alg, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq, reduceCtorEq] at c
    · subst c; exact .inl fun l => ⟨by simp [scheme], by rintro _ ⟨⟩; rfl⟩
    · obtain ⟨_, -, _, -, rfl⟩ := c
      refine .inl fun l => ?_
      cases l; exact ⟨nofun, nofun⟩
      simp only [scheme, List.head?_cons, Option.elim]
      split; exacts [⟨by simp, fun _ => rel_rq⟩, ⟨nofun, nofun⟩]
    · subst c; exact .inl fun l => ⟨by simp [scheme], fun z g => let ⟨_, _, g⟩ := Option.bind_eq_some_iff.1 g; rel_rq g⟩
    · obtain ⟨_, -, rfl⟩ := c; exact .inr ⟨_, _, _, rfl⟩
    · exact .inr ⟨_, _, _, c.symm⟩
  simp only [Option.elim]
  rcases keep with k | ⟨z, lo, hi, rfl⟩
  · rw [run_rq (k _).1, e1]
    exact ⟨fun _ _ _ => rfl, fun g z d => by rw [(k _).2 z d]; cases ws; exacts [rfl, g _]⟩
  simp only [rqs, e1, e2]
  rcases ws with _ | ⟨w, ws⟩; exact ⟨fun _ _ _ => rfl, nofun⟩
  refine ⟨fun w' x d => ?_, by rintro - _ ⟨⟩; simp [scheme]⟩
  by_cases e : w' = w
  · have : (x == C.t) = false := by simpa using d
    simp [scheme, e, List.lookup, this, View.held]
  · rw [(look_none (x := w')).2 (by simpa [scheme] using e)]; rfl
theorem show_rq {K y r} : rqs (σ.show SC K y r).2 = rqs σ := by rcases r with _ | ⟨_, _⟩ <;> rfl
theorem ans_rq (q w x) (d : x ≠ C.t) : (rqs (answer P.E SC ω s C σ q).2 w).lookup x = (rqs σ w).lookup x := by
  have ad := fun w => run_rq (P := P) (S := S) (R := R) (ω := ω) (C := C) (σ := σ) (ws := [w]) (m := (SC).addr) (by simp [scheme])
  cases q <;> simp only [answer]
  · split; exacts [by rw [← ad]; rfl, by rw [show_rq]; exact (exec_rq _).1 w x d]
  · split; rfl
    split; exacts [by rw [← ad]; rfl, (exec_rq _).1 w x d, by rw [rqs, serve_ro]; exact (exec_rq _).1 w x d]
  · rw [show_rq, run_rq (by simp [scheme])]
  · cases List.mapM σ.find _; rfl
    simp only [Option.elim]; split <;> rfl
  · cases (C.K s).adr.lookup _; rfl
    exact congrArg (· w |>.lookup x) (take_rq ..)
  · split; swap; rfl
    rw [fold_rq fun σ z => ?_]
    unfold land; cases C.pays.lookup z.1.u; rfl
    refine (fold_rq (fun σ o => ?_) _ _).trans (take_rq ..)
    cases (C.K s).adr.lookup o.1.2.2.1; rfl
    cases σ.res o.1.2.2.1; exacts [rfl, take_rq ..]
theorem Heard.step (H : Heard s C σ rq) (q) : Heard s (C.after P.E q (answer P.E SC ω s C σ q).1) (answer P.E SC ω s C σ q).2
    (Function.update rq C.t (req (answer P.E SC ω s C σ q).1)) := by
  refine ⟨fun w x l => (ans_rq q w x (Nat.ne_of_gt l)).trans (H.1 w x (Nat.le_of_succ_le l)), fun z m => ?_⟩
  by_cases o : z ∈ (C.K s).seen
  · have := H.2 z o
    exact ⟨Nat.lt_succ_of_lt this.1, by simp only [ans_rq q _ _ this.1.ne, Function.update_of_ne this.1.ne, this.2]⟩
  generalize ha : (answer P.E SC ω s C σ q).1 = r at m
  cases q <;> cases r <;> try exact absurd m o
  · cases List.mem_singleton.1 ((List.mem_append.1 m).resolve_left o)
    refine ⟨Nat.lt_succ_self _, ?_⟩
    simp only [Function.update_self, answer] at ha ⊢
    split at ha
    · rename_i w _; cases e : (σ.run SC ω C [w] (SC).addr).1 <;> simp [e] at ha
    · rw [show_rq]
      cases e : (σ.exec SC ω s C _).1 <;> rw [e] at ha <;> cases ha
      exact (exec_rq _).2 (fun w => H.1 w _ le_rfl) _ e
  · rename_i d _ _ _ _ _
    by_cases e : s = d
    · subst e; exact absurd (by simpa [Pub.after, Pub.book, Book.add] using m) o
    · exact absurd (by simpa [Pub.after, Pub.book, e] using m) o
theorem rsteps (hP : P.Ok) (hS : S.Correct) (I : RC P S R ω s C h a (view σ)) (nd : (C.pays.map (·.1)).Nodup) {q}
    (H : Heard s C σ rq) (al : C.allows P.E P.M (X P R) q) (nm : Named P R C q) :
    DenS ω t (stepT P R s t ET rq C h a q) (Done P S R ω s C σ q) := by
  cases q with
  | seen => exact rstep_seen hP hS I al
  | unseen => exact rstep_unseen hP hS I al
  | build => exact rstep_build hP I al nm
  | hear x y =>
    obtain ⟨ws, e⟩ := Option.isSome_iff_exists.1 (of_decide_eq_true (Bool.and_eq_true_iff.1 al).2 s)
    exact rstep_hear I x y (by rw [e]; exact (H.2 _ (look_mem e)).2)
  | block b => exact rstep_block hP I nd b
  | give v x =>
    simp only [Pub.allows, Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists] at al
    exact rstep_give I (al.2 s).choose_spec
theorem den_call (L B c) (B' : Tab) (n : ∀ e r N x, c ≠ .enc e r N x) (n' : ∀ d x, c ≠ .dec d x) :
    ∃ r, Den ω (callT P S L B c) r ∧ (SC).call c ω L (mb B, B') = ((r.1, mb r.2), mb r.2, B') := by
  have two : ∀ {x y : MBox}, x = y → ((0, x), x, B') = (((0 : Nat), y), y, B') := fun e => e ▸ rfl
  cases c with
  | enc => exact absurd rfl (n _ _ _ _)
  | dec => exact absurd rfl (n' _ _)
  | ask c => exact ⟨_, fun _ => rfl, rfl⟩
  | boxV x w D =>
    obtain ⟨H', d, e⟩ := Den.askAll (ω := ω) D
    refine ⟨_, d.bind (.pure rfl), two ?_⟩
    rw [addV_eq e]; simp only [Box.addV, show (ER).H = Hω ω from rfl]; split <;> simp [mb]
  | boxS x w D =>
    obtain ⟨H', d, e⟩ := Den.askAll (ω := ω) D
    refine ⟨_, d.bind (.pure rfl), two ?_⟩
    rw [addS_eq e]; simp only [Box.addS, show (ER).H = Hω ω from rfl]; split <;> simp [mb]
  | lift x ℓ ℓ' =>
    refine ⟨_, (Den.shw _).bind ((Den.shw _).bind (.pure rfl)), two ?_⟩
    simp only [ev_anchor, show (ER).H = Hω ω from rfl, mb, Multiset.mem_coe]; split <;> simp
  | free x tx D =>
    refine ⟨_, (Den.each (f := fun c : Call => (Play.ask c.1 c.2 : M Nat)) (·.val (Hω ω)) D fun _ _ _ => rfl).bind (.pure rfl),
      two ?_⟩
    simp only [show (ER).H = Hω ω from rfl, mb]; split <;> simp
theorem RInv.setBox (I : RI K ps fs L ld τ h a V) {B} : RI K ps fs L ld τ h { a with B := B } { V with box := mb B } :=
  ⟨I.wal, I.w1, I.w2, rfl, I.took, I.nts, I.adr, I.adr0, I.nd, I.pend, I.live, I.live0, I.u1, I.u2, I.u3, I.a1, I.a2, I.gvn,
    I.rules, I.tb⟩
theorem RInv.addEnc (I : RI K ps fs L ld τ h a V) {z} (ap : Apt ω U (a.enc ++ [z]) h.cells) :
    RI K ps fs L ld τ h { a with enc := a.enc ++ [z] } { V with tab := (V.tab.1 ++ [z], V.tab.2) } :=
  ⟨I.wal, I.w1, I.w2, I.box, I.took.imp fun _ _ b => ⟨b.1, b.2.1, b.2.2.1, res_mono (fun c y g => by
      simp only [Tab.dec, List.find?_append, Option.or_eq_some_iff, Option.or_eq_none_iff] at g ⊢
      refine g.imp .inl fun g => ⟨⟨g.1, List.find?_eq_none.2 (List.forall_mem_singleton.2 fun e => ?_)⟩, g.2⟩
      obtain ⟨u, e0, k, f, l, d, -⟩ := I.tb.hid y (List.mem_of_find?_eq_some g.2)
      have := List.find?_some g.2
      exact ap.2 _ (mem_cells f l) (by simp [← d, of_decide_eq_true this, of_decide_eq_true e])) b.2.2.2⟩,
    I.nts, I.adr, I.adr0, I.nd, I.pend, I.live, I.live0, I.u1, I.u2, I.u3, I.a1, I.a2, I.gvn, I.rules,
    congrArg (· ++ [z]) I.tb.1, ap, I.tb.3, I.tb.4, I.tb.5⟩
theorem Heard.tock (H : Heard s C σ rq) : Heard s { C with t := C.t + 1 } σ rq :=
  ⟨fun w x l => H.1 w x (Nat.le_of_succ_le l), fun z m => (H.2 z m).imp_left Nat.lt_succ_of_lt⟩
theorem real_query (hP : P.Ok) (hS : S.Correct) (I : RC P S R ω s C h a (view σ)) (H : Heard s C σ rq) (g : Ghost ps C) {q}
    (al : (C.real ps).allows P.E P.M (X P R) q) : let D := C.real (C.pays ++ early P R C q)
    (∀ k, (nameT s t ET (early P R C q) h fun h => stepT P R s t ET rq D h a q k).run ω = t) ∨ ∃ h' γ r,
      Den ω (nameT s t ET (early P R C q) h) h' ∧ Den ω (stepT P R s t ET rq D h' a (q.set γ)) r ∧ Ghost ps D ∧
      D.allows P.E P.M (X P R) (q.set γ) ∧ (answer P.E SC ω s (C.real ps) σ q).1 = r.1 ∧
      (D.after P.E q r.1).real ((C.real ps).after P.E q r.1).pays = (C.real ps).after P.E q r.1 ∧
      RC P S R ω s (D.after P.E q r.1) r.2.1 r.2.2 (view (answer P.E SC ω s (C.real ps) σ q).2) ∧
      Heard s (D.after P.E q r.1) (answer P.E SC ω s (C.real ps) σ q).2 (Function.update rq C.t (req r.1)) ∧
      Ghost ((C.real ps).after P.E q r.1).pays (D.after P.E q r.1) := by
  obtain ⟨g', nd, w, -, γ, al', nm⟩ := early_spec g al
  generalize early P R C q = l at *
  rcases den_name (t := t) l I nd fun x m => ⟨(w x m).1, ((w x m).2 s).1, ((w x m).2 s).2.2,
    (I.pend _ _ ((w x m).2 s).1).1.1 ((w x m).2 s).2.1⟩ with d | ⟨h', ⟨I', -⟩, d⟩
  · exact .inl fun _ => d _
  rcases rsteps (t := t) (C := C.real (C.pays ++ l)) hP hS I' g'.nd' H al' nm with d' | ⟨r, ⟨e, J⟩, d'⟩
  · exact .inl fun k => (d _).trans (step_set (γ := γ) ▸ d' _)
  obtain ⟨e1, e2⟩ := g'.answer (E := P.E) (q := q) SC ω s σ γ
  have H' := Heard.step (P := P) (S := S) (R := R) (ω := ω) (C := C.real (C.pays ++ l)) H (q.set γ)
  rw [e1, e] at e2; rw [e, after_set] at H'; rw [after_set] at J; rw [← e1] at e J H'
  exact .inr ⟨h', γ, r, d, d', g', al', e, e2, J, H', g'.after al r.1⟩
theorem real_game (hP : P.Ok) (hS : S.Correct) (A : Adv G) : ∀ {rq ps C h a σ}, RC P S R ω s C h a (view σ) → Heard s C σ rq →
    Ghost ps C → (gameT P S R s t ET A rq ps C h a).run ω = game P.E P.M SC (X P R) ω s A (C.real ps) σ ∨
    (gameT P S R s t ET A rq ps C h a).run ω = t := by
  induction A with
  | out b => exact fun _ _ _ => .inl rfl
  | call c k ih =>
    intro rq ps C h a σ I H g
    by_cases n' : ∀ d x, c ≠ .dec d x
    swap
    · simp only [not_forall, not_not] at n'
      obtain ⟨d, x, rfl⟩ := n'
      rw [gameT]
      rcases den_dec (t := t) I d x with d | ⟨_, rfl, d⟩
      · exact .inr (d _)
      rw [d, game, ← show σ.box.1 = mb a.B from I.box]; exact ih _ I H g
    by_cases n : ∀ e r N x, c ≠ .enc e r N x
    · obtain ⟨r, d, e⟩ := den_call (P := P) (S := S) (R := R) (ω := ω) (U := U) C.L a.B c σ.box.2 n n'
      rw [gameT, d, game, show σ.box = (mb a.B, σ.box.2) from Prod.ext I.box rfl, e]; exacts [ih _ I.setBox H g, n, n']
    simp only [not_forall, not_not] at n
    obtain ⟨e, r, N, x, rfl⟩ := n
    rw [gameT, Play.run]
    rcases den_apart (P := P) (S := S) (ω := ω) (t := t) (a.enc ++ [⟨_, e, N, x⟩]) h.cells with d | ⟨_, ap, d⟩
    · exact .inr (d _)
    rw [d, game, ← show σ.box.1 = mb a.B from I.box]; exact ih _ (I.addEnc ap) H g
  | query q k ih =>
    intro rq ps C h a σ I H g
    simp only [gameT, game]
    split
    swap; · cases q <;> exact ih _ (C := { C with t := C.t + 1 }) I.tock H.tock ⟨g.1, g.2, g.3, g.4, g.5, g.6⟩
    rcases real_query (t := t) hP hS I H g ‹_› with d | ⟨h', γ, r, d, d', -, -, e, e2, J⟩
    · exact .inr (d _)
    have := ih r.1 J.1 J.2.1 J.2.2
    rw [e2] at this
    rw [d, ← step_set (γ := γ), d', e]; exact this
theorem start_ok (hL : P.L + 1 < 2 ^ P.d') : let σ : Priv G := ⟨fun _ => none, (0, [], []), [], [], []⟩
    RC P S R ω s .init ⟨[], [], []⟩ ⟨[], [], ⟨[], []⟩, []⟩ (view σ) ∧ Heard s .init σ (fun _ => none) ∧ Ghost [] (.init : Pub G) := by
  have f : forms (fullChain P []) = [] := List.eq_nil_iff_forall_not_mem.2 fun x m => by
    obtain ⟨b, hb, hY⟩ := mem_forms.1 m
    have := List.mem_of_getElem? hb
    simp [fullChain] at this; simp [this] at hY
  exact ⟨⟨fun _ => ⟨rfl, rfl⟩, nofun, fun _ _ => ⟨rfl, fun _ => rfl⟩, rfl, .nil,
    .nil, nofun, fun _ _ => rfl, fun _ => List.nodup_singleton _, nofun, nofun, fun _ _ => rfl, nofun, nofun, nofun, nofun,
    nofun, nofun, show Rules P (fullChain P []) from ⟨by rw [fullChain_len]; exact hL, by simp [fullChain, leaves], by rw [f]; nofun,
      by rw [N4, shown, f]; exact .nil⟩, rfl, ⟨nofun, nofun⟩, nofun, nofun, nofun⟩, ⟨fun _ _ _ => rfl, nofun⟩, ⟨nofun, nofun, nofun, ⟨fun _ => id, nofun, nofun⟩, .nil, .nil⟩⟩
theorem real_play (hP : P.Ok) (hS : S.Correct) (hL : P.L + 1 < 2 ^ P.d') (A : Adv G) :
    (playT P S R s t A).run ω = play P.E P.M (scheme P S R) (X P R) ω s A ∨ (playT P S R s t A).run ω = t := by
  rw [playT, Den.each _ _ (fun _ _ => .dec _)]
  obtain ⟨a, b, c⟩ := start_ok (U := U) hL
  exact real_game hP hS A a b c
#print axioms real_play
end PrivacyGame.Recursive
