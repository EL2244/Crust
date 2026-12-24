import Common.Tools.Same
import Vrf.Core.Statement.Laws
/-! # Other code with the same law -/
noncomputable section
namespace Vrf.Core
open Classical Common Quantum
variable {Q Q' I α β σ : Type} {R : Q → Type} {R' : Q' → Type} {E : Env Q R}

namespace Agree
theorem refl (p : Prog Q R α) : Agree E p p := fun _ => rfl
theorem of_eq {p p' : Prog Q R α} (e : p = p') : Agree E p p' := e ▸ refl p
theorem trans {p p' p'' : Prog Q R α} (e : Agree E p p') (e' : Agree E p' p'') : Agree E p p'' := fun s => (e s).trans (e' s)
theorem bind {p p' : Prog Q R α} {f f' : α → Prog Q R β} (e : Agree E p p') (e' : ∀ a, Agree E (f a) (f' a)) :
    Agree E (p >>= f) (p' >>= f') := fun s => by
  rw [lawWith_seq, lawWith_seq, e]; exact congrArg _ (funext fun r => e' _ _)
theorem after (p : Prog Q R α) {f f' : α → Prog Q R β} (e : ∀ a, Agree E (f a) (f' a)) : Agree E (p >>= f) (p >>= f') := (refl p).bind e
theorem map {p p' : Prog Q R α} (e : Agree E p p') (f : α → β) : Agree E (f <$> p) (f <$> p') := e.bind fun _ => refl _
theorem elim (o : Option α) (p : Prog Q R β) {f f' : α → Prog Q R β} (e : ∀ a, Agree E (f a) (f' a)) :
    Agree E (o.elim p f) (o.elim p f') := by cases o; exacts [refl _, e _]
theorem ite (c : Prop) [Decidable c] {p p' q q' : Prog Q R α} (e : Agree E p p') (e' : Agree E q q') :
    Agree E (if c then p else q) (if c then p' else q') := by split <;> assumption
theorem each {n : ℕ} {f f' : Fin n → Prog Q R α} (e : ∀ i, Agree E (f i) (f' i)) : Agree E (each n f) (each n f') := by
  induction n with
  | zero => exact refl _
  | succ n ih => exact (e 0).bind fun _ => (ih fun i => e i.succ).bind fun _ => refl _
theorem foldr (l : List α) {f f' : α → Prog Q R β → Prog Q R β} (e : ∀ a w w', Agree E w w' → Agree E (f a w) (f' a w'))
    (z : Prog Q R β) : Agree E (l.foldr f z) (l.foldr f' z) := by
  induction l with
  | nil => exact refl _
  | cons a l ih => exact e a _ _ ih
theorem anyOf (l : List α) {f f' : α → Prog Q R Prop} (e : ∀ a, Agree E (f a) (f' a)) : Agree E (anyOf l f) (anyOf l f') := by
  induction l with
  | nil => exact refl _
  | cons a l ih => exact (e a).bind fun _ => ih.bind fun _ => refl _
theorem mapM (l : List α) {f f' : α → Prog Q R β} (e : ∀ a, Agree E (f a) (f' a)) : Agree E (l.mapM f) (l.mapM f') := by
  induction l with
  | nil => exact refl _
  | cons a l ih => simp only [List.mapM_cons]; exact (e a).bind fun _ => ih.bind fun _ => refl _
theorem serve (p : Prog Q' R' α) {h h' : (x : Q') → σ → Prog Q R (R' x × σ)} (e : ∀ x s, Agree E (h x s) (h' x s)) (s : σ) :
    Agree E (p.serve h s) (p.serve h' s) := fun t => by
  rw [lawWith_serve, lawWith_serve]; congr 2; funext x u; rw [e x u.1 u.2]
theorem pr {p p' : Prog Q R Prop} (e : Agree E p p') : E.Pr p = E.Pr p' := by
  unfold Env.Pr Env.law; simp only [show ∀ s, _ from e]
/-- Code on one type of states whose steps agree. -/
theorem run {f f' : Prog Q R (I × σ)} {h h' : (x : Q') → σ → Prog Q R (R' x × σ)} {l l' : α → σ → Prog Q R Prop}
    (ef : Agree E f f') (eh : ∀ x s, Agree E (h x s) (h' x s)) (el : ∀ a s, Agree E (l a s) (l' a s)) (A : I → Prog Q' R' α) :
    E.Pr (Code.run ⟨σ, fun _ : Unit => f, h, l⟩ A ()) = E.Pr (Code.run ⟨σ, fun _ : Unit => f', h', l'⟩ A ()) :=
  (ef.bind fun y => (serve (A y.1) eh y.2).bind fun r => el r.1 r.2).pr
end Agree

namespace Proof
theorem agreeFixed : Laws.AgreeFixed := fun Q α R g p p' => by
  refine ⟨fun e => by rw [Common.fixed_eq_lawWith, Common.fixed_eq_lawWith]; exact congrArg _ (e ()), fun e s => ?_⟩
  have back (p : Prog Q R α) : lawWith (Env.fixed g).answer p s = (fixed g p).map (·, ()) := by
    rw [Common.fixed_eq_lawWith, PMF.map_comp]; exact (PMF.map_id _).symm
  rw [back, back, e]
attribute [local irreducible] Agree
section
variable (S : System Q R) (start : Prog Q R (S.Pub × S.σ)) (output : S.Pub → S.Entry → S.σ → Prog Q R (Option S.Out))
  (act : S.Pub → (a : S.Act) → S.σ → Prog Q R (S.Ans a × S.σ)) (done : (a : S.Act) → S.Ans a → Bool)
  (opens : List (S.Act × Bool) → S.Entry → Prop) (peek : S.Pub → (p : S.Peek) → S.σ → Prog Q R (S.Seen p))
/-- A system on the types of `S`. -/
@[reducible] def twin : System Q R := { S with start, output, act, done, opens, peek }
theorem twin_eq (h₁ : start = S.start) (h₂ : output = S.output) (h₃ : act = S.act) (h₄ : done = S.done) (h₅ : opens = S.opens)
    (h₆ : peek = S.peek) : twin S start output act done opens peek = S := by subst_vars; rfl
theorem acts_twin (h : done = S.done) (l : S.Log) :
    System.acts (S := twin S start output act done opens peek) l = System.acts l := by
  subst h; exact congrArg (List.filterMap · l) (funext fun | ⟨.output _, _⟩ | ⟨.act _, _⟩ | ⟨.peek _, _⟩ => rfl)
theorem fresh_twin : System.Fresh (S := S) = System.Fresh (S := S.recode start output act peek) := funext₂ fun l e =>
  congrArg (fun m => ¬ System.Opened (S := S) m e ∧ ∀ r, (⟨.output e, r⟩ : (c : S.Ask) × S.Reply c) ∉ l)
    (acts_twin S start output act S.done S.opens peek rfl l).symm
theorem layer_eq {J : Type} (L : Layer I R' α J R β) (ν first host last) (h₁ : ν = L.ν) (h₂ : first = L.first) (h₃ : host = L.host)
    (h₄ : last = L.last) : (⟨L.σ, L.Z, L.V, ν, first, host, last⟩ : Layer I R' α J R β) = L := by subst_vars; rfl
/-- A simulator reads no code of its system. -/
def carry (M : S.Sim) : (S.recode start output act peek).Sim :=
  ⟨M.τ, M.Z, M.V, M.ν, M.start, M.oracle, M.defined, M.agrees, M.act, M.peek, M.keeps⟩
theorem carry_game (M : S.Sim) (μ) : (carry S start output act peek M).game μ = M.game μ := by
  have u {γ : Type} (l) (p : S.Reads M.V γ) : (carry S start output act peek M).under l p = M.under l p :=
    congrArg (Prog.via · p) (funext fun | .inl (.inl _) | .inl (.inr _) | .inr _ => rfl)
  refine layer_eq (M.game μ) _ _ _ _ (funext fun | .inl _ | .inr _ => rfl) (funext fun _ => congrArg _ (u ..)) ?_ rfl
  funext c s
  rcases c with x | e | a | p
  · exact congrArg (_ <$> ·) (u s.2 (M.oracle x s.1))
  · exact congrArg (· >>= _) (u ..)
  · exact congrArg₂ bind (u ..) (funext fun _ => congrArg (· >>= _) (u ..))
  · exact congrArg (_ <$> ·) (u s.2 (M.peek p s.1))
variable {S start output act peek} (es : Agree E S.start start) (eo : ∀ k e s, Agree E (S.output k e s) (output k e s))
  (ea : ∀ k a s, Agree E (S.act k a s) (act k a s)) (ep : ∀ k p s, Agree E (S.peek k p s) (peek k p s))
include eo ea ep in
theorem host_twin : ∀ x s, Agree E (S.host x s) ((twin S start output act done opens peek).host x s) := by
  rintro (x | e | a | p) s
  exacts [Agree.refl _, (eo ..).map _, (ea ..).map _, (ep ..).map _]
include es eo ea ep in
theorem chance_twin {win win' : S.Goal α} (A) (e : ∀ a s, Agree E (win a s) (win' a s)) :
    S.chance E win A = (twin S start output act done opens peek).chance E win' A :=
  Agree.run (es.map _) (host_twin done opens eo ea ep) e A
include es eo ea ep in
theorem real_twin (A) : S.real E A = (twin S start output act done opens peek).real E A := by
  refine Agree.run (h := S.bare.host) (h' := (twin S start output act done opens peek).bare.host) (es.map _) ?_ (fun _ _ => Agree.refl _) A
  rintro (x | e | a | p) s
  exacts [Agree.refl _, (eo ..).map _, (ea ..).map _, (ep ..).map _]
end
theorem recodeSystem : Laws.RecodeSystem := fun Q R E S start output act peek es eo ea ep => by
  have test (μ b A) : E.Pr ((S.test μ b).run A ()) = E.Pr (((S.recode start output act peek).test μ b).run A ()) := by
    refine Agree.run (h := S.tested μ b) (h' := (S.recode start output act peek).tested μ b) (es.map _) ?_ (fun a s => ?_) A
    · rintro (x | c | e) s
      exacts [Agree.refl _, (host_twin _ _ eo ea ep ..).map _, (eo ..).bind fun _ => Agree.refl _]
    · exact Agree.of_eq (congrArg (fun F => pure (a ∧ ∀ e ∈ s.2.1, F s.1.2.2 e)) (fresh_twin S start output act peek))
  refine ⟨fun _ _ _ => chance_twin _ _ es eo ea ep, fun n A => chance_twin _ _ es eo ea ep A fun l s => Agree.anyOf _ fun g => ?_,
    real_twin _ _ es eo ea ep, fun μ A => congrArg₂ (· - ·) (test ..) (test ..), fun M =>
    ⟨carry S start output act peek M, fun μ => ⟨carry_game .., fun A => ?_⟩⟩⟩
  · exact ((eo ..).map _).trans (Agree.of_eq (congrArg (fun F => (fun y => F s.2.2 g.1 ∧ y = some g.2) <$> output s.1 g.1 s.2.1)
      (fresh_twin S start output act peek)))
  · exact congrArg₂ (|· - ·|) (real_twin _ _ es eo ea ep A) (by rw [carry_game])
theorem recodeVerifier : Laws.RecodeVerifier := fun Q Y R E S v ev => by
  have late {m N} (χ) (l l') (e : ∀ f p, Agree E (l f p) (l' f p)) (A : S.Owner m N) :
      E.Pr ((S.late χ l).run A ()) = E.Pr (((S.recode v).late χ l').run A ()) :=
    Agree.run (h := (S.late χ l).host) (h' := ((S.recode v).late χ l').host) (l := (S.late χ l).last)
      (l' := ((S.recode v).late χ l').last) (Agree.refl (pure ((), none)))
      (by rintro (x | k) s <;> exact Agree.of_eq rfl) (fun _ _ => Agree.elim _ _ fun _ => Agree.ite _ (e ..) (Agree.refl _)) A
  exact ⟨fun _ _ => Agree.pr (Agree.after _ fun _ => Agree.anyOf _ fun _ => (ev ..).bind fun _ => Agree.refl _),
   fun _ => Agree.pr (Agree.after _ fun _ => (ev ..).bind fun _ => (ev ..).bind fun _ => Agree.refl _),
   fun _ => Agree.pr (Agree.after _ fun _ => (ev ..).bind fun _ => (ev ..).bind fun _ => Agree.refl _),
   fun _ _ => Agree.pr (Agree.after _ fun _ => (ev ..).bind fun _ => Agree.refl _),
   fun _ _ => Agree.pr (Agree.after _ fun _ => Agree.map (by
     exact Agree.foldr _ (fun c _ _ w => by exact (ev c.1 c.2.1 c.2.2).bind fun _ => w.bind fun _ => Agree.refl _) _) _),
   fun _ _ _ _ A => ⟨late _ _ _ (fun _ _ => (Agree.each fun _ => Agree.elim _ _ fun _ => ev ..).map _) A,
     fun _ => late _ _ _ (fun _ _ => Agree.refl _) A⟩,
   fun _ => ⟨fun _ => Agree.pr (Agree.after _ fun _ => (ev ..).bind fun _ => (ev ..).bind fun _ => Agree.refl _),
     fun _ _ => Agree.pr (Agree.after _ fun _ => Agree.anyOf _ fun _ => (ev ..).bind fun _ => Agree.refl _)⟩⟩
theorem recodeScheme : Laws.RecodeScheme := fun Q R E S g e p v eg ee ep ev => by
  intro S'
  have fails (b pk k x a) : Agree E (S.fails b pk k x a) (S'.fails b pk k x a) :=
    (ee ..).bind fun _ => (ep ..).bind fun _ => Agree.elim _ _ fun _ => (ev ..).map _
  refine ⟨fun x a => Agree.pr (eg.bind fun _ => fails ..), fun U => ?_⟩
  intro T T'
  have es : Agree E T.start T'.start := (Agree.each fun _ => eg).map _
  have eo : ∀ k e s, Agree E (T.output k e s) (T'.output k e s) := fun _ _ _ => ee ..
  have ea : ∀ k a s, Agree E (T.act k a s) (T'.act k a s) := by
    rintro k (⟨i, x, a⟩ | i) s; exacts [(ep ..).map _, Agree.refl _]
  have ek : ∀ k p s, Agree E (T.peek k p s) (T'.peek k p s) := fun _ p => p.elim
  have hd : T'.done = T.done := by funext a r; cases a <;> rfl
  have ch {α} {win win' : T.Goal α} (A) (e : ∀ a s, Agree E (win a s) (win' a s)) : T.chance E win A = T'.chance E win' A :=
    Agree.run (h := T.host) (h' := T'.host) (es.map _) (by
      rintro (x | e | a | p) s; exacts [Agree.refl _, (eo ..).map _, (ea ..).map _, p.elim]) e A
  refine ⟨?_, recodeSystem Q R E T _ _ _ _ es eo ea ek, fun due A => ch A fun g s => ?_, fun A => ch A fun g s => ?_,
    fun A => ch A fun g s => ?_, fun A => ch A fun g s => ?_⟩
  · exact twin_eq (T.recode T'.start T'.output T'.act T'.peek) T'.start T'.output T'.act T'.done T'.opens T'.peek rfl rfl rfl hd rfl rfl
  · exact (fails true (s.1 g.1) (s.2.1 g.1) g.2.1 g.2.2).map _
  · exact fails false (s.1 g.1) (s.2.1 g.1) g.2.1 g.2.2
  · exact (ev ..).bind fun _ => (ee ..).bind fun _ => Agree.refl _
  refine (ev ..).bind fun _ => ?_
  rw [show System.acts (S := T') s.2.2 = System.acts (S := T) s.2.2 from acts_twin T T'.start T'.output T'.act _ T'.opens T'.peek hd _]
  exact Agree.refl _
theorem recodeTag : Laws.RecodeTag := by
  intro Q R E S g e q r c p v eg ee eq er ec ep ev S'
  have desk : ∀ x s, Agree E (S.desk x s) (S'.desk x s) := by
    rintro (x | k | ⟨j, z⟩ | ⟨j, x, π⟩) s
    · exact Agree.refl _
    · exact (eq _).map _
    · simp only [Tag.desk]
      rcases s.1[j]? with _ | ⟨k, w | w | _⟩
      exacts [Agree.refl _, (ec ..).map _, Agree.refl _, Agree.refl _]
    · simp only [Tag.desk]
      rcases s.1[j]? with _ | ⟨k, w | w | _⟩
      exacts [Agree.refl _, Agree.refl _, (ev ..).map _, Agree.refl _]
  refine ⟨fun xs => Agree.pr (eg.bind fun k => (eq _).bind fun _ => (er ..).bind fun y => Agree.elim _ _ fun l => (ec ..).bind fun z =>
    Agree.elim _ _ fun w => ?_), fun A => Agree.run (Agree.refl _) desk (fun _ _ => Agree.refl _) A,
    fun _ A => Agree.run (Agree.refl _) desk (fun _ _ => Agree.refl _) A,
    fun _ A => Agree.run (Agree.refl _) desk (fun _ _ => Agree.refl _) A, fun n b => ?_⟩
  · generalize (y.2, l.2) = s
    generalize some w = o
    induction xs generalizing s o with
    | nil => exact Agree.refl _
    | cons x xs ih =>
      exact Agree.elim _ _ fun _ => (ee ..).bind fun _ => (ep ..).bind fun _ => Agree.elim _ _ fun _ => (ev ..).bind fun _ =>
        Agree.ite _ (Agree.refl _) (ih _ _)
  · intro T T'
    have hd : T'.done = T.done := by funext a r; cases a <;> rfl
    refine ⟨twin_eq (T.recode T'.start T'.output T'.act T'.peek) _ _ _ T'.done T'.opens _ rfl rfl rfl hd rfl rfl,
      recodeSystem Q R E T _ _ _ _ ((Agree.each fun _ => eg).map _) (fun _ _ _ => ee ..) ?_ fun _ p => p.elim⟩
    rintro k (⟨i, z⟩ | ⟨i, j, x, a⟩) s
    exacts [(er ..).map _, Agree.elim _ _ fun _ => (ep ..).map _]
theorem recodeRing : Laws.RecodeRing := by
  intro Q R E S g e p v eg ee ep ev S'
  have es (n c) : Agree E (S.system n c).start (S'.system n c).start := (Agree.each fun _ => eg).map _
  have eo (n c) : ∀ k e s, Agree E ((S.system n c).output k e s) ((S'.system n c).output k e s) := fun _ _ _ => ee ..
  have ea (n c) : ∀ k a s, Agree E ((S.system n c).act k a s) ((S'.system n c).act k a s) := by
    rintro k (⟨i, l, x, m, a⟩ | i) s; exacts [Agree.ite _ ((ep ..).map _) (Agree.refl _), Agree.refl _]
  have ek (n c) : ∀ k p s, Agree E ((S.system n c).peek k p s) ((S'.system n c).peek k p s) := fun _ p => p.elim
  refine ⟨fun _ _ => Agree.pr (Agree.after _ fun _ => Agree.anyOf _ fun _ => (ev ..).bind fun _ => Agree.refl _),
    fun _ => Agree.pr (Agree.after _ fun _ => (Agree.mapM _ fun _ => ev ..).bind fun _ => Agree.refl _),
    fun _ _ => Agree.pr (Agree.after _ fun _ => (ev ..).bind fun _ => Agree.refl _), fun n => ⟨fun c => ?_, fun M μ A => ?_⟩⟩
  · intro T T'
    have hd : T'.done = T.done := by funext a r; cases a <;> rfl
    have ch {α} {win win' : T.Goal α} (A) (e : ∀ a s, Agree E (win a s) (win' a s)) : T.chance E win A = T'.chance E win' A :=
      Agree.run (h := T.host) (h' := T'.host) ((es n c).map _) (by
        rintro (x | e | a | p) s; exacts [Agree.refl _, (eo n c ..).map _, (ea n c ..).map _, p.elim]) e A
    have ac (l) : System.acts (S := T') l = System.acts (S := T) l := acts_twin T T'.start T'.output T'.act _ T'.opens T'.peek hd _
    refine ⟨?_, recodeSystem Q R E T _ _ _ _ (es n c) (eo n c) (ea n c) (ek n c), fun A => ch A fun ⟨i, l, x, m, a⟩ s => ?_,
      fun A => ch A fun g s => ?_, fun A => ch A fun ⟨i, x, g⟩ s => ?_⟩
    · exact twin_eq (T.recode T'.start T'.output T'.act T'.peek) T'.start T'.output T'.act T'.done T'.opens T'.peek rfl rfl rfl hd rfl rfl
    · exact (ee (s.2.1 i) x).bind fun _ => (ep (s.2.1 i) l x m a).bind fun _ => (Agree.elim _ _ fun _ => ev l x m _).bind fun _ => Agree.refl _
    · refine (ev g.1 g.2.1 g.2.2.1 g.2.2.2).bind fun _ => ?_
      rw [ac]; exact Agree.refl _
    · refine (ev g.1 g.2.1 g.2.2.1 g.2.2.2).bind fun _ => (ee (s.2.1 i) x).bind fun _ => ?_
      rw [ac]; exact Agree.refl _
  · refine congrArg₂ (|· - ·|) (real_twin (S := S.system n false) (S'.system n false).done (S'.system n false).opens (es n _) (eo n _) (ea n _) (ek n _) A) ?_
    let G := Ring.Blind.game (S := S') ⟨M.τ, M.Z, M.V, M.ν, M.start, M.oracle, M.prove⟩ μ
    refine congrArg (fun L : Layer _ _ _ _ _ _ => E.Pr (L.run A ())) (layer_eq (M.game μ) G.ν G.first G.host G.last (funext fun | .inl _ | .inr _ => rfl) ?_ ?_ rfl).symm
    · exact funext fun _ => congrArg (fun h => _ <$> M.start.via h) (funext fun | .inl _ | .inr _ => rfl)
    · funext c s
      rcases c with x | e | (⟨i, l, x, m, a⟩ | i) | p
      · exact congrArg (fun h => _ <$> (M.oracle x s.2).via h) (funext fun | .inl _ | .inr _ => rfl)
      · rfl
      · refine if_congr Iff.rfl (congrArg (_ >>= ·) (funext fun y => ?_)) rfl
        exact congrArg (fun h => (M.prove l x m a y s.2).via h >>= _) (funext fun | .inl _ | .inr _ => rfl)
      · rfl
      · exact p.elim
theorem left_each {n : ℕ} (f : Fin n → Prog Q R α) : left (R' := R') (each n f) = each n fun i => left (f i) := via_each _ f
theorem left_map (f : α → β) (p : Prog Q R α) : left (R' := R') (f <$> p) = f <$> left p := via_map _ p f
theorem hashedSystems : Laws.HashedSystems := fun Q J Y R => by
  refine ⟨fun S name U => ?_, fun T n b => ?_⟩
  · let T' := (S.hashedBy Y name).system U
    refine twin_eq ((S.system U).hashed Y id fun k e => name (k e.1) e.2) T'.start T'.output T'.act T'.done T'.opens T'.peek ?_ rfl ?_ ?_ rfl ?_
    · exact (left_map ..).trans (congrArg _ (left_each _)) |>.symm
    · funext k a s; rcases a with ⟨i, x, a⟩ | i
      exacts [(left_map ..).symm, rfl]
    · funext a r; cases a <;> rfl
    · funext k p; exact p.elim
  · let T' := (T.hashed Y).system n b
    refine twin_eq ((T.system n b).hashed Y id fun k e => pure (k e.1, e.2)) T'.start T'.output T'.act T'.done T'.opens T'.peek ?_ rfl ?_ ?_ rfl ?_
    · exact (left_map ..).trans (congrArg _ (left_each _)) |>.symm
    · funext k a s; rcases a with ⟨i, z⟩ | ⟨i, j, x, a⟩
      · exact (left_map ..).symm
      · show Option.elim _ _ _ = left (Option.elim _ _ _)
        cases (s i).2.2[j]?
        exacts [rfl, (left_map ..).symm]
    · funext a r; cases a <;> rfl
    · funext k p; exact p.elim
end Proof
end Vrf.Core
