import Vrf.Symmetric.AnyKey.Proof.Written
import Vrf.Qrom.Proof.Normal.Runs
import Vrf.Qrom.Proof.Normal.Listed
/-! # From typed oracles to strings: honest users -/
noncomputable section
namespace Vrf.Symmetric.Writing
open Classical Vrf.Core Vole Qrom Effort
open Common hiding beside right
open Quantum (Tabled)
variable {Q Q' G Z α : Type} {R : Q → Type} {R' : Q' → Type} {RG : G → Type} {V : Z → Type} {S : Scheme Q R} {C : Writing S R'}
  {back : (y : Q') → Prog (Q ⊕ Z) (Two R V) (R' y)} {E : Env Q R} {E' : Env Q' R'} {ρ : (z : Z) → PMF (V z)} (U : S.Users)
theorem game_run (T : System Q R) (w : T.Goal α) (A) : (T.game w).run A () =
    T.start >>= fun y => (A y.1).serve T.host (y.1, y.2, []) >>= fun r => w r.1 r.2 := bind_map_left ..
theorem test_run (T : System Q R) (μ real A) : (T.test μ real).run A () = T.start >>= fun y =>
    (A y.1).serve (T.tested μ real) ((y.1, y.2, []), ∅, fun _ => none) >>= fun r => pure (r.1 ∧ ∀ e ∈ r.2.2.1, System.Fresh r.2.1.2.2 e) :=
  bind_map_left ..
variable (C) in
def log (l : (S.system U).Log) : (C.scheme.system U).Log := l.map fun e => ⟨e.1, C.reply U e.1 e.2⟩
variable (C) in
def lift (s : (S.system U).State) : (C.scheme.system U).State := (C.put ∘ s.1, s.2.1, C.log U s.2.2)
theorem acts_log (l) : System.acts (C.log U l) = System.acts l := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rcases e with ⟨e | (_ | _) | p, r⟩
    · exact ih
    · refine congrArg₂ _ (congrArg (Prod.mk _) ?_) ih
      rcases r with ⟨_ | _, _⟩ <;> rfl
    · exact congrArg (_ :: ·) ih
    · exact p.elim
theorem fresh_log (l e) : System.Fresh (C.log U l) e ↔ System.Fresh l e := by
  refine and_congr (by rw [acts_log]; rfl) ⟨fun h r m => h _ (List.mem_map.2 ⟨_, m, rfl⟩), fun h r m => ?_⟩
  obtain ⟨⟨c, r'⟩, m, e⟩ := List.mem_map.1 m
  obtain rfl : c = _ := congrArg Sigma.fst e
  exact h _ m
/-- k undoes the layer on the scheme's code, which u then runs. -/
structure Undone (C : Writing S R') (k : (y : Q') → Prog G RG (R' y)) (u : (z : Q) → Prog G RG (R z)) : Prop where
  (keygen : (S.keygen.via C.layer).via k = S.keygen.via u) (eval : ∀ pk s x, ((S.eval pk s x).via C.layer).via k = (S.eval pk s x).via u)
  (prove : ∀ pk s x a, ((S.prove pk s x a).via C.layer).via k = (S.prove pk s x a).via u) (key : ∀ pk, C.key (C.put pk) = pk)
variable {k : (y : Q') → Prog G RG (R' y)} {u : (z : Q) → Prog G RG (R z)} (h : C.Undone k u)
include h
theorem Undone.start : (C.scheme.system U).start.via k = (fun y => (C.put ∘ y.1, y.2)) <$> (S.system U).start.via u := by
  simp only [via_map, via_each, h.keygen, Functor.map_map]
  rw [each_map (g := fun _ => Prod.map C.put id), Functor.map_map]; rfl
theorem Undone.output (s : (S.system U).State) (e) : ((C.scheme.system U).output (C.put ∘ s.1) e s.2.1).via k =
    Option.map C.str <$> ((S.system U).output s.1 e s.2.1).via u := by
  simp only [via_map, Function.comp, h.key, h.eval]
theorem Undone.ask (c s) : ((C.scheme.system U).host (.inr c) (C.lift U s)).via k =
    (fun r => (C.reply U c r.1, C.lift U r.2)) <$> ((S.system U).host (.inr c) s).via u := by
  rcases c with e | (⟨i, x, a⟩ | i) | p
  · simp only [System.host, lift, via_map, Function.comp, h.key, h.eval, Functor.map_map]; rfl
  · simp only [System.host, lift, via_map, Function.comp, h.key, h.prove, Functor.map_map]; rfl
  · rfl
  · exact p.elim
omit h
variable (H : C.Faithful back E E' ρ)
include H
theorem Faithful.correct {δ} (A : Correct S E δ) : Correct C.scheme E' δ := by
  have v : Via E' (beside E (.random ρ)) back := H.law
  have hF : Tabled (.random ρ) all := Quantum.Lifting.tabled_random ..
  have un (g) : C.Undone (down back g) call := ⟨by rw [H.keygen.down, via_self], fun _ _ _ => by rw [(H.eval ..).down, via_self],
    fun _ _ _ _ => by rw [(H.prove ..).down, via_self], H.key⟩
  have fl (g strict pk s x a) : (C.scheme.fails strict (C.put pk) s x a).via (down back g) = S.fails strict pk s x a := by
    simp only [Scheme.fails, via_bind, H.key, (H.eval ..).down, (H.prove ..).down, bind_map_left, Prod.map_fst]
    refine bind_congr fun y => bind_congr fun r => ?_
    cases r.1.1 with
    | none => rfl
    | some π =>
      simp only [Option.map_some, Option.elim_some, via_map, H.decode, (H.verify ..).down, Functor.map_map]
      refine congrArg (· <$> _) (funext fun w => propext ?_)
      rw [Ne, (Option.map_injective H.str).eq_iff, Option.map_eq_none_iff]
  have run (g U) {α} (B : (C.scheme.system U).Player α) (w : (C.scheme.system U).Goal α) (w' : (S.system U).Goal α)
      (e : ∀ a s, (w a (C.lift U s)).via (down back g) = w' a s) : ∃ B', (((C.scheme.system U).game w).run B ()).via (down back g) =
        ((S.system U).game w').run B' () := by
    let j : (c : _) → Prog _ (Two R (S.system U).Reply) (Two R' (C.scheme.system U).Reply c) :=
      fun | .inl y => left (down back g y) | .inr c => C.reply U c <$> call (R := Two R (S.system U).Reply) (.inr c)
    refine ⟨fun pk => (B (C.put ∘ pk)).via j, ?_⟩
    rw [game_run, game_run, via_bind, (un g).start, via_self, bind_map_left]
    simp only [via_bind, via_serve, serve_via]
    refine bind_congr fun y => ?_
    rw [show (C.put ∘ y.1, y.2, []) = C.lift U (y.1, y.2, []) from rfl, ← Nizk.serve_abs_inv (C.lift U)
      (h := fun x s => (j x).serve (S.system U).host s) (Inv := fun _ => True) (fun _ _ _ => Hop.leaves_true _) (fun x s _ => ?_) _ trivial,
      bind_map_left]
    · exact bind_congr fun r => e ..
    rcases x with y | c
    · simp only [j, left, serve_via, serve_call, System.host, serve_still (fun x => call x), via_self, via_map, via_call, Functor.map_map]
    · simp only [j, serve_map, serve_call, Functor.map_map, (un g).ask, via_self]
  refine ⟨fun U B => le_antisymm (v.le hF fun g => ?_) (Env.pr_nonneg ..), fun U due B => v.le hF fun g => ?_⟩
  · obtain ⟨B', e⟩ := run g U B (Scheme.errs U) (Scheme.errs (S := S) U) fun a s => fl ..
    rw [e]; exact (A.errs U B').le
  · obtain ⟨B', e⟩ := run g U B (Scheme.gaps U due) (Scheme.gaps (S := S) U fun l => due (C.log U l)) fun a s => (via_map ..).trans (congrArg _ (fl ..))
    rw [e]; exact A.gaps U _ B'
theorem Faithful.tests (μ real) (A : (C.scheme.system U).Tester) : E'.Pr (((C.scheme.system U).test (fun e => (μ e).map C.str) real).run A ()) =
    E.Pr (((S.system U).test μ real).run ((C.tester back U ρ).run A) ()) := by
  have un : C.Undone back fun z => call (R := Two R V) (.inl z) := ⟨H.keygen, H.eval, H.prove, H.key⟩
  rw [Via.pr H.law, test_run, test_run, via_bind, un.start, bind_map_left]
  simp only [Layer.run, Normal.aside_serve, Normal.aside_bind]
  rw [Normal.bind_aside, ← Normal.beside_pr]
  simp only [via_bind, via_serve, via_pure]
  refine Prog.Same.pr (.right _ fun y => ?_) _
  refine .trans ?_ (.of_eq (Normal.serve_nest (A (C.put ∘ y.1)) (C.tester back U ρ).host (fun r => pure r.1) _ _ () _).symm)
  refine Math.serve_same (fun s t => s = (C.lift U t.2.1, t.2.2.1, fun e => (t.2.2.2 e).map C.str)) ?_ ?_ _ rfl
  · rintro a _ t rfl
    simp only [lift, fresh_log]; exact .refl _
  rintro x _ ⟨⟨⟩, t⟩ rfl F F' hF
  have f (r s) : (F (r, C.lift U s.1, s.2.1, fun e => (s.2.2 e).map C.str)).Same (F' (r, (), s)) := hF r _ ((), s) rfl
  rcases x with y | c | e
  · simp only [System.tested, via_map, via_call, bind_map_left, Law.nest, tester, serve_map, serve_via]
    rw [show (fun x s => Prog.serve (Normal.beneath V ((S.system U).tested μ real)) _ s) = fun x s => (·, s) <$> call x from ?_, serve_still, via_self]
    · rw [bind_map_left]; exact .right _ fun _ => f _ _
    funext x s
    rcases x with x | z
    · simp only [left, via_call, serve_call, Normal.beneath, System.tested, via_map]
    · simp only [Core.right, via_call, serve_call, Normal.beneath]
  · simp only [System.tested, via_map, un.ask, Law.nest, tester, serve_map, left, via_call, serve_call, Normal.beneath, Functor.map_map]
    rw [bind_map_left, bind_map_left]
    exact .right _ fun r => f _ (r.2, t.2)
  · simp only [System.tested, via_bind, bind_map_left, Law.nest, tester, serve_map, left, via_call, serve_call, Normal.beneath,
      LawfulMonad.bind_assoc, Functor.map_map, lift, Function.comp, H.key, un.eval]
    refine .right _ fun o => ?_
    simp only [Option.map_eq_none_iff, via_ite, via_pure, via_map]
    split_ifs
    · exact f (o.map C.str) (t.1, insert e t.2.1, t.2.2)
    have g (w) : (F (some (C.str w), C.lift U t.1, insert e t.2.1,
        @Function.update _ _ (fun _ _ => propDecidable _) (fun e => (t.2.2 e).map C.str) e (some (C.str w)))).Same
        (F' (some (C.str w), (), t.1, insert e t.2.1, @Function.update _ _ (fun _ _ => propDecidable _) t.2.2 e (some w))) :=
      hF _ _ _ (by simp only [Prod.mk.injEq, true_and]; funext x; by_cases i : x = e <;> simp [i])
    cases t.2.2 e with
    | none => simp only [Option.map_none, Option.elim_none, via_sample, bind_map_left]; exact .trans (Prog.Same.sample_map _ _ _) (.right _ g)
    | some w => exact g w
theorem Faithful.calls {m : Q' ⊕ _ → Bool} {m' : Q ⊕ _ → Bool} (a : ∀ y x, m' (.inl x) → m (.inl y)) (b : ∀ c, m' (.inr c) = m (.inr c))
    (A : (C.scheme.system U).Tester) {n} (hA : ∀ k, Law.Calls m (A k) n) (k) : Law.Calls m' ((C.tester back U ρ).run A k) n := by
  refine Law.calls_map.2 (Normal.calls_keeps _ (p := (A (C.put ∘ k)).serve (C.tester back U ρ).host () >>= fun r => pure r.1)
    (lawCalls_bind (b := 0) ?_ fun _ => by trivial) _)
  refine lawCalls_mono (Normal.calls_serve (k := 1) (hA _) (fun x s => ?_) _) (one_mul n).le
  rcases x with y | c | e
  · refine lawCalls_map _ ?_
    have one : Law.Calls all (back y) 1 := (Reads.of_plain (a := all) (H.one y) fun _ _ => rfl).calls
    cases e : m (.inl y)
    · exact Nizk.calls_via_zero (fun | .inl x => Hop.calls_call _ (by cases i : m' (.inl x); exacts [by simp [i], by simp [a y x i] at e])
                                     | .inr _ => Hop.calls_call _ le_rfl) _
    · exact Hop.calls_via (k := 1) one fun | .inl _ | .inr _ => Hop.calls_one _
  · exact lawCalls_map _ (Hop.calls_call _ (by simp [b]))
  · exact lawCalls_map _ (Hop.calls_call _ (by simp [b]))
omit H
theorem _root_.Vrf.Symmetric.written : Written := fun _ _ _ _ _ _ S _ _ _ _ _ H hE hE' =>
  ⟨fun _ _ _ ⟨π⟩ hv hT => H.anyKey hE hE' π hv hT, fun _ => H.correct, fun U μ A =>
    ⟨congrArg₂ (· - ·) (Faithful.tests (S := S) U H μ true A) (Faithful.tests (S := S) U H μ false A),
      fun _ => Faithful.calls (S := S) U H (fun _ _ _ => rfl) (fun _ => rfl) A,
      fun _ _ => Faithful.calls (S := S) U H (fun _ _ => id) (fun _ => rfl) A⟩⟩
theorem Undoes.bind {β} {p : Prog Q R α} {f : α → Prog Q R β} (h : C.Undoes back p) (h' : ∀ a, C.Undoes back (f a)) :
    C.Undoes back (p >>= f) := by
  rw [Undoes, via_bind, via_bind, h, left, left, via_bind]; exact bind_congr h'
theorem Undoes.via (p : Prog G RG α) {r : (x : G) → Prog Q R (RG x)} (h : ∀ x, C.Undoes back (r x)) : C.Undoes back (p.via r) := by
  rw [Undoes, left, via_via, via_via, via_via]
  exact congrArg (Prog.via · p) (funext fun x => (via_via ..).symm.trans (h x))
theorem low_bind {J β : Type} {RJ : J → Type} {S : Scheme (Q ⊕ J) (Two R RJ)} {C : Writing S R'} {back} {p : Prog Q R α} {f : α → Prog Q R β}
    (h : C.Undoes (V := V) back (left p)) (h' : ∀ a, C.Undoes back (left (f a))) : C.Undoes back (left (p >>= f)) := by
  rw [left, via_bind]; exact h.bind h'
theorem low_map {J β : Type} {RJ : J → Type} {S : Scheme (Q ⊕ J) (Two R RJ)} {C : Writing S R'} {back} {p : Prog Q R α} (f : α → β)
    (h : C.Undoes (V := V) back (left p)) : C.Undoes back (left (f <$> p)) := low_bind h fun _ => rfl
theorem low_sample {J : Type} {RJ : J → Type} {S : Scheme (Q ⊕ J) (Two R RJ)} {C : Writing S R'} {back} (d : PMF α) :
    C.Undoes (V := V) back (left (sample d : Prog Q R α)) := rfl
end Vrf.Symmetric.Writing
namespace Vrf.Symmetric.Frame
open Classical Vrf.Core Vole Writing
open Common hiding beside right
variable {Q' G Z Z' W P K Y : Type} {R' : Q' → Type} {RG : G → Type} {V : Z → Type} {V' : Z' → Type} (F : Frame RG V W K)
  {rel : F.St → W → Prop} (Γ : Nizk.System rel V P K) (C : Writing (F.scheme Γ Y) R') (back : (y : Q') → Prog _ (Two _ V') (R' y))
/-- The layer is undone on the parts of a frame. -/
structure Parts : Prop where
  (side : ∀ (α : Type) (p : Prog G RG α), C.Undoes back (left (left p))) (read : ∀ pk, C.Undoes back (left (F.read pk)))
  (proves : ∀ s w, C.Undoes back (left (Nizk.own (Γ.prove s w)))) (checks : ∀ s π, C.Undoes back (left (Nizk.own (Γ.verify s π))))
  (out : ∀ z, C.Undoes back (call (.inr z)))
variable {Γ} in
theorem noDraw_hashed (hv : ∀ s π, NoDraw (Γ.verify s π)) (pk x π) : NoDraw ((F.scheme Γ Y).verify pk x π) :=
  noDraw_bind (noDraw_left (F.noDraw_verify hv pk x π)) fun | none => trivial | some _ => fun _ => trivial
variable {F Γ C back} (H : Parts F Γ C back)
include H
theorem Parts.stmt (pk x y) : C.Undoes back (left (F.stmt pk x y)) :=
  low_bind (H.read _) fun _ => low_bind (H.side _ _) fun _ => low_bind (H.side _ _) fun _ => rfl
theorem Parts.outer (j) {v} (h : C.Undoes back (left v)) : C.Undoes back (outer Y (pure j) v) :=
  h.bind fun | none => rfl | some y => (H.out (j, y)).bind fun _ => rfl
theorem Parts.eval (pk k x) : C.Undoes back ((F.scheme Γ Y).eval pk k x) := H.outer _ (low_bind (H.side _ _) fun _ => rfl)
theorem Parts.prove (pk k x a) : C.Undoes back ((F.scheme Γ Y).prove pk k x a) := low_bind (H.side _ _) fun _ =>
  low_bind (H.stmt ..) fun _ => low_bind (H.side _ _) fun _ => low_bind (H.proves ..) fun _ => rfl
theorem Parts.verify (pk x π) : C.Undoes back ((F.scheme Γ Y).verify pk x π) :=
  H.outer _ (low_bind (H.stmt ..) fun _ => low_bind (H.checks ..) fun _ => rfl)
theorem Parts.truth (pk x) : C.Undoes back ((F.truth.hashed Y).at' pk x) :=
  H.outer _ (low_bind (H.read _) fun _ => low_bind (H.side _ _) fun _ => rfl)
theorem Parts.faithful {E E' ρ} (law : Via E' (beside E (.random ρ)) back) (one : ∀ y, Law.Plain (fun _ => true) (back y) 1)
    (plain : ∀ z, NoDraw (C.layer z)) (keygen : C.Undoes back (left F.keygen)) (key : ∀ pk, C.key (C.put pk) = pk)
    (put : ∀ pk, C.put (C.key pk) = pk) (str : C.str.Injective) (decode : ∀ π, C.decode (C.encode π) = some π) : C.Faithful back E E' ρ :=
  ⟨law, one, plain, keygen, H.eval, H.prove, H.verify, key, put, str, decode⟩
theorem Parts.anyKey {E E' ρ} (f : C.Faithful back E E' ρ) (hE : Quantum.Tabled E Qrom.all) (hE' : Quantum.Tabled E' Qrom.all)
    (π : F.Val × P) (hv : ∀ s π, NoDraw (Γ.verify s π)) {μ b} (A : AnyKey (F.scheme Γ Y).toVerifier E (F.truth.hashed Y) μ b) :
    AnyKey C.scheme.toVerifier E' (C.truth (F.truth.hashed Y)) (μ.map C.str) b := f.anyKey hE hE' π (F.noDraw_hashed hv) H.truth A
end Vrf.Symmetric.Frame
