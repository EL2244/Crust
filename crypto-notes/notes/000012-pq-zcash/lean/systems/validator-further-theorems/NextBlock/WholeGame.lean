import Authority.AuthorityProofs.Calls
import Acceptance.Main
/-! V on ALL of G. t is any tree that runs V (Reals gives one); more appends its real asks to the program, and Bounds holds of that world.
n is a premise, and prices are those of more; nothing on Grab, Thaws, Hidden. -/
open Classical
set_option linter.deprecated false
namespace ByteValidator
variable {U : ℕ} {α β : Type} {W : Warden}
def Pg.then (f : α → Pg U β) : Pg U α → Pg U β | .out o => f o | .ask p k => .ask p fun a => (k a).then f | .press q k => .press q fun y => (k y).then f
def Pg.len (G : Pt → Ans) : Pg U α → ℕ | .ask p k => (k (G p)).len G + 1 | _ => 0
def Q.pad (o : β) : Q α → Pg U β
  | .done _ => .out o
  | .ask p _ k => let e := fun a : Ans => (k fun j => if j < blocks p then a j else ⟨zero 64, rfl⟩).pad o; if blocks p = 0 then e fun _ => ⟨zero 64, rfl⟩ else .ask p e
def World.more (X : World W U) (t : Cfg → W.Files → Coin → List Str → Q (Option Report)) (n : ℕ) : World W U := ⟨X.Z.then fun z => .out ⟨z.1, fun Y =>
  (z.2 Y).then fun y => .out (y.1, y.2.1, fun r => (y.2.2 r).then fun o => (t y.1 y.2.1 r o.1).pad o)⟩, X.T + n, X.N⟩
/-- G is one uniform function, programs make whole calls, V sees all of G and asks n times at most: any loss E (as Broken, Thf) is no likelier than in more. -/
def OnAll (W : Warden) : Prop := ∀ U (X : World W U) t n (E : Cfg → Claims → Chain → (Str → Str → Prop) → Prop), (∀ c f r bs g, W.run c f r g bs = ((t c f r bs).run g).join) →
  (X.Z.Calls fun z => ∀ Y, (z.2 Y).Calls fun y => ∀ r, (y.2.2 r).Calls fun _ => True) → (∀ M, X.Z.Tries M → (X.more t n).Z.Tries M) ∧
  let C := fun T (P : Play W.1 U) (ω : Tape T) Y m => ∃ u, Y = P.Y u ∧ ∀ n, P.Marks ω n → n.u ≠ u ∨ n.m ≠ m
  mean (fun Φ : Wd 128 → Wd 64 => let G : Pt → Ans := fun p j => Φ ⟨(call p j ++ zero 128).take 128, by simp [zero]⟩; X.pr 0 fun P _ => ∃ o,
    (P.t.go (.ofFn (P.on Φ : Tape X.T)) fun _ => none) = .done o ∧ W.run o.c o.files P.r (some ∘ G) o.bs ≠ none ∧ ((t o.c o.files P.r o.bs).pad () : Pg 0 _).len G ≤ n ∧
    ∀ ch ∈ parse o.c o.bs, o.N.Fits ∧ E o.c o.N ch (C X.T P (P.on Φ))) ≤ (X.more t n).pr 0 fun P ω => P.Lost ω fun c N ch => E c N ch (C _ P ω)

/-! Proof. -/
open TapeTheorems FinderCalls
theorem play_then {γ : Type} {D : Req U → (List Str → Q γ) → Q γ} {f : α → Pg U β} {e} : ∀ B : Pg U α, (B.then f).play D e = B.play D fun a => (f a).play D e
  | .out _ => rfl
  | .ask _ k => congrArg _ (funext fun a => play_then (k a))
  | .press _ k => congrArg _ (funext fun a => play_then (k a))
theorem tries_then {f : α → β} : ∀ (B : Pg 0 α) M, B.Tries M → (B.then fun a => .out (f a)).Tries M
  | .out _, _, _ => trivial
  | .ask _ k, _, ⟨M, x, y⟩ => ⟨M, x, fun a => tries_then (k a) M (y a)⟩
  | .press q _, _, _ => q.u.elim0
variable {γ : Type} {D : Req U → (List Str → Q γ) → Q γ} {o : β} {e : β → γ} {G : Pt → Ans}
theorem lo_pad : ∀ t : Q α, Lo ((t.pad o).play D fun b => .done (e b))
  | .done _ => trivial
  | .ask p _ k => by
    rw [Q.pad]; split
    exacts [lo_pad _, ⟨rfl, fun a a' u => congrArg (fun y => ((k y).pad o).play D _) (funext fun j => by split; exacts [u j (.inl ‹_›), rfl]), fun _ => lo_pad _⟩]
theorem pad_eq : ∀ t : Q α, ((t.pad o).play D fun b => .done (e b)) = (t.pad () : Pg 0 _).play (·.u.elim0) fun _ => .done (e o)
  | .done _ => rfl
  | .ask p _ k => by
    rw [Q.pad, Q.pad]; split
    exacts [pad_eq _, congrArg _ (funext fun _ => pad_eq _)]
noncomputable abbrev it (G : Pt → Ans) (s : Ms γ) : Ms γ := s.step (G s.t.hd.1)
def reaL (g : Log) : Log := fun p => (if blocks p = 0 then some fun _ => ⟨zero 64, rfl⟩ else g p).map fun a j => if j < blocks p then a j else ⟨zero 64, rfl⟩
theorem it_le : ∀ n (s : Ms γ), s.g.Le ((it G)^[n] s).g
  | 0, _ => .refl _
  | n + 1, s => (step_g s _ ▸ Log.le_put _ _ _ :).trans (it_le n _)
theorem it_done {x : γ} {ms} : ∀ n g, let s := (it G)^[n] ⟨.done x, g, ms⟩; s.t = .done x ∧ s.ms = ms
  | 0, _ => ⟨rfl, rfl⟩
  | n + 1, _ => (it_done n _).imp_right (·.trans (List.append_nil _))
theorem it_sub {s : Ms γ} (h : s.g.Le (some ∘ G)) : (s.g s.t.hd.1).getD (G s.t.hd.1) = G s.t.hd.1 ∧ (it G s).g.Le (some ∘ G) := by
  have a : (s.g s.t.hd.1).getD (G s.t.hd.1) = G s.t.hd.1 := by cases u : s.g _; exacts [rfl, (Option.some.inj (h _ _ u)).symm]
  refine ⟨a, fun p y x => ?_⟩
  simp only [Ms.step, a] at x
  split at x
  exacts [by subst p; exact x, h p y x]
theorem it_bind (f : γ → Q γ) {x} : ∀ T (t : Q γ) g ms, g.Le (some ∘ G) → ((it G)^[T] ⟨t, g, ms⟩).t = .done x →
    ∃ n ≤ T, ∃ h : Log, h.Le (some ∘ G) ∧ (it G)^[n] ⟨t.bind f, g, ms⟩ = ⟨f x, h, ((it G)^[T] ⟨t, g, ms⟩).ms⟩
  | T, .done _, g, _, l, u => by cases (it_done T g).1.symm.trans u; exact ⟨0, T.zero_le, g, l, by rw [(it_done T g).2]; rfl⟩
  | 0, .ask .., _, _, _, u => nomatch u
  | T + 1, .ask p m k, g, ms, l, u => let ⟨n, a, b⟩ := it_bind f T _ _ _ (it_sub (s := ⟨.ask p m k, g, ms⟩) l).2 u; ⟨n + 1, Nat.succ_le_succ a, b⟩
theorem it_pad {x : γ} {ms} : ∀ (t : Q α) n (g : Log), g.Le (some ∘ G) → (t.pad () : Pg 0 _).len G ≤ n →
    let s := (it G)^[n] ⟨(t.pad () : Pg 0 _).play (·.u.elim0) fun _ => .done x, g, ms⟩; (s.t = .done x ∧ s.ms = ms) ∧ t.run (reaL s.g) = t.run (reaL (some ∘ G))
  | .done _, n, g, _, _ => ⟨it_done n g, rfl⟩
  | .ask p _ k, n, g, l, u => by
    rw [Q.pad] at u ⊢
    by_cases z : blocks p = 0
    · simp only [if_pos z, Q.run, reaL, Option.map_some, Option.bind_some] at u ⊢
      exact it_pad _ n g l u
    rw [if_neg z] at u ⊢
    obtain _ | n := n
    · cases u
    intro s
    obtain ⟨a, b⟩ := it_sub (s := ⟨.ask p none fun _ => .done x, g, ms⟩) l
    have y := it_pad (x := x) (ms := ms) _ n _ b (Nat.le_of_succ_le_succ u)
    have c := it_le (G := G) n ⟨((k fun j => if j < blocks p then G p j else ⟨zero 64, rfl⟩).pad () : Pg 0 _).play (·.u.elim0) fun _ => .done x,
      (it G ⟨.ask p none fun _ => .done x, g, ms⟩).g, ms⟩ p (G p) ((if_pos rfl).trans (congrArg some a))
    have w := congrArg₂ (fun (y : Ans) m => (it G)^[n] ⟨((k fun j => if j < blocks p then y j else ⟨zero 64, rfl⟩).pad () : Pg 0 _).play (·.u.elim0) fun _ => .done x,
      (it G ⟨.ask p none fun _ => .done x, g, ms⟩).g, m⟩) (show (g p).getD (G p) = G p from a) (List.append_nil ms)
    rw [show s = _ from w]
    refine ⟨y.1, ?_⟩
    rw [Q.run, Q.run, reaL, reaL, if_neg z, if_neg z, c]
    exact y.2
attribute [local irreducible] press parse blocks in
theorem onAll_of (h : Joined W) : OnAll W := fun U X t n E ht hc => by
  have ⟨ap, _, re, _⟩ := h
  refine ⟨tries_then _, ?_⟩
  intro C
  let f := fun r (o : Out W.1) => ((t o.c o.files r o.bs).pad () : Pg 0 _).play (·.u.elim0) fun _ => Q.done o
  have e : ∀ r k σ, ((X.more t n).play 0 r k σ).t = (X.play 0 r k σ).t.bind (f r) := fun r k σ => by
    have b := fun h β => @Pg.play_bind _ _ _ β (World.dv 0 W k σ h) (World.dv 0 W k σ h) (f r) fun _ _ => press_bind ..
    simp only [World.play, World.all, World.rest, World.more, Q.bind, play_then, Pg.play, b, Pg.play_bind (P' := (·.u.elim0)) (f := f r) fun q : Req 0 => q.u.elim0]
    exact congrArg _ (funext fun _ => congrArg (Pg.play _ · _) (funext fun _ => congrArg (Pg.play _ · _) (funext fun _ => congrArg (Pg.play _ · _) (funext fun _ => pad_eq _))))
  have lo : ∀ r k σ, Lo ((X.more t n).play 0 r k σ).t := fun r k σ => ⟨rfl, fun _ _ _ => rfl, fun _ => by
    simp only [World.rest, World.more, play_then, Pg.play]
    exact lo_play (·.u.elim0) (fun _ x => lo_play (fun _ _ => lo_press) (fun _ y => lo_play (fun _ _ => lo_press) (fun _ _ => lo_pad _) _ (y r)) _ (x _)) _ hc⟩
  have mk : ∀ c fl r bs g, W.run c fl r g bs = ((t c fl r bs).run (reaL g)).join := fun c fl r bs g => ((re c fl r bs).2 _ _ fun p j l => by
    rw [reaL, if_neg (by omega), Option.map_map]; exact congrArg (Option.map · _) (funext fun _ => (if_pos l).symm)).trans (ht ..)
  rw [mean_eq _ inferInstance]
  simp only [World.pr_eq]
  refine (Law.E_comm ..).trans_le (Law.E_mono _ fun r => (Law.E_comm ..).trans_le (Law.E_mono _ fun k => (Law.E_comm ..).trans_le (Law.E_mono _ fun σ => ?_)))
  refine le_of_le_of_eq (Law.E_mono _ fun Φ => Law.E_le _ fun _ => ind_mono ?_) (play_law _ ap (lo r k σ) (E := fun ω => Play.Lost _ ω fun c N ch => E c N ch (C _ _ ω))
    (E' := fun s => ∃ o R, (s.t.out = some o ∧ W.run o.c o.files r s.g o.bs = some R) ∧ ∀ ch ∈ parse o.c o.bs, o.N.Fits ∧ E o.c o.N ch fun Y m =>
      ∃ u, Y = World.Yn 0 k u ∧ ∀ n, (∃ p, (p, n) ∈ s.ms) → n.u ≠ u ∨ n.m ≠ m)
    (fun ω => by simp only [C, Play.Lost, Play.ends_iff, Play.marks_iff, Play.ofFn_eff, Play.st_eff]; rfl)
    fun s s' x => by simp only [fun c fl bs => (re c fl r bs).2 s.g s'.g fun p j l => x.2.2.2 p j (.inl l), x.2.1, x.2.2.1]).symm
  rintro ⟨o, a, b, d, u⟩
  have st : ∀ (P : Play W.1 U) T, P.st (.ofFn (P.on Φ : Tape T)) = (it (tot Φ))^[T] P.t.init := fun P T => by rw [(on_eq P Φ T).1]; exact (on_eq P Φ T).2
  obtain ⟨j, l, g, x, y⟩ := it_bind (f r) _ _ (fun _ => none) [] (fun _ _ x => nomatch x) ((congrArg Ms.t (st _ _)).symm.trans ((go_step _ _).symm.trans a))
  have z := it_pad (x := o) (ms := ((X.play 0 r k σ).st (.ofFn ((X.play 0 r k σ).on Φ : Tape X.T))).ms) _ (X.T + n - j) g x (d.trans (by omega))
  rw [show Ms.mk _ g _ = (it (tot Φ))^[j] ((X.more t n).play 0 r k σ).t.init by rw [e, st]; exact y.symm, ← Function.iterate_add_apply, Nat.sub_add_cancel (by omega), ← st] at z
  obtain ⟨R, b⟩ := Option.ne_none_iff_exists'.1 b
  refine ⟨o, R, ⟨(go_step _ _).trans z.1.1, ?_⟩, ?_⟩
  · rw [Play.G_st _ _ _ le_rfl, Play.take_all]
    exact (mk ..).trans ((congrArg _ z.2).trans ((mk ..).symm.trans b))
  · simp only [C, Play.marks_iff] at u ⊢
    exact z.1.2.symm ▸ u
/-- The two losses of Bounds are instances; a tree exists. -/
example {V T} (P : Play V U) (ω : Tape T) : let C := fun Y m => ∃ u, Y = P.Y u ∧ ∀ n, P.Marks ω n → n.u ≠ u ∨ n.m ≠ m
    P.Thf ω = P.Lost ω (fun c N ch => N.Thf c ch C) ∧ P.Broken ω = P.Lost ω fun c N ch => ch.Sup c N.notes ∨ ch.Dbl c N.notes ∨ N.Dev c ch := ⟨rfl, rfl⟩
example (h : Joined W) : ∃ t : Cfg → W.Files → Coin → List Str → Q (Option Report), ∀ c f r bs g, W.run c f r g bs = ((t c f r bs).run g).join :=
  ⟨_, fun c f r bs => (h.2.2.1 c f r bs).1.choose_spec⟩
theorem onAll : OnAll theZ := onAll_of joined
end ByteValidator
#print axioms ByteValidator.onAll
