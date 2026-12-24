import NextBlock.NextBlockStatement
import NextBlock.Proofs.HostileLog
import Validator.ValidatorProofs.Seals
/-! From sure trees and a rare event to Thaws, for any validator and host. -/
open Classical
set_option linter.deprecated false
namespace ByteValidator
open TapeTheorems _root_.ByteValidator.Core Q
variable {α β : Type} {B : Log → Prop}
theorem Q.Bare.bind {f : α → Q β} (u : ∀ a, (f a).Bare) : ∀ {t : Q α}, t.Bare → (t.bind f).Bare
  | .done a, _ => u a
  | .ask .., h => h.imp_right fun x a => bind u (x a)
theorem go_done (x : α) : ∀ l g, (Q.done x).go l g = .done x
  | [], _ | _ :: _, _ => rfl
theorem go_bind {f : α → Q β} {y} : ∀ (t : Q α) l g, (t.bind f).go l g = .done y → ∃ x l' g', t.go l g = .done x ∧ (f x).go l' g' = .done y
  | .done x, l, g, h => ⟨x, l, g, go_done x l g, h⟩
  | .ask .., [], _, h => nomatch h
  | .ask _ _ k, _ :: l, _, h => go_bind (k _) l _ h
theorem play_bare {e : α → Q β} (h : ∀ a, (e a).Bare) : ∀ Z : Pg 0 α, (Z.play (·.u.elim0) e).Bare
  | .out a => h a
  | .ask _ k => ⟨rfl, fun a => play_bare h (k a)⟩
  | .press q _ => q.u.elim0
theorem bare_ms : ∀ (l : List Ans) {t : Q α} g, t.Bare → (l.foldl Ms.step ⟨t, g, []⟩).ms = []
  | [], _, _, _ => rfl
  | _ :: l, .done _, _, h => bare_ms l _ h
  | _ :: l, .ask .., _, ⟨rfl, h⟩ => bare_ms l _ (h _)
theorem no_marks {f : α → Q β} {x} (u : (f x).Bare) : ∀ (t : Q α) T (l : List Ans) g, t.Bare → t.go (l.take T) g = .done x → (l.foldl Ms.step ⟨t.bind f, g, []⟩).ms = []
  | .done _, _, l, g, _, h => by rw [go_done] at h; cases h; exact bare_ms l g u
  | .ask .., 0, _, _, _, h | .ask .., _ + 1, [], _, _, h => nomatch h
  | .ask .., T + 1, _ :: l, _, ⟨rfl, b⟩, h => no_marks u _ T l _ (b _) h
theorem play_done {e : α → Q β} (Z : Pg 0 α) : Z.play (·.u.elim0) e = (Z.play (·.u.elim0) .done).bind e := (Pg.play_bind (fun q => q.u.elim0) .done Z).symm
theorem nmf_of {S : Str → Prop} : Pair (·.take 60) S → Pair nmf S := .imp fun _ => .imp fun _ => .imp_right (.imp_right (.imp_right fun e => by
  have := congrArg (List.take 32) e
  simp only [List.take_take, Nat.reduceLeDiff, inf_of_le_left] at this
  rw [nmf, nmf, this]))
theorem press_map {D hm L} (f : α → Q β) (e : List (List Str) → Q α) : ∀ (l : List (Req 1 × Wd 32 × Wd 32)) l0,
    (l.foldr (fun (q, z, tn) e l => press D 0 hm z tn (vk z) L q fun y => e (l ++ [y])) e l0).bind f =
      l.foldr (fun (q, z, tn) e l => press D 0 hm z tn (vk z) L q fun y => e (l ++ [y])) (fun y => (e y).bind f) l0
  | [], _ => rfl
  | _ :: l, _ => by simp only [List.foldr_cons, press_bind, press_map f e l]
variable {W : Warden} (Y : Host W)
/-- Host and devices. -/
def Host.all (L : Luck) (c : Cfg) (fl : W.Files) (o : Tip) : Q Str := (Y.pay c fl (o.g.lookup ·) o.bs o.w).bind fun x => (x.2.zip o.k).foldr
  (fun (q, z, tn) e l => press (W.dev (W.hm fl)) 0 (W.hm fl) z tn (vk z) L q fun y => e (l ++ [y])) (Y.close x.1) []
theorem lookup_le {l : List (Pt × Ans)} {g : Log} (h : ∀ y ∈ l, g y.1 = y.2) : Log.Le (l.lookup ·) g := fun p a e => by
  obtain ⟨_, _, m, -⟩ := List.lookup_eq_some_iff.1 e
  exact h (p, a) (m ▸ List.mem_append_right _ (.head _))
theorem Pr_two {Ω Ω' : Type} [Fintype Ω] [Fintype Ω'] [Nonempty Ω] [Nonempty Ω'] (E : Ω × Ω' → Prop) : Pr E = (U Ω).E fun a => (U Ω').P fun b => E (a, b) :=
  (mean_eq _ inferInstance _).trans (E_pair _)
attribute [local irreducible] Play.G List.ofFn in
theorem lives_gen (ra : Rare B fun T => (T + 1) / 2 ^ 200) (mB : ∀ g h, g.Le h → B g → B h) (Full : Cfg → W.Files → Prop)
    (few : ∀ c f, Pr (fun r => ((∃ t e, e ∈ Y.lim c f r t) ∧ ∃ g bs, W.run c f r g bs ≠ none) ∧ ¬ Full c f) ≤ 1 / 2 ^ 113)
    (mute : ∀ L c f (o : Tip), o.w = none → (Y.all L c f o).Bare)
    (core : ∀ L c f r (o : Tip) ch e g ms, Full c f → ch ∈ parse c o.bs → W.run c f r (o.g.lookup ·) o.bs ≠ none → e ∈ Y.lim c f r (c.br ch.len) →
      (ch.len < 2 ^ 25 ∧ ∀ w ∈ o.w, w.Guard c ch (o.k.map (·.1)) e) → (∀ w ∈ o.w, ¬ Pair nmf fun s => ch.Pub c (w.ins.map (·.1)) s ∨ w.Tried c ch s) →
      (Y.all L c f o).Sure B (fun b h _ => ∀ k, h.Le k → Log.Le (o.g.lookup ·) k → ∃ R ∈ W.run c f r k (o.bs ++ [b]), ∃ ch' ∈ parse c (o.bs ++ [b]), ∀ w ∈ o.w, w.Paid c ch ch')
        (2 ^ 47) g ms) : Thaws W Y := fun Z L T => by
  intro S
  have n : T + 2 ^ 47 ≤ S := le_rfl
  intro t P p
  refine (Pr_or (A := fun x : Coin × Tape S => B ((P x.1).G x.2 S) ∨ ∃ z, ((Z.play (·.u.elim0) .done).go ((List.ofFn x.2).take T) fun _ => none) = .done z ∧
    ((∃ t e, e ∈ Y.lim z.1 z.2.1 x.1 t) ∧ ∃ g bs, W.run z.1 z.2.1 x.1 g bs ≠ none) ∧ ¬ Full z.1 z.2.1) ?_).trans (add_le_add ((Pr_or fun _ => id).trans (add_le_add ?_ ?_)) le_rfl)
  · rintro ⟨r, ω⟩ ⟨c, f, o, e1, ch, e2, e3, e4, ⟨e, e5, e6⟩, e7⟩
    by_cases F : Full c f
    swap
    · obtain ⟨⟨c', f', D⟩, l, g, a, b⟩ := go_bind _ _ _ ((congrArg (Q.go _ · _) (play_done Z)).symm.trans e1)
      obtain ⟨_, _, _, -, d⟩ := go_bind _ _ _ ((congrArg (Q.go _ · _) (play_done (D r))).symm.trans b)
      rw [go_done] at d; cases d
      exact .inl (.inr ⟨_, a, ⟨⟨_, e, e5⟩, _, _, e4⟩, F⟩)
    refine by_contra fun no => no ?_
    have q : ∀ w ∈ o.w, ¬ Pair nmf fun s => ch.Pub c (w.ins.map (·.1)) s ∨ w.Tried c ch s := fun w m q =>
      no (.inr ⟨c, f, o, e1, ch, e2, w, m, Pair.mono (fun _ => .imp_right .inr) q⟩)
    have go := fun g ms => (core L c f r o ch e g ms F e2 e4 e5 e6 q).bind (n' := 0) (f := fun b => .done (⟨c, f, o.bs ++ [b], ⟨[], [], [], []⟩⟩ : Out W.1)) fun z h _ _ _ v =>
      .here (Φ := fun (y : Out W.1) h _ => ∀ k, h.Le k → Log.Le (o.g.lookup ·) k → ∃ R ∈ W.run y.c y.files r k y.bs, ∃ ch' ∈ parse c y.bs, ∀ w ∈ o.w, w.Paid c ch ch') v
    have mu := fun h => Bare.bind (f := fun b => .done (⟨c, f, o.bs ++ [b], ⟨[], [], [], []⟩⟩ : Out W.1)) (fun _ => trivial) (mute L c f o h)
    simp only [Host.all, Q.bind_assoc, press_map] at go mu
    rcases play_sure mB (r := r) (f := fun (c, fl, o) => (Y.pay c fl (o.g.lookup ·) o.bs o.w).bind fun x => (x.2.zip o.k).foldr
      (fun (q, z, tn) e l => press (W.dev (W.hm fl)) 0 (W.hm fl) z tn (vk z) L q fun y => e (l ++ [y]))
      (fun l => (Y.close x.1 l).bind fun b => .done ⟨c, fl, o.bs ++ [b], ⟨[], [], [], []⟩⟩) []) (x := (c, f, o)) go n ω e1 with x | x | ⟨y, h, x1, x2, x3⟩
    · exact .inl (.inl x)
    · cases h : o.w with
      | some w => exact .inr ⟨c, f, o, e1, ch, e2, w, h, (nmf_of x).mono fun _ m => .inr (.inl m)⟩
      | none =>
        obtain ⟨_, _, ⟨_, m, -⟩, -⟩ := x
        obtain ⟨_, m⟩ := ((P r).marks_iff ω _).1 m
        have : ((P r).st (.ofFn ω)).ms = [] := no_marks (x := (c, f, o)) (mu h) _ T _ _
          (play_bare (fun _ => play_bare (fun _ => by exact trivial) _) Z) e1
        exact nomatch this ▸ m
    · obtain ⟨R, k, m⟩ := x2 _ x3 (lookup_le e3)
      exact (e7 ⟨y, R, ⟨x1, k⟩, m⟩).elim
  · exact ra.play P S
  · rw [Pr_two]
    refine (Law.E_comm _ _ _).trans_le (Law.E_le _ fun ω => ?_)
    by_cases h : ∃ z, ((Z.play (·.u.elim0) .done).go ((List.ofFn ω).take T) fun _ => none) = .done z
    · obtain ⟨z, h⟩ := h
      exact (Law.P_mono _ fun r ⟨_, a, b⟩ => by cases h.symm.trans a; exact b).trans ((mean_eq _ _ _).symm.trans_le (few z.1 z.2.1))
    · exact ((Law.P_mono _ fun r ⟨z, a, _⟩ => h ⟨z, a⟩).trans (Law.P_false _).le).trans (by positivity)
end ByteValidator
#print axioms ByteValidator.lives_gen
