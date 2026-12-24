import Hiding.Proofs.HidesJoin
import NextBlock.Proofs.SureTrees
import Acceptance.AcceptanceProofs.TreeMachine
/-! The game side of Seals. -/
open Finset Classical
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator
open TapeTheorems _root_.ByteValidator.Core CallFormat MarkedBlocks
variable {α β : Type}
theorem step_le : ∀ (l : List Ans) (s : Ms α), Le s.g (l.foldl Ms.step s).g
  | [], _ => fun _ _ => id
  | a :: l, s => fun _ _ e => step_le l (s.step a) _ _ (s.le _ _ _ e)
theorem Pg.sure {D} {Φ : α → Log → Prop} {f : α → β} : ∀ {t : Pg 0 α} {n g} ms (l : List Ans), (t.play (·.u.elim0) .done).Sure D (fun x h _ => Φ x h) n g [] → n ≤ l.length →
    let s := l.foldl Ms.step ⟨t.play (·.u.elim0) fun x => .done (f x), g, ms⟩; ∃ h, Le h s.g ∧ (D h ∨ ∃ x, s.t = .done (f x) ∧ Φ x h)
  | .out x, _, g, _, l, h, _ => ⟨g, step_le l ⟨_, g, _⟩, h.imp (·.resolve_left nofun) (⟨x, (go_step l _).symm.trans (by cases l <;> rfl), ·⟩)⟩
  | .ask .., 0, g, _, l, h, _ | .ask .., _ + 1, g, _, l, .inl h, _ => ⟨g, step_le l ⟨_, g, _⟩, .inl (h.resolve_left nofun)⟩
  | .ask p k, _ + 1, g, ms, a :: l, .inr h, u => Pg.sure _ l (step_g ⟨(Pg.ask p k).play (·.u.elim0) fun x => Q.done (f x), g, ms⟩ a ▸ h a :) (Nat.le_of_succ_le_succ u)
  | .press q _, _, _, _, _, _, _ => q.u.elim0
theorem Le.run {g h : Log} (l : Le g h) {x : α} : ∀ {t : Q α}, t.run g = some x → t.run h = some x
  | .done _, e => e
  | .ask .., e => let ⟨a, u, v⟩ := Option.bind_eq_some_iff.1 e; Option.bind_eq_some_iff.2 ⟨a, l _ a u, l.run v⟩
theorem go_run (f : β → Q α) {y} : ∀ (t : Q β) (l : List Ans) g ms, t.go l g = .done y → t.run (l.foldl Ms.step ⟨t.bind f, g, ms⟩).g = some y
  | .done _, l, _, _, e => by cases l <;> cases e <;> rfl
  | .ask .., [], _, _, e => nomatch e
  | .ask p n k, a :: l, g, ms, e => Option.bind_eq_some_iff.2 ⟨_, step_le l (Ms.step ⟨(Q.ask p n k).bind f, g, ms⟩ a) _ _ (if_pos rfl), go_run f (k _) l _ _ e⟩
theorem part_run : ∀ (t : Q β) g ms (l : List Ans), ∃ x, ∀ f : β → Q α, t.run (l.foldl goZ ⟨t.bind f, g, ms⟩).g = x
  | .done b, _, _, _ => ⟨some b, fun _ => rfl⟩
  | .ask p n k, g, _, [] => ⟨(Q.ask p n k).run g, fun _ => rfl⟩
  | .ask p n k, g, ms, a :: l => let s := goZ ⟨.ask p n k, g, ms⟩ a; (part_run (k ((g p).getD (mix (n.bind fun m => if cZ p m a then m.put else none) a))) s.g s.ms l).imp fun _ h f =>
    (congrArg (Option.bind · _) ((go_mono _ _ l (goZ ⟨(Q.ask p n k).bind f, g, ms⟩ a)).1 p _ (if_pos rfl))).trans (h f)
variable {Ω : α → Prop} {Φ : Log → List (Pt × Mark) → Pt → Mark → (Ans → Q α) → Prop}
theorem Al.bnd {Ψ : Log → Pt → Mark → Prop} {f : β → Q α} (u : ∀ g ms p m k, Ψ g p m → Φ g ms p m k) : ∀ {t : Q β} {g ms}, Al ⊤ (fun g _ p m _ => Ψ g p m) t g ms →
    (∀ b g' ms, Le g g' → t.run g' = some b → Al Ω Φ (f b) g' ms) → Al Ω Φ (t.bind f) g ms
  | .done _, _, _, _, h => h _ _ _ (fun _ _ => id) rfl
  | .ask .., _, _, x, h => ⟨fun m e => u _ _ _ _ _ (x.1 m e), fun y _ _ a b c d => Al.bnd u (x.2 y _ _ a b c d) fun _ _ _ l e =>
      h _ _ _ (fun _ _ z => l _ _ (a _ _ z)) (Option.bind_eq_some_iff.2 ⟨y, l _ _ c, e⟩)⟩
theorem Al.all {a b : Q α} (y : ∀ g ms, Al Ω Φ b g ms) : ∀ (l : List (Pg 0 Bool)) g ms, (∀ g' ms, Le g g' → (∀ t ∈ l, (t.play (·.u.elim0) .done).run g' = some true) → Al Ω Φ a g' ms) →
    Al Ω Φ (allQ l a b) g ms
  | [], _, _, h => h _ _ (fun _ _ => id) nofun
  | t :: l, g, ms, h => (congrArg (Al Ω Φ · g ms) (Pg.play_bind (P := (·.u.elim0)) (fun q => q.u.elim0) .done t)).mp (Al.bnd (Ψ := ⊥) (fun _ _ _ _ _ => False.elim)
      (Al.play (fun q => q.u.elim0) (fun _ _ _ => by trivial) _ _ _) fun
      | true, _, _, u, e => Al.all y l _ _ fun _ _ v w => h _ _ (fun _ _ z => v _ _ (u _ _ z)) (List.forall_mem_cons.2 ⟨v.run e, w⟩)
      | false, _, _, _, _ => y _ _)
theorem Al.both {P : Mark → Prop} {Ψ : Log → Pt → Mark → Prop} : ∀ {t : Q α} {g ms}, Al Ω (fun g _ p m _ => Ψ g p m) t g ms → All P t → Al Ω (fun g _ p m _ => Ψ g p m ∧ P m) t g ms
  | .done _, _, _, x, _ => x
  | .ask .., _, _, x, y => ⟨fun m e => ⟨x.1 m e, y.1 m e⟩, fun z _ _ a b c d => (x.2 z _ _ a b c d).both (y.2 z)⟩
theorem all_bind (f : β → Q α) (a b l) : (allQ l a b).bind f = allQ l (a.bind f) (b.bind f) :=
  all_rel (R := fun t t' => t.bind f = t') (fun _ _ _ h => congrArg _ (funext h)) rfl rfl l
variable {W : Warden} {B : Prover W.Files} {n : ℕ}
theorem play_low {σ} {e : β → ℕ → Q α} (u : ∀ o j, All (·.u ≠ 4) (e o j)) (Z : Hg W.Files β) : ∀ j, All (·.u ≠ 4) (Z.play B n σ e j) := by
  generalize hP : (fun t _ : Q α => All (·.u ≠ 4) t) = P
  have r : ∀ p k k', (∀ y, P (k y) (k' y)) → P (.ask p none k) (.ask p none k') := hP ▸ fun _ _ _ h => ⟨nofun, h⟩
  have c : ∀ {a ro d m m' k k'}, (∀ x ∈ m, x.u ≠ 4) → (∀ y, P (k y) (k' y)) → P (callQ a ro d m k) (callQ a ro d m' k') := hP ▸ fun h u => All.chain h u ..
  suffices ∀ j, P (Z.play B n σ e j) (Z.play B n σ e j) by subst hP; exact this
  rw [play_eq]
  exact gen_rel (R := fun _ => P) (N := fun _ _ _ => P) .rfl (fun _ => rfl) (fun _ => r) (fun _ _ _ h => ⟨h, fun _ _ => h⟩) (fun _ _ _ _ => c nofun)
    (hP ▸ fun _ _ _ _ _ _ z h => ⟨fun | _, rfl => by dsimp only; omega, fun _ => h⟩) (fun _ _ m _ m' _ _ h => Option.some.inj (m.symm.trans m') ▸
      ⟨fun _ _ _ _ => rounds_rel (fun _ _ _ _ _ _ _ _ h => c (fun | _, rfl => nofun) fun _ => h _ fun _ => rfl) h .., fun _ _ _ _ =>
        idle_rel r (three_rel (fun _ _ _ _ _ _ _ _ _ _ h => c (fun | _, rfl => nofun) fun _ => h _ rfl) h)⟩) (hP ▸ u) Z
variable (B)
def ckS (fl : W.Files) (o : Bundle) : List (Pg 0 Bool) := o.2.2.flatMap fun (x, y, z) => B.check fl x y ::
  if x.g < x.R then [B.chap fl o.2.1 x.m x.g ((y.drop 1728).take 112) (x.as, z)] else []
/-- What is owed and passes is closed, unless the log is Dead. -/
def Closes (Dead : Log → Prop) (Good : Cfg → W.Files → Coin → Prop) : Prop := ∀ b c fl r (o : Bundle) g h, Good c fl r → B.owed b c fl r g o.1 = some (o.2.1, o.2.2.map Prod.fst) →
  (∀ t ∈ ckS B fl o, (t.play (·.u.elim0) .done).run g = some true) → g.Le h → ((B.close c fl o).play (·.u.elim0) .done).Sure Dead (fun s h _ =>
    ∀ k, h.Le k → let bs := B.wrap o.1 s; parse c bs = parse c o.1 ∧ ∃ R ∈ B.lax c fl r k bs, b → R ∈ W.run c fl r k bs) (2 ^ 54 - 1) h []
variable {B}
attribute [local irreducible] Hg.play List.ofFn parse Play.eff' in
theorem seals_of {Dead Good} (cl : Closes B Dead Good) (few : ∀ c fl, Pr (¬ Good c fl ·) ≤ 1 / 2 ^ 110)
    (loc : ∀ g h : Log, (∀ p y, ¬ p[0]! < 32 → g p = some y → h p = some y) → Dead g → Dead h)
    (rare : ∀ (ask : List Ans → Pt) (T : ℕ), (U (Tape T)).P (fun ω => Dead (Core.tab ask ω T)) ≤ T / 2 ^ 128) : Seals B := fun X n b => by
  let t := fun r (σ : Fin X.R → Lot × Luck) => Q.ask [] none fun _ => X.Z.play B n ((List.ofFn σ)[·]?) (fun y => (y.2.2 r).play B n ((List.ofFn σ)[·]?) fun o _ => .done (y.1, y.2.1, o)) 0
  let o := fun (y : Cfg × W.Files × Bundle) bs => (⟨y.1, y.2.1, bs, ⟨[], [], [], [], []⟩⟩ : Out B.V)
  let P := fun r σ => (⟨r, nofun, (t r σ).bind fun y => (B.shut y.1 y.2.1 y.2.2).bind fun bs => .done (o y bs)⟩ : Play B.V 0)
  have al : ∀ r σ l, let s := (P r σ).st l; Al ⊤ (fun g _ p m k => FairZ g p m ∧ (m.u = 4 → ∃ y ∈ (t r σ).run g, (∀ t ∈ ckS B y.2.1 y.2.2, (t.play (·.u.elim0) .done).run g = some true) ∧
      k = fun _ => (B.close y.1 y.2.1 y.2.2).play (·.u.elim0) fun s => .done (o y (B.wrap y.2.2.1 s)))) s.t s.g s.ms ∧ ∀ z ∈ s.ms, s.g z.1 ≠ none ∧ FairZ s.g z.1 z.2 := fun r σ l => by
    induction l using List.reverseRecOn with
    | nil =>
      refine ⟨Al.bnd (fun _ _ _ _ _ => .imp_right fun (u : _ ≠ 4) v => (u v).elim) (Al.both ⟨nofun, fun _ _ _ _ _ _ _ => play_fair (fun _ => play_fair (fun _ _ _ _ => by trivial) _) _ _ _ _⟩
        ⟨nofun, fun _ => play_low (fun _ => play_low (fun _ _ => by trivial) _) _ _⟩) fun y g _ _ e => ?_, nofun⟩
      have k := Pg.play_bind (f := fun bs => Q.done (o y bs)) (P := (·.u.elim0)) (P' := (·.u.elim0)) (fun q => q.u.elim0) (.done ∘ B.wrap y.2.2.1) (B.close y.1 y.2.1 y.2.2)
      rw [Prover.shut, all_bind]
      exact Al.all (fun _ _ => by trivial) _ _ _ fun _ _ u v => ⟨fun | _, rfl => ⟨⟨(· rfl |>.elim), nofun⟩, fun _ => ⟨y, u.run e, v, funext fun _ => k⟩⟩,
        fun _ _ _ _ _ _ _ => (congrArg (Al _ _ · _ _) k).mpr (Al.play (fun q => q.u.elim0) (fun _ _ _ => by trivial) _ _ _)⟩
    | append_singleton l a ih =>
      rw [Play.st_snoc]
      exact ⟨ih.1.step a, ih.1.keeps (Ψ := fun g _ p m => FairZ g p m) (fun _ _ _ _ _ => And.left) (fun _ _ _ _ _ _ l _ => .mono l) ih.2 a⟩
  have av : ∀ f, X.avg B n B.shut f = (U Coin).E fun r => (U _).E fun σ => (U (Tape X.T)).E fun ω => (U _).E fun τ => f (P r σ) (t r σ) ((P r σ).eff' ω) τ := fun f =>
    (mean_pair _ _).trans ((E_pair _).trans (Law.E_congr _ fun _ => Law.E_congr _ fun _ => E_pair _))
  simp only [av, Law.E_const]
  refine (Law.E_mono _ fun r => Law.E_mono _ fun σ => (Law.P_mono (B := fun ω => Dead (Core.tab (P r σ).ask' ω X.T) ∨
    ∃ y ∈ (t r σ).run ((P r σ).fin' (.ofFn ω)).g, ¬ Good y.1 y.2.1 r) _ fun ω => ?_).trans ((Law.P_or ..).trans (add_le_add (rare _ _) le_rfl))).trans ?_
  · rintro ⟨j, c, fl, x, ⟨lt, m, e, u⟩, g1, ow, no⟩
    replace g1 : (t r σ).run ((P r σ).st (.ofFn ((P r σ).eff' ω))).g = _ := go_run _ _ _ _ _ g1
    have G := ((P r σ).G_st ((P r σ).eff' ω) _ le_rfl).trans (congrArg (fun l => ((P r σ).st l).g) (Play.take_all _))
    refine or_iff_not_imp_right.2 fun gd => ?_
    replace gd : Good c fl r := not_not.1 fun v => gd ⟨_, by rwa [← Play.st_eff', ← Play.ofFn_eff'], v⟩
    have a := (al r σ ((List.ofFn ((P r σ).eff' ω)).take j)).1
    have s : (P r σ).st (.ofFn ((P r σ).eff' ω)) = ((List.ofFn ((P r σ).eff' ω)).drop j).foldl Ms.step ((P r σ).st ((List.ofFn ((P r σ).eff' ω)).take j)) := by
      rw [Play.st, Play.st, ← List.foldl_append, List.take_append_drop]
    rw [Play.next_eq] at e
    rw [(P r σ).G_st _ j (by omega)] at ow
    rw [List.drop_eq_getElem_cons (by rw [List.length_ofFn]; omega)] at s
    generalize (P r σ).st (List.take j _) = s0, (List.ofFn ((P r σ).eff' ω))[j]'_ = a0 at a s e ow
    obtain ⟨_ | ⟨p, _, k⟩, g, ms⟩ := s0 <;> cases e
    obtain ⟨y, y1, y2, rfl⟩ := (a.1 m rfl).2 u
    cases (Le.run (s ▸ step_le _ ⟨_, g, ms⟩) y1).symm.trans g1
    obtain ⟨h, z3, z2⟩ := Pg.sure (f := fun s => o (c, fl, x) (B.wrap x.1 s)) (ms ++ [(p, m)]) ((List.ofFn ((P r σ).eff' ω)).drop (j + 1)) (cl b c fl r x g _ gd ow y2
      (Ms.le ⟨.ask p (some m) fun _ => .done (o (c, fl, x) []), g, ms⟩ a0)) (by rw [List.length_drop, List.length_ofFn]; omega)
    replace z3 : Le h ((P r σ).G ((P r σ).eff' ω) X.T) := by rw [G, s]; exact z3
    refine z2.elim (loc _ _ fun q y v w => ?_) fun ⟨_, z1, w⟩ => (no ?_).elim
    · rcases (P r σ).tab_rel' ω q X.T with ⟨-, d⟩ | ⟨i, d, f, rfl⟩
      · exact nomatch d.symm.trans (z3 _ _ w)
      rw [d, ← z3 _ _ w, f, (P r σ).eff_free' (by_contra fun c => v ?_)]
      obtain ⟨_, -, _, _, ⟨c, -⟩ | ⟨c, -⟩⟩ := Play.Fair'.set (fun l z m => ((al r σ l).2 z m).2) i.2 c <;> obtain ⟨_, _, _, _, c, -⟩ := gb_abs c (by decide +kernel) <;>
        rw [show Play.pt _ _ _ = _ from c] <;> exact (by decide : (4 : Byte) < 32)
    · obtain ⟨v, R, w1, w2⟩ := w _ z3
      exact ⟨_, R, ⟨(go_step _ (P r σ).t.init).trans ((congrArg Ms.t s).trans z1), w1⟩, w2, v⟩
  · simp only [Law.E_add, Law.E_const]
    refine add_le_add (le_add_of_nonneg_right (by positivity)) ((Law.E_comm ..).trans_le (Law.E_le _ fun σ => (Law.E_comm ..).trans_le (Law.E_le _ fun ω => ?_)))
    obtain ⟨y, h⟩ := part_run (α := Out B.V) (.ask [] none fun _ => X.Z.play B n ((List.ofFn σ)[·]?) (fun y j => .done (y, j)) 0) (fun _ => none) [] (.ofFn ω)
    replace h : ∀ r, ∀ x ∈ (t r σ).run ((P r σ).fin' (.ofFn ω)).g, ∃ b ∈ y, b.1.1 = x.1 ∧ b.1.2.1 = x.2.1 := fun r x e => by
      have k : t r σ = (Q.ask [] none fun _ => X.Z.play B n ((List.ofFn σ)[·]?) (fun y j => .done (y, j)) 0).bind fun b =>
          ((b.1.2.2 r).play B n ((List.ofFn σ)[·]?) (fun o _ => .done o) b.2).bind fun o => .done (b.1.1, b.1.2.1, o) := by simp only [t, Q.bind, play_bind]
      simp only [P, Play.fin', k, Q.bind_assoc, Q.run_bind, Q.init, h, Option.mem_def, Option.bind_eq_some_iff] at e
      obtain ⟨b, u, _, -, ⟨⟩⟩ := e
      exact ⟨b, u, rfl, rfl⟩
    obtain _ | y := y
    · exact Law.E_le _ fun r => (ind_neg fun ⟨x, e, _⟩ => nomatch h r x e).trans_le (by positivity)
    · refine le_trans (Law.E_mono _ fun r => ind_mono fun ⟨x, e, u⟩ => ?_) ((mean_eq _ inferInstance _).symm.trans_le (few y.1.1 y.1.2.1))
      obtain ⟨_, ⟨⟩, a, b⟩ := h r x e
      exact a ▸ b ▸ u
end ByteValidator
#print axioms ByteValidator.seals_of
