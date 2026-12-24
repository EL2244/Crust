import Authority.AuthorityProofs.Fair
/-! Setting fresh blocks at new points; trees that run in step; the first hit. -/
open Classical
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator
open TapeTheorems _root_.ByteValidator.Core CallFormat
theorem E_cons (n) (f : List Ans → ℝ) : (U (Fin (n + 1) → Ans)).E (fun ω => f (.ofFn ω)) = (U Ans).E fun a => (U (Fin n → Ans)).E fun ω => f (a :: .ofFn ω) := by
  rw [← E_equiv (Fin.consEquiv fun _ => Ans), E_pair]
  exact Law.E_congr _ fun a => Law.E_congr _ fun ω => by simp [Fin.consEquiv]
/-- Each index is used at one point: the answers keep their law. -/
theorem swap {X S : Type} [Fintype (X → Ans)] {idx : S → Option X} {step : S → Ans → S} {has : S → X → Prop} {I : S → Prop} (inv : ∀ s a, I s → I (step s a))
    (old : ∀ s x a a', I s → idx s = some x → has s x → step s a = step s a') (new : ∀ s x a, idx s = some x → has (step s a) x)
    (keep : ∀ s a x, has s x → has (step s a) x) (f : S → ℝ) : ∀ n s, I s → (U (X → Ans)).E (fun α => (U (Fin n → Ans)).E fun ω =>
      f ((List.ofFn ω).foldl (fun s a => step s (mix ((idx s).map α) a)) s)) = (U (Fin n → Ans)).E fun ω => f ((List.ofFn ω).foldl step s)
  | 0, s, _ => Law.E_const _ ((U (Fin 0 → Ans)).E fun _ => f s)
  | n + 1, s, i => by
    have k : ∀ (α : X → Ans) x b (l : List Ans) s, I s → has s x → l.foldl (fun s a => step s (mix ((idx s).map (Function.update α x b)) a)) s =
        l.foldl (fun s a => step s (mix ((idx s).map α) a)) s := fun α x b l => by
      induction l with
      | nil => exact fun _ _ _ => rfl
      | cons a l ih =>
        intro s i h
        rw [List.foldl_cons, List.foldl_cons, ih _ (inv _ _ i) (keep _ _ _ h)]
        by_cases e : idx s = some x
        · exact congrArg (List.foldl _ · l) (old _ _ _ _ i e h)
        · rw [Option.map_congr fun y u => Function.update_of_ne (fun v : y = x => e (v ▸ u)) b α]
    rw [E_cons n fun l => f (l.foldl step s), Law.E_congr _ fun α => E_cons n fun l => f (l.foldl (fun s a => step s (mix ((idx s).map α) a)) s)]
    simp only [List.foldl_cons]
    cases e : idx s with
    | none => exact (Law.E_comm _ _ _).trans (Law.E_congr _ fun a => by rw [← swap inv old new keep f n _ (inv _ a i)]; simp only [Option.map_none, mix_none])
    | some x =>
      rw [E_inv (s := fun z : (X → Ans) × Ans => (Function.update z.1 x z.2, z.1 x)) fun z => by simp,
        E_inv (α := Ans) (s := fun z : Ans × Ans => (mix (some z.1) z.2, mix (some z.2) z.1)) fun z =>
          Prod.ext (funext fun j => by simp only [mix, Option.getD]; split <;> rfl) (funext fun j => by simp only [mix, Option.getD]; split <;> rfl), Law.E_comm]
      refine Law.E_congr _ fun b => (Law.E_comm _ _ _).trans (Law.E_congr _ fun a => Eq.trans (Law.E_congr _ fun α => Law.E_congr _ fun ω => ?_)
        (swap inv old new keep f n _ (inv _ _ i)))
      dsimp only
      rw [Option.map_some, Function.update_self, k _ _ _ _ _ (inv _ _ i) (new _ _ _ e)]
variable {α : Type} {U : ℕ}
section
variable (M : Mark → Mark → Prop) (C : Mark → Ans → Prop) (Z : Pt → Mark → Mark → Prop)
inductive Sim : Q α → Q α → Prop
  | done (a) : Sim (.done a) (.done a)
  | ask (p) {n n' k k'} : Option.Rel M n n' → (∀ y, (∀ m ∈ n', C m y) → Sim (k y) (k' y)) → Sim (.ask p n k) (.ask p n' k')
  | stop {p m m'} (p' k k') : Z p m m' → Sim (.ask p (some m) k) (.ask p' (some m') k')
variable {M C Z}
theorem Sim.chain {a n n'} {e e' : Ans → Q α} (h : ∀ p, Sim M C Z (.ask p n e) (.ask p n' e')) :
    ∀ k i f r c p d, Sim M C Z (chainQ a n e k i f r c p d) (chainQ a n' e' k i f r c p d)
  | 0, _, _, _, _, _, _ => h _
  | k + 1, _, _, _, _, _, _ => .ask _ .none fun _ _ => Sim.chain h k _ _ _ _ _ _
theorem Sim.call {a ro d m m'} {e e' : Ans → Q α} (h : M m m') (t : ∀ y, C m' y → Sim M C Z (e y) (e' y)) :
    Sim M C Z (callQ a ro d (some m) e) (callQ a ro d (some m') e') := Sim.chain (fun p => .ask p (.some h) fun y c => t y (c _ rfl)) ..
noncomputable def Ms.go (μ : Mark → Option Ans) (s : Ms α) (a : Ans) : Ms α := s.step (mix (s.t.hd.2.bind μ) a)
theorem Sim.run {β : Type} {μ μ'} {v v' : Mark → β} (h : ∀ m m', M m m' → μ m = μ' m' ∧ v m = v' m') {t t' : Q α} (x : Sim M C ⊥ t t') (l : List Ans) :
    let s := l.foldl (Ms.go μ) t.init; let s' := l.foldl (Ms.go μ') t'.init; (∀ z ∈ s'.ms, ∀ y, s'.g z.1 = some y → C z.2 y) →
      Sim M C ⊥ s.t s'.t ∧ s.g = s'.g ∧ s.ms.map (v ·.2) = s'.ms.map (v' ·.2) := by
  induction l using List.reverseRecOn with
  | nil => exact fun _ => ⟨x, rfl, rfl⟩
  | append_singleton l a ih =>
    simp only [List.foldl_concat]
    intro c
    have := ih fun z m y e => c z (Ms.sub _ _ m) y (Ms.le _ _ _ _ e)
    generalize l.foldl (Ms.go μ) t.init = s, l.foldl (Ms.go μ') t'.init = s' at this c ⊢
    obtain ⟨_, g, _⟩ := s
    obtain ⟨_, _, _⟩ := s'
    obtain ⟨y, ⟨⟩, e⟩ := this
    cases y with
    | done => exact ⟨.done _, rfl, by simpa [Ms.go, Ms.step, Q.hd] using e⟩
    | stop _ _ _ z => exact z.elim
    | ask p r k =>
      cases r with
      | none => exact ⟨k _ nofun, rfl, by simpa [Ms.go, Ms.step, Q.hd] using e⟩
      | some r =>
        simp only [Ms.go, Ms.step, Q.hd, Q.nx, Option.bind_some, (h _ _ r).1] at c ⊢
        exact ⟨k _ fun | _, rfl => c (p, _) (by simp) _ (if_pos rfl), rfl, by simpa [(h _ _ r).2] using e⟩
theorem Sim.out {t t' : Q α} (x : Sim M C Z t t') : t.out = t'.out := by cases x <;> rfl
end
/-- Three rounds. -/
structure Tri where
  (s0 : Str) (s1 : Ans → Str) (s2 : Ans → Ans → Str) (mk' : Fin 3 → Mark) (rep : Ans → Ans → Ans → List Str)
def Tri.q (t : Tri) (e : List Str → Q α) : Q α := callQ 4 "q a" t.s0 (some (t.mk' 0)) fun a => callQ 4 "q a" (t.s1 a) (some (t.mk' 1)) fun b =>
  callQ 4 "q a" (t.s2 a b) (some (t.mk' 2)) fun c => e (t.rep a b c)
def triP (τ : Req U → Tri) (q : Req U) (e : List Str → Q α) : Q α := Nat.repeat (fun t => .ask [] none fun _ => t) 4 ((τ q).q e)
theorem Sim.play {M C Z} {β : Type} {P P'} {f f' : β → Q α} (h : ∀ q e e', (∀ y, Sim M C Z (e y) (e' y)) → Sim M C Z (P q e) (P' q e'))
    (u : ∀ b, Sim M C Z (f b) (f' b)) : ∀ B : Pg U β, Sim M C Z (B.play P f) (B.play P' f')
  | .out _ => u _
  | .ask p k => .ask p .none fun y _ => Sim.play h u (k y)
  | .press q k => h q _ _ fun y => Sim.play h u (k y)
variable {W : Warden}
def World.tree (X : World W U) (r : Coin) (Y : Fin U → Str) (τ : Str → Req U → Tri) : Q (Out W.1) := X.all fun z => World.rest r Y z (triP (τ z.1))
theorem Sim.tree {M C Z} {τ τ' : Str → Req U → Tri} (h : ∀ x q (e e' : List Str → Q (Out W.1)), (∀ y, Sim M C Z (e y) (e' y)) → Sim M C Z ((τ x q).q e) ((τ' x q).q e'))
    (X : World W U) (r Y) : Sim M C Z (X.tree r Y τ) (X.tree r Y τ') :=
  have h := fun x q e e' t => Sim.ask [] .none fun _ _ => .ask [] .none fun _ _ => .ask [] .none fun _ _ => .ask [] .none fun _ _ => h x q e e' t
  .ask _ .none fun _ _ => .play (fun q => q.u.elim0) (fun z : World.One W U => .play (h z.1) (fun _ => .play (h z.1) (fun _ => .done _) _) _) _
def gpt' (g : Log) (s : Str) : Option Pt := (gb g 4 rQa s).map (·.1)
/-- The point of round i. -/
def Tri.At (t : Tri) (g : Log) : Fin 3 → Option Pt
  | 0 => gpt' g t.s0
  | 1 => ((gpt' g t.s0).bind g).bind fun a => gpt' g (t.s1 a)
  | 2 => ((gpt' g t.s0).bind g).bind fun a => ((gpt' g (t.s1 a)).bind g).bind fun b => gpt' g (t.s2 a b)
theorem Le.pt {g g' : Log} (h : Le g g') {s p} (x : gpt' g s = some p) : gpt' g' s = some p :=
  let ⟨z, a, b⟩ := Option.map_eq_some_iff.1 x; Option.map_eq_some_iff.2 ⟨z, h.go a, b⟩
theorem Le.an {g g' : Log} (h : Le g g') {s y} (x : (gpt' g s).bind g = some y) : (gpt' g' s).bind g' = some y :=
  let ⟨z, a, b⟩ := Option.bind_eq_some_iff.1 x; Option.bind_eq_some_iff.2 ⟨z, h.pt a, h _ _ b⟩
theorem Le.at {g g' : Log} (h : Le g g') {t : Tri} {p} : ∀ {i}, t.At g i = some p → t.At g' i = some p
  | 0, x => h.pt x
  | 1, x => let ⟨z, a, b⟩ := Option.bind_eq_some_iff.1 x; Option.bind_eq_some_iff.2 ⟨z, h.an a, h.pt b⟩
  | 2, x => let ⟨z, a, b⟩ := Option.bind_eq_some_iff.1 x; let ⟨y, b, c⟩ := Option.bind_eq_some_iff.1 b
    Option.bind_eq_some_iff.2 ⟨z, h.an a, Option.bind_eq_some_iff.2 ⟨y, h.an b, h.pt c⟩⟩
/-- Only inner calls come before the mark m. -/
inductive Pend (m : Mark) : Q α → Prop
  | here (p k) : Pend m (.ask p (some m) k)
  | later {p k} : p[1]! < 2 → (∀ y, Pend m (k y)) → Pend m (.ask p none k)
theorem Pend.chain {a m} {e : Ans → Q α} : ∀ k i f r c p d, f ≤ 1 → Pend m (chainQ a (some m) e k i f r c p d)
  | 0, _, _, _, _, _, _, _ => .here ..
  | k + 1, _, f, _, _, _, _, h => .later (show Fin.ofNat 256 f < 2 by interval_cases f <;> decide) fun _ => Pend.chain k _ _ _ _ _ _ zero_le_one
variable (τ : Req U → Tri)
def Tg (ms : List (Pt × Mark)) (q : Req U) (i : Fin 3) : Prop := ∃ p, (p, (τ q).mk' i) ∈ ms
def Was (g : Log) (ms : List (Pt × Mark)) (p : Pt) (m : Mark) (q : Req U) (i : Fin 3) : Prop := m = (τ q).mk' i ∧ (τ q).At g i = some p ∧ (i ≠ 0 → Tg τ ms q 0)
def Al3 : Q α → Log → List (Pt × Mark) → Prop := Al ⊤ fun g ms p m k => ∃ q i, Was τ g ms p m q i ∧ ∀ j : Fin 3, j.1 = i + 1 → ∀ y, Pend ((τ q).mk' j) (k y)
def Inv (s : Ms α) : Prop := Al3 τ s.t s.g s.ms ∧
  ∀ z ∈ s.ms, s.g z.1 ≠ none ∧ ∃ q i, Was τ s.g s.ms z.1 z.2 q i
theorem al3 (q) (e : List Str → Q α) (h : ∀ y g ms, Al3 τ (e y) g ms) : ∀ g ms, Al3 τ (triP τ q e) g ms := Al.idle (fun _ _ =>
  .call fun _ _ z0 _ _ a0 => ⟨fun | _, rfl => ⟨q, 0, ⟨rfl, congrArg (Option.map _) a0, nofun⟩, fun | 1, _, _ => Pend.chain _ _ _ _ _ _ _ le_rfl⟩,
    fun y0 _ _ l0 _ b0 m0 => have b0 := Option.bind_eq_some_iff.2 ⟨_, l0.pt (congrArg (Option.map _) a0), b0⟩
  .call fun _ _ z1 l1 u1 a1 => ⟨fun | _, rfl => ⟨q, 1, ⟨rfl, Option.bind_eq_some_iff.2 ⟨_, l1.an b0, congrArg (Option.map _) a1⟩, fun _ => ⟨_, u1 (m0 _ rfl)⟩⟩,
      fun | 2, _, _ => Pend.chain _ _ _ _ _ _ _ le_rfl⟩, fun y1 _ _ l2 u2 b1 _ =>
  .call fun _ _ z2 l3 u3 a2 => ⟨fun | _, rfl => ⟨q, 2, ⟨rfl, Option.bind_eq_some_iff.2 ⟨_, l3.an (l2.an (l1.an b0)), Option.bind_eq_some_iff.2 ⟨_,
      l3.an (Option.bind_eq_some_iff.2 ⟨_, l2.pt (congrArg (Option.map _) a1), b1⟩), congrArg (Option.map _) a2⟩⟩, fun _ => ⟨_, u3 (u2 (u1 (m0 _ rfl)))⟩⟩,
      fun j e => absurd j.2 (e ▸ by decide)⟩, fun _ _ _ _ _ _ _ => h _ _ _⟩⟩⟩) 4
theorem Inv.init (r Y) (z : World.One W U) (g) : Inv τ ⟨World.rest r Y z (triP τ), g, []⟩ :=
  ⟨Al.play (al3 τ) (fun _ => Al.play (al3 τ) (fun _ _ _ => by trivial) _) _ _ _, nofun⟩
variable {τ} {s : Ms α}
theorem Inv.step (h : Inv τ s) (a) : Inv τ (s.step a) := ⟨h.1.step a, h.1.keeps (Ψ := fun g ms p m => ∃ q i, Was τ g ms p m q i)
  (fun _ _ _ _ _ ⟨q, i, x, _⟩ => ⟨q, i, x⟩) (fun _ _ _ _ _ _ l u ⟨q, i, x, y, z⟩ => ⟨q, i, x, l.at y, fun n => (z n).imp fun _ m => u m⟩) h.2 a⟩
theorem Inv.hd (h : Inv τ s) {m} (e : s.t.hd.2 = some m) : ∃ q i, Was τ s.g s.ms s.t.hd.1 m q i ∧ ∀ j : Fin 3, j.1 = i + 1 → ∀ y, Pend ((τ q).mk' j) (s.t.nx y) := by
  obtain ⟨_ | _, _, _⟩ := s
  exacts [(nomatch e), h.1.1 _ e]
theorem mem_step {z a} : z ∈ (s.step a).ms ↔ z ∈ s.ms ∨ s.t.hd = (z.1, some z.2) :=
  List.mem_append.trans (or_congr_right (by rcases s.t.hd with ⟨p, _ | m⟩ <;> simp [Prod.ext_iff, eq_comm]))
variable (inj : Function.Injective fun x : Req U × Fin 3 => ((τ x.1).mk' x.2).u)
include inj
theorem Inv.tg (h : Inv τ s) {q i p} (m : (p, (τ q).mk' i) ∈ s.ms) : s.g p ≠ none ∧ Was τ s.g s.ms p ((τ q).mk' i) q i := by
  obtain ⟨a, q', i', b⟩ := h.2 _ m
  cases inj (a₁ := (q, i)) (a₂ := (q', i')) (congrArg Mark.u b.1)
  exact ⟨a, b⟩
omit inj
theorem swap_tree [Fintype (Req U × Fin 3 → Ans)] {c : Req U × Fin 3 → ℕ} (inj : Function.Injective c) {τ : Str → Req U → Tri} (tg : ∀ x q i, ((τ x q).mk' i).u = c (q, i))
    (X : World W U) (r Y) (f : Ms (Out W.1) → ℝ) (n) : (Core.U (Req U × Fin 3 → Ans)).E (fun β => (Core.U (Fin n → Ans)).E fun ω => f ((List.ofFn ω).foldl
      (Ms.go fun m => (Function.partialInv c m.u).map β) (X.tree r Y τ).init)) =
    (Core.U (Fin n → Ans)).E fun ω => f ((List.ofFn ω).foldl (Ms.go fun _ => none) (X.tree r Y τ).init) := by
  have := swap (idx := fun s => s.t.hd.2.bind fun m => Function.partialInv c m.u) (step := Ms.step) (I := Ph _ fun z : World.One W U => Inv (τ z.1))
    (has := fun s x => ∃ z ∈ s.ms, c x = z.2.u) (fun _ a h => h.step (fun z => Inv.init _ r Y z) fun _ h => h.step a) (fun s x a a' i e ⟨z, m, u⟩ => by
      obtain ⟨n, e, v⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨_, _, _, rfl, -⟩ | ⟨w, i⟩ := i
      · cases m
      obtain ⟨q, j, ⟨rfl, b, -⟩, -⟩ := i.hd e
      obtain ⟨d0, q', j', d, d', -⟩ := i.2 z m
      cases (Function.partialInv_left inj (q, j)).symm.trans (tg .. ▸ v)
      cases inj (u.trans ((congrArg Mark.u d).trans (tg ..)))
      obtain ⟨y, d0⟩ := Option.ne_none_iff_exists'.1 (Option.some.inj (d'.symm.trans b) ▸ d0)
      simp only [Ms.step, d0, Option.getD_some]) (fun s x a e => by
      obtain ⟨n, e, v⟩ := Option.bind_eq_some_iff.1 e
      exact ⟨(_, n), mem_step.2 (.inr (Prod.ext rfl e)), (Function.partialInv_of_injective inj _ _).1 v⟩) (fun s a x ⟨z, m, u⟩ => ⟨z, s.sub a m, u⟩) f n _ (X.ph _ _)
  simp only [Option.map_bind, Function.comp_def] at this
  rw [show (Ms.go fun _ => none : Ms (Out W.1) → _) = Ms.step from funext₂ fun s a => by rw [Ms.go, Option.bind_fun_none, mix_none]]
  exact this
/-! The first hit: at the first mark with tag c q, an earlier call holds the digest of this call (b false) or the shade (b true). -/
variable (c : Req U → ℕ)
def Hit (q : Req U) (b : Bool) (s : Ms α) : Prop := ∃ m, s.t.hd.2 = some m ∧ m.u = c q ∧ (∀ z ∈ s.ms, z.2.u ≠ c q) ∧
  ∃ p, s.g p ≠ none ∧ p.drop 68 = if b then m.shade else s.t.hd.1.drop 68
def Fst (q : Req U) (b : Bool) : List Ans → Ms α → Prop
  | [], _ => False
  | a :: l, s => if ∃ q b, Hit c q b s then Hit c q b s else Fst q b l (s.raw a)
variable {c} {q q' : Req U} {b b' : Bool}
theorem Fst.one (i : Function.Injective c) : ∀ {l} {s : Ms α}, Fst c q b l s → Fst c q' b' l s → q = q'
  | _ :: _, _, x, y => by
    rw [Fst] at x y
    split_ifs at x y
    exacts [let ⟨_, a, b, _⟩ := x; let ⟨_, a', b', _⟩ := y; i (b.symm.trans (Option.some.inj (a'.symm.trans a) ▸ b')), x.one i y]
theorem raw_mono : ∀ (l : List Ans) (s : Ms α), Le s.g (l.foldl Ms.raw s).g ∧ s.ms ⊆ (l.foldl Ms.raw s).ms
  | [], _ => ⟨fun _ _ => id, fun _ => id⟩
  | a :: l, s => ⟨fun _ _ e => (raw_mono l (s.raw a)).1 _ _ (s.le _ _ _ e), fun _ m => (raw_mono l (s.raw a)).2 (s.sub _ m)⟩
theorem Le.ne {g g' : Log} (h : Le g g') {p} (x : g p ≠ none) : g' p ≠ none := let ⟨_, e⟩ := Option.ne_none_iff_exists'.1 x; fun n => nomatch n.symm.trans (h _ _ e)
theorem Fst.shade : ∀ {l} {s : Ms α}, Fst c q true l s → ∃ z ∈ (l.foldl Ms.raw s).ms, ∃ p, (l.foldl Ms.raw s).g p ≠ none ∧ p.drop 68 = z.2.shade
  | a :: l, s, x => by
    rw [Fst] at x
    split_ifs at x
    exacts [let ⟨m, e, _, _, p, u, v⟩ := x; ⟨(_, m), (raw_mono l _).2 (mem_step.2 (.inr (Prod.ext rfl e))), p, (raw_mono (a :: l) s).1.ne u, v⟩, x.shade]
theorem Fst.new : ∀ {l} {s : Ms α}, Fst c q b l s → ∀ z ∈ s.ms, z.2.u ≠ c q
  | _ :: _, s, x => by
    rw [Fst] at x
    split_ifs at x
    exacts [x.choose_spec.2.2.1, fun z m => x.new z (s.sub _ m)]
theorem Fst.flip : ∀ {l} {t t' : Q α} {g ms}, Sim (fun m m' => m = m' ∧ m.u ≠ c q) ⊤ (fun p m m' => m.u = c q ∧ m'.u = c q ∧ p.drop 68 = m'.shade) t t' →
    Fst c q false l ⟨t, g, ms⟩ → Fst c q true l ⟨t', g, ms⟩
  | a :: l, _, _, g, ms, h, x => by
    rw [Fst] at x ⊢
    cases h with
    | done => split_ifs at x ⊢; exacts [(nomatch x.choose_spec.1), Fst.flip (.done _) x]
    | stop p' k k' z =>
      split_ifs at x
      · obtain ⟨_, -, -, u, p, v, w⟩ := x
        have : Hit c q true ⟨.ask p' _ k', g, ms⟩ := ⟨_, rfl, z.2.1, u, p, v, w.trans z.2.2⟩
        rwa [if_pos ⟨_, _, this⟩]
      · exact (x.new (_, _) (mem_step.2 (.inr rfl)) z.1).elim
    | ask p r k =>
      rcases r with ⟨rfl, r⟩ | _ <;> split_ifs at x with e
      exacts [let ⟨_, rfl, u, _⟩ := x; (r u).elim, (if_neg e).mpr (Fst.flip (k _ fun _ _ => trivial) x), (nomatch x.choose_spec.1),
        (if_neg e).mpr (Fst.flip (k _ fun _ _ => trivial) x)]
theorem Fst.of : ∀ (l : List Ans) {a l'} {s : Ms α}, Hit c q b (l.foldl Ms.raw s) → ∃ q b, Fst c q b (l ++ a :: l') s
  | [], _, _, _, h => ⟨q, b, (if_pos ⟨q, b, h⟩).mpr h⟩
  | _ :: l, _, _, s, h => by
    by_cases e : ∃ q b, Hit c q b s
    exacts [e.imp fun _ => .imp fun _ => (if_pos e).mpr, (Fst.of l h).imp fun _ => .imp fun _ => (if_neg e).mpr]
end ByteValidator
