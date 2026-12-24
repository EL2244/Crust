import Authority.AuthorityProofs.Swap
/-! Blocks are set only if block 0 meets a test c: the law is kept; marked points are new; the first hit. -/
open Classical
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator.MarkedBlocks
open TapeTheorems _root_.ByteValidator.Core CallFormat
variable {α : Type} (c : Pt → Mark → Ans → Prop)
noncomputable def go (μ : Mark → Option Ans) (s : Ms α) (a : Ans) : Ms α := s.step (mix (s.t.hd.2.bind fun m => if c s.t.hd.1 m a then μ m else none) a)
def All (P : Mark → Prop) : Q α → Prop
  | .done _ => True
  | .ask _ n k => (∀ m ∈ n, P m) ∧ ∀ y, All P (k y)
theorem All.mono {P P' : Mark → Prop} (h : ∀ m, P m → P' m) : ∀ {t : Q α}, All P t → All P' t
  | .done _, _ => trivial
  | .ask .., x => ⟨fun m u => h m (x.1 m u), fun y => (x.2 y).mono h⟩
theorem All.step {P} : ∀ {s : Ms α}, All P s.t → (∀ m ∈ s.t.hd.2, P m) ∧ ∀ a, All P (s.step a).t
  | ⟨.done _, _, _⟩, _ => ⟨nofun, fun _ => trivial⟩
  | ⟨.ask .., _, _⟩, x => ⟨x.1, fun _ => x.2 _⟩
theorem All.chain {P a n} {e : Ans → Q α} (h : ∀ m ∈ n, P m) (u : ∀ y, All P (e y)) : ∀ k i f r c p d, All P (chainQ a n e k i f r c p d)
  | 0, _, _, _, _, _, _ => ⟨h, u⟩
  | k + 1, _, _, _, _, _, _ => ⟨nofun, fun _ => All.chain h u k _ _ _ _ _ _⟩
variable {X : Type} (idx : Mark → Option X)
/-- After blocks were set from the cell x, no mark names x. -/
def Once : Q α → Prop
  | .done _ => True
  | .ask p n k => ∀ y, Once (k y) ∧ ∀ m ∈ n, ∀ x ∈ idx m, c p m y → All (idx · ≠ some x) (k y)
variable {c idx}
theorem Once.step : ∀ {s : Ms α}, Once c idx s.t → ∀ a, Once c idx (s.step a).t
  | ⟨.done _, _, _⟩, _, _ => trivial
  | ⟨.ask .., _, _⟩, x, _ => (x _).1
theorem swap [Fintype (X → Ans)] (c0 : ∀ p m a b, c p m (mix b a) ↔ c p m a) (f : Ms α → ℝ) : ∀ n s, Once c idx s.t → (U (X → Ans)).E (fun β => (U (Fin n → Ans)).E fun ω =>
      f ((List.ofFn ω).foldl (go c fun m => (idx m).map β) s)) = (U (Fin n → Ans)).E fun ω => f ((List.ofFn ω).foldl Ms.step s)
  | 0, s, _ => Law.E_const _ ((U (Fin 0 → Ans)).E fun _ => f s)
  | n + 1, s, i => by
    have k : ∀ (β : X → Ans) x b (l : List Ans) (s : Ms α), All (idx · ≠ some x) s.t →
        l.foldl (go c fun m => (idx m).map (Function.update β x b)) s = l.foldl (go c fun m => (idx m).map β) s := fun β x b l => by
      induction l with
      | nil => exact fun _ _ => rfl
      | cons a l ih =>
        intro s h
        rw [List.foldl_cons, List.foldl_cons, go, go, ih _ (h.step.2 _), Option.bind_congr fun m u => by
          rw [Option.map_congr fun y v => Function.update_of_ne (fun w : y = x => h.step.1 m u (w ▸ v)) b β]]
    rw [E_cons n fun l => f (l.foldl Ms.step s), Law.E_congr _ fun β => E_cons n fun l => f (l.foldl (go c fun m => (idx m).map β) s), Law.E_comm]
    simp only [List.foldl_cons]
    let d := fun a => s.g s.t.hd.1 = none ∧ ∃ m ∈ s.t.hd.2, idx m ≠ none ∧ c s.t.hd.1 m a
    rw [E_inv (α := Ans) (s := fun z : Ans × Ans => if d z.1 then (mix (some z.2) z.1, mix (some z.1) z.2) else z) (fun z => by
      by_cases u : d z.1
      · simp only [if_pos u]
        rw [if_pos (by simpa only [d, c0] using u)]
        exact Prod.ext (funext fun j => by simp only [mix, Option.getD]; split <;> rfl) (funext fun j => by simp only [mix, Option.getD]; split <;> rfl)
      · simp only [if_neg u]) fun a => (U (Fin n → Ans)).E fun ω => f ((List.ofFn ω).foldl Ms.step (s.step a))]
    refine Law.E_congr _ fun a => ?_
    by_cases u : d a
    · simp only [if_pos u]
      obtain ⟨v, m, e, w, u⟩ := u
      obtain ⟨x, w⟩ := Option.ne_none_iff_exists'.1 w
      rw [E_inv (s := fun z : (X → Ans) × Ans => (Function.update z.1 x z.2, z.1 x)) fun z => by simp, Law.E_comm]
      refine Law.E_congr _ fun b => Eq.trans (Law.E_congr _ fun β => Law.E_congr _ fun ω => ?_) (swap c0 f n _ (i.step _))
      dsimp only
      rw [go, show s.t.hd.2 = some m from e, Option.bind_some, if_pos u, w, Option.map_some, Function.update_self, k]
      obtain ⟨_ | ⟨p, _, t⟩, g, _⟩ := s <;> cases e
      show All _ (t ((g p).getD _))
      rw [show g p = none from v]
      exact (i _).2 m rfl x w ((c0 ..).2 u)
    · simp only [if_neg u, Law.E_const]
      refine Eq.trans (Law.E_congr _ fun β => Law.E_congr _ fun ω => congrArg (fun s => f (List.foldl _ s _)) ?_) (swap c0 f n _ (i.step a))
      cases v : s.g s.t.hd.1 with
      | some y => simp only [go, Ms.step, v, Option.getD_some]
      | none =>
        rw [go, Option.bind_eq_none_iff.2 fun m e => ite_eq_right_iff.2 fun w => Option.map_eq_none_iff.2 (by_contra fun n => u ⟨v, m, e, n, w⟩), mix_none]
variable (c) (μ : Mark → Option Ans) (S : Mark → Prop)
/-- Along the cells l, every call with a mark in S is at a new point. -/
def New : List Ans → Ms α → Prop
  | [], _ => True
  | a :: l, s => (∀ m ∈ s.t.hd.2, S m → s.g s.t.hd.1 = none) ∧ New l (go c μ s a)
section
variable (M : Pt → Mark → Mark → Prop) (C : Pt → Mark → Ans → Prop) (Z : Mark → Mark → Prop)
inductive Sim : Q α → Q α → Prop
  | done (a) : Sim (.done a) (.done a)
  | ask (p) {n n' k k'} : Option.Rel (M p) n n' → (∀ y, (∀ m ∈ n', C p m y) → Sim (k y) (k' y)) → Sim (.ask p n k) (.ask p n' k')
  | stop {m m'} (p p' k k') : Z m m' → Sim (.ask p (some m) k) (.ask p' (some m') k')
variable {M C Z c μ S}
/-- The last call of a long input holds its last 80 bytes. -/
theorem chain_ind {R : Q α → Q α → Prop} (r : ∀ p k k', p[1]! < 2 → (∀ y, R (k y) (k' y)) → R (.ask p none k) (.ask p none k')) {a n n' e e'} {x x' : Str}
    (l : x.length = 80 ∧ x'.length = 80) (h : ∀ y : Ans, R (.ask (gpt a 2 0 0 ((y 0).1.take 40) x) n e) (.ask (gpt a 2 0 0 ((y 0).1.take 40) x') n' e')) :
    ∀ k i f s c p (d : Str), f < 2 → d.length = 80 * k → R (chainQ a n e (k + 1) i f s c p (d ++ x)) (chainQ a n' e' (k + 1) i f s c p (d ++ x'))
  | 0, _, f, _, _, _, [], u, _ => r _ _ _ (show Fin.ofNat 256 f < 2 by interval_cases f <;> decide) fun y => by
    simpa only [chainQ, List.nil_append, List.take_of_length_le l.1.le, List.take_of_length_le l.2.le] using h y
  | k + 1, _, f, _, _, _, d, u, v => r _ _ _ (show Fin.ofNat 256 f < 2 by interval_cases f <;> decide) fun y => by
    rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega), List.drop_append_of_le_length (by omega)]
    exact chain_ind r l h k _ _ _ _ _ _ two_pos (by rw [List.length_drop]; omega)
theorem call_ind {R : Q α → Q α → Prop} (r : ∀ p k k', p[1]! < 2 → (∀ y, R (k y) (k' y)) → R (.ask p none k) (.ask p none k')) {a ro n n' e e'} {d x x' : Str}
    (l : x.length = 80 ∧ x'.length = 80) (d0 : 0 < d.length) (h : ∀ y : Ans, R (.ask (gpt a 2 0 0 ((y 0).1.take 40) x) n e) (.ask (gpt a 2 0 0 ((y 0).1.take 40) x') n' e')) :
    R (callQ a ro (d ++ x) n e) (callQ a ro (d ++ x') n' e') := by
  simp only [callQ, List.length_append, l.1, l.2, show (d.length + 80 - 1) / 80 = (d.length - 1) / 80 + 1 by omega]
  rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega), List.drop_append_of_le_length (by omega)]
  exact chain_ind r l h _ _ _ _ _ _ _ one_lt_two (by rw [List.length_drop]; omega)
theorem Sim.chain {a n n'} {e e' : Ans → Q α} (h : ∀ p, Sim M C Z (.ask p n e) (.ask p n' e')) :
    ∀ k i f r c p d, Sim M C Z (chainQ a n e k i f r c p d) (chainQ a n' e' k i f r c p d)
  | 0, _, _, _, _, _, _ => h _
  | k + 1, _, _, _, _, _, _ => .ask _ .none fun _ _ => Sim.chain h k _ _ _ _ _ _
theorem Sim.out {t t' : Q α} (x : Sim M C Z t t') : t.out = t'.out := by cases x <;> rfl
/-- Trees in step give the same play, if C needs nothing, or holds of blocks just set and all marked points are new. -/
theorem Sim.run {β : Type} {c' μ'} {v v' : Pt × Mark → β} (h : ∀ p m m', M p m m' → (∀ a, (if c p m a then μ m else none) = if c' p m' a then μ' m' else none) ∧ v (p, m) = v' (p, m')) :
    ∀ (l : List Ans) {t t' : Q α} {g ms ms'}, Sim M C ⊥ t t' → ms.map v = ms'.map v' →
      (∀ p m y, C p m y) ∨ (∀ p m, (∀ y, C p m y) ∨ S m ∧ ∀ a, C p m (mix (if c' p m a then μ' m else none) a)) ∧ New c' μ' S l ⟨t', g, ms'⟩ →
      let s := l.foldl (go c μ) ⟨t, g, ms⟩; let s' := l.foldl (go c' μ') ⟨t', g, ms'⟩; s.t.out = s'.t.out ∧ s.g = s'.g ∧ s.ms.map v = s'.ms.map v'
  | [], _, _, _, _, _, x, e, _ => ⟨x.out, rfl, e⟩
  | a :: l, _, _, g, _, _, x, e, n => by
    cases x with
    | done => exact Sim.run h l (.done _) (by simpa [Q.hd] using e) (n.imp_right (.imp_right And.right))
    | stop _ _ _ _ z => exact z.elim
    | ask p r k =>
      cases r with
      | none => exact Sim.run h l (k _ nofun) (by simpa [Q.hd] using e) (n.imp_right (.imp_right And.right))
      | some r =>
        simp only [List.foldl_cons, New, go, Ms.step, Q.hd, Q.nx, Option.bind_some] at n ⊢
        erw [(h _ _ _ r).1]
        refine Sim.run h l (k _ fun | _, rfl => n.elim (· _ _ _) fun n => ?_) ?_ (n.imp_right (.imp_right And.right))
        · refine (n.1 ..).elim (· _) fun u => ?_
          rw [n.2.1 _ rfl u.1]; exact u.2 _
        · simpa [(h _ _ _ r).2] using e
theorem Sim.new {c' μ' S'} (h : ∀ p m m', M p m m' → (∀ a, (if c p m a then μ m else none) = if c' p m' a then μ' m' else none) ∧ (S m → S' m')) :
    ∀ (l : List Ans) {t t' : Q α} {g ms ms'}, Sim M ⊤ ⊥ t t' → New c' μ' S' l ⟨t', g, ms'⟩ → New c μ S l ⟨t, g, ms⟩
  | [], _, _, _, _, _, _, _ => trivial
  | a :: l, _, _, g, _, _, x, n => by
    cases x with
    | done => exact ⟨nofun, Sim.new h l (.done _) n.2⟩
    | stop _ _ _ _ z => exact z.elim
    | ask p r k =>
      cases r with
      | none => exact ⟨nofun, Sim.new h l (k _ nofun) n.2⟩
      | some r =>
        simp only [New, go, Ms.step, Q.hd, Q.nx, Option.bind_some] at n ⊢
        erw [(h _ _ _ r).1]
        exact ⟨fun | _, rfl, u => n.1 _ rfl ((h _ _ _ r).2 u), Sim.new h l (k _ fun _ _ => trivial) n.2⟩
end
theorem go_mono : ∀ (l : List Ans) (s : Ms α), Le s.g (l.foldl (go c μ) s).g ∧ s.ms <+: (l.foldl (go c μ) s).ms
  | [], _ => ⟨fun _ _ => id, List.prefix_rfl⟩
  | a :: l, s => ⟨fun _ _ e => (go_mono l (go c μ s a)).1 _ _ (s.le _ _ _ e), (List.prefix_append _ _).trans (go_mono l (go c μ s a)).2⟩
/-! The first hit: at the first mark of release q, an earlier call holds its word (b false) or its shade (b true). -/
variable {ι : Type} (fst : Mark → Option ι) (Hold : Pt → Mark → Bool → Prop)
def Hit (q : ι) (b : Bool) (s : Ms α) : Prop := ∃ m, s.t.hd.2 = some m ∧ fst m = some q ∧ ∃ p, s.g p ≠ none ∧ Hold p m b
def Fst (q : ι) (b : Bool) : List Ans → Ms α → Prop
  | [], _ => False
  | a :: l, s => if ∃ q b, Hit fst Hold q b s then Hit fst Hold q b s else Fst q b l (go c μ s a)
/-- Each marked point lies in A: the words of the first mark, then the points that come after (Bf) an earlier marked one. D: tries since. -/
def Gd (Bf : Pt → Pt → Prop) (gT : Log) : Q α → (Pt → Prop) → (Pt → Mark → Prop) → Log → Prop
  | .done _, _, _, _ => True
  | .ask p n k, A, D, g => ((∀ m ∈ n, ¬ S m) ∧ ∀ y g', Le g g' → Le g' gT → g' p = some y → Gd Bf gT (k y) (fun x => p[1]! < 2 ∧ A x) D g') ∨ ∃ m ∈ n, ¬ p[1]! < 2 ∧
    ∃ A' D0, (A' = A ∧ D0 = D ∨ fst m ≠ none ∧ A' = (Hold · m false)) ∧ A' p ∧ (∀ m', D0 p m' → m'.c1 ≠ m.c1 ∧ (H m'.c1).take 60 = (H m.c1).take 60) ∧
    ∀ y g', Le g g' → Le g' gT → g' p = some y → (∃ D', (D0 ≤ D' ∧ D' p m) ∧ Gd Bf gT (k y) A' D' g') ∨ Gd Bf gT (k y) (Bf p) ⊥ g'
def Ordd (Bf : Pt → Pt → Prop) : List Ans → Ms α → Prop
  | [], _ => True
  | a :: l, s => (∀ p q, Bf p q → (go c μ s a).g q ≠ none → s.g p ≠ none) ∧ Ordd Bf l (go c μ s a)
variable {c μ S fst Hold} {q q' : ι} {b b' : Bool}
theorem Gd.chain {Bf gT a n A D} {e : Ans → Q α} : ∀ {k i f r c p d o g}, f < 2 → Le g gT → (∀ g' z, Le g g' → Le g' gT → gbGo g' a k i f r c p d o = some z →
    Gd S fst Hold Bf gT (.ask z.1 n e) A D g') → Gd S fst Hold Bf gT (chainQ a n e k i f r c p d) A D g
  | 0, _, _, _, _, _, _, _, _, _, l, h => h _ _ (fun _ _ => id) l rfl
  | _ + 1, _, f, _, _, _, _, _, _, u, _, h => .inl ⟨nofun, fun y _ l v x => (congrArg (Gd S fst Hold Bf gT _ · _ _) (funext fun _ => propext (and_iff_right
      (show Fin.ofNat 256 f < 2 by interval_cases f <;> decide)))).mpr (Gd.chain two_pos v fun g' z l' w t =>
      h g' z (fun _ _ t => l' _ _ (l _ _ t)) w (Option.bind_eq_some_iff.2 ⟨y, l' _ _ x, t⟩))⟩
theorem Gd.new {Bf} : ∀ (l : List Ans) {s : Ms α} {A D}, Gd S fst Hold Bf (l.foldl (go c μ) s).g s.t A D s.g →
    (∀ p, A p → ¬ p[1]! < 2 → s.g p ≠ none → ∃ m, D p m ∧ (p, m) ∈ s.ms) → Ordd c μ Bf l s → (∀ q b, ¬ Fst c μ fst Hold q b l s) →
    (¬ Pair (·.take 60) fun x => ∃ z ∈ (l.foldl (go c μ) s).ms, x = z.2.c1) → New c μ S l s
  | [], _, _, _, _, _, _, _, _ => trivial
  | a :: l, s, A, D, h, an, o, nh, nd => by
    have e : ¬ ∃ q b, Hit fst Hold q b s := fun e => e.elim fun q ⟨b, x⟩ => nh q b ((if_pos e).mpr x)
    replace nh := fun q b x => nh q b ((if_neg e).mpr x)
    obtain ⟨l1, l2⟩ := go_mono c μ l (go c μ s a)
    have l3 : Le s.g (go c μ s a).g := s.le _
    have l4 : s.ms ⊆ (go c μ s a).ms := s.sub _
    have old : ∀ x, (go c μ s a).g x ≠ none → x = s.t.hd.1 ∨ s.g x ≠ none := fun x u => or_iff_not_imp_left.2 fun n v => u ((if_neg n).trans v)
    obtain ⟨_ | ⟨p, n, k⟩, g, ms⟩ := s
    · exact ⟨nofun, Gd.new l (A := ⊥) (D := ⊥) trivial (fun _ => False.elim) o.2 nh nd⟩
    obtain ⟨f, h⟩ | ⟨m, rfl, f, A', D0, a1, a2, a4, a3⟩ := h
    · exact ⟨fun m u v => (f m u v).elim, Gd.new l (h _ _ l3 l1 (if_pos rfl)) (fun x u v w => (old x w).elim (fun z => (v (z ▸ u.1)).elim) fun z =>
        (an x u.2 v z).imp fun _ => .imp_right (@l4 _)) o.2 nh nd⟩
    replace an : ∀ x, A' x → ¬ x[1]! < 2 → g x ≠ none → ∃ m, D0 x m ∧ (x, m) ∈ ms := by
      obtain ⟨rfl, rfl⟩ | ⟨u, rfl⟩ := a1
      exacts [an, fun x v _ w => (e ((Option.ne_none_iff_exists'.1 u).imp fun q u => ⟨false, m, rfl, u, x, w, v⟩)).elim]
    have me : (p, m) ∈ (go c μ ⟨.ask p (some m) k, g, ms⟩ a).ms := mem_step.2 (.inr rfl)
    have nw : g p = none := by_contra fun n => let ⟨m', u, v⟩ := an p a2 f n; nd ⟨_, _, ⟨_, l2.subset (l4 v), rfl⟩, ⟨_, l2.subset me, rfl⟩, a4 m' u⟩
    exact ⟨fun _ _ _ => nw, (a3 _ _ l3 l1 (if_pos rfl)).elim (fun ⟨_, d, h⟩ => Gd.new l h (fun x u v w => (old x w).elim (fun z : x = p => by rw [z]; exact ⟨m, d.2, me⟩) fun z =>
      (an x u v z).imp fun _ => .imp (d.1 _ _) (@l4 _)) o.2 nh nd) fun h => Gd.new l h (fun x u _ w => (o.1 _ _ u w nw).elim) o.2 nh nd⟩
theorem Fst.one : ∀ {l} {s : Ms α}, Fst c μ fst Hold q b l s → Fst c μ fst Hold q' b' l s → q = q'
  | _ :: _, _, x, y => by
    rw [Fst] at x y
    split_ifs at x y
    exacts [let ⟨_, a, b, _⟩ := x; let ⟨_, a', b', _⟩ := y; Option.some.inj (b.symm.trans (Option.some.inj (a'.symm.trans a) ▸ b')), x.one y]
theorem Fst.shade : ∀ {l} {s : Ms α}, Fst c μ fst Hold q b l s → ∃ z ∈ (l.foldl (go c μ) s).ms, ∃ p, (l.foldl (go c μ) s).g p ≠ none ∧ Hold p z.2 b
  | a :: l, s, x => by
    rw [Fst] at x
    split_ifs at x
    exacts [let ⟨m, e, _, p, u, v⟩ := x; ⟨(_, m), (go_mono c μ l _).2.subset (mem_step.2 (.inr (Prod.ext rfl e))), p, (go_mono c μ (a :: l) s).1.ne u, v⟩, x.shade]
theorem Fst.no : ∀ {l} {s : Ms α}, All (fst · ≠ some q) s.t → ¬ Fst c μ fst Hold q b l s
  | _ :: _, s, h, x => by
    rw [Fst] at x
    split_ifs at x
    exacts [h.step.1 _ x.choose_spec.1 x.choose_spec.2.1, Fst.no (h.step.2 _) x]
theorem Fst.flip : ∀ {l} {t t' : Q α} {g ms}, Sim (fun _ m m' => m = m' ∧ fst m ≠ some q) ⊤ (fun m m' => fst m = some q ∧ fst m' = some q ∧
    ∀ p, Hold p m false → Hold p m' true) t t' → Once ⊤ fst t → Fst c μ fst Hold q false l ⟨t, g, ms⟩ → Fst c μ fst Hold q true l ⟨t', g, ms⟩
  | a :: l, _, _, g, ms, h, o, x => by
    rw [Fst] at x ⊢
    cases h with
    | done => split_ifs at x ⊢; exacts [(nomatch x.choose_spec.1), Fst.flip (.done _) o x]
    | stop p p' k k' z =>
      split_ifs at x
      · obtain ⟨_, ⟨⟩, -, u, v, w⟩ := x
        have : Hit fst Hold q true ⟨.ask p' _ k', g, ms⟩ := ⟨_, rfl, z.2.1, u, v, z.2.2 u w⟩
        rwa [if_pos ⟨_, _, this⟩]
      · exact (Fst.no ((o _).2 _ rfl q z.1 trivial) x).elim
    | ask p r k =>
      rcases r with ⟨rfl, r⟩ | _ <;> split_ifs at x with e
      exacts [let ⟨_, rfl, u, _⟩ := x; (r u).elim, (if_neg e).mpr (Fst.flip (k _ fun _ _ => trivial) (o _).1 x), (nomatch x.choose_spec.1),
        (if_neg e).mpr (Fst.flip (k _ fun _ _ => trivial) (o _).1 x)]
end ByteValidator.MarkedBlocks
