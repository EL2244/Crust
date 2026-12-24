import NextBlock.NextBlockStatement
import NextBlock.TheftUnion
import NextBlock.Proofs.ThawsBridge
import Hiding.Code.BodyChecks
import Hiding.Proofs.SealReader
/-! Bounds and Thaws, joined, for any W and host. World's game in mode 0 ends in a taken chain; then E names a tip on it. E is untimed, reads
the raw keys (so it can rerun the game), holds no pair as advice, and asks V's log again within T; the seats are any keys that it names.
Filed names and a short pool are losses here, not premises. A note shown under a txid that t places logged counts as spent, unless
the plan named for its group does not list it. Both headers, the rest of Guard and Outside stand. Freezing as the notes define it is not covered. The chance of a pair is not bounded. -/
open Classical
namespace ByteValidator
/-- The notes and accounts of the wish are named, the notes born. Where a form shows one, a named opening of that group lists other inputs, or
all but fewer than t places are pads or keys of the game that never logged its txid. The rest of the guard holds. -/
def Play.Owns {V U T} (P : Play V U) (ω : Tape T) (c : Cfg) (N : Claims) (ch : Chain) (w : Wish) (z : List Str) (e : ℕ × ℕ) : Prop := let l := w.ins.map (·.1)
  N.Fits ∧ N.notes = l ∧ l.Nodup ∧ (∀ i ∈ w.ins, let a := {w.a with bl := i.2}; a ∈ N.accts ∧ i.1.ak = H a.akc ∧ (∃ u < ch.len, i.1.cm c ∈ ch.born c u) ∧
    ∀ x ∈ ch.txs, ∀ j, x.1.Shows c j i.1 → (∃ q ∈ N.plans, x.1.as[j / 2]? = name (H q.B) ∧ wd (i.1.cm c) 0 ∉ [q.c0, q.c1]) ∨ ∃ d : List ℕ, d.length < a.t ∧
      ∀ p < 16, p ∈ d ∨ a.pl p = .pad ∨ ∃ u r, a.pl p = .key (P.Y u) r ∧ ∀ n, P.Marks ω n → n.u ≠ u ∨ n.m ≠ x.2.m) ∧
    ((∀ i ∈ l, ∀ f < 1024, i.nf c f ∉ ch.file c f) → (l.map (·.v)).sum ≤ ch.pool c → Asks c ch z e (.inl w))
/-- The play of World.play in mode 0; host, devices and closer, as in Thaws. -/
def World.zero {W U} (X : World W U) (r : Coin) (k : Fin U → Wd 32 × Wd 32 × Wd 47) (σ : Req U → Luck) : Play W.1 U := let Y := fun u => vk (k u).1
  ⟨r, Y, .ask [] none fun _ => X.Z.play (·.u.elim0) fun ⟨h, A⟩ => let D := fun q => press (W.dev h) 0 h (k q.u).1 (k q.u).2.1 (Y q.u) (σ q) q
    (A Y).play D fun (c, fl, B) => (B r).play D fun o => .done ⟨c, fl, o.1, o.2⟩⟩
def Host.next {W} (Y : Host W) (L : Luck) : Cfg × W.Files × Tip → Q (Out W.1) := fun (c, fl, o) => (Y.pay c fl (o.g.lookup ·) o.bs o.w).bind fun x =>
  (x.2.zip o.k).foldr (fun (q, z, tn) e l => press (W.dev (W.hm fl)) 0 (W.hm fl) z tn (vk z) L q fun y => e (l ++ [y]))
    (fun l => (Y.close x.1 l).bind fun b => .done ⟨c, fl, o.bs ++ [b], ⟨[], [], [], [], []⟩⟩) []
def Frees (W : Warden) (Y : Host W) : Prop := ∀ U (X : World W U) (E : Coin → (Fin U → Wd 32 × Wd 32 × Wd 47) → Out W.1 → Pg 0 Tip) (L : Luck) T (h : X.T ≤ T),
  let S : ℕ := T + 2 ^ 47
  let p := fun A : Play W.1 U → Play W.1 U → Tape S → Cfg → W.Files → Tip → Chain → Wish → Prop =>
    Pr fun x : ((Fin U → Wd 32 × Wd 32 × Wd 47) × (Req U → Luck)) × Coin × Tape S => let k := x.1.1; let r := x.2.1; let ω := x.2.2
    let P := X.zero r k x.1.2; let t := P.t.bind fun o => (E r k o).play (·.u.elim0) fun a => Q.done (o.c, o.files, a)
    ∃ c fl a, (t.go ((List.ofFn ω).take T) fun _ => none) = Q.done (c, fl, a) ∧ ∃ ch ∈ parse c a.bs, ∃ w ∈ a.w.getLeft?, A P ⟨r, P.Y, t.bind (Y.next L)⟩ ω c fl a ch w
  let d := p (fun P P' ω c fl a ch w => let ω₀ := fun j : Fin X.T => ω (j.castLE (h.trans le_self_add)); (∀ y ∈ a.g, P'.G ω S y.1 = y.2) ∧
    W.run c fl P.r (a.g.lookup ·) a.bs ≠ none ∧ (∃ N R, P.Ends ω₀ ⟨c, fl, a.bs, N⟩ R ∧ P.Owns ω₀ c N ch w (a.k.map (·.1)) (Y.lim c fl (c.br ch.len))) ∧
    ¬ ∃ o R, P'.Ends ω o R ∧ ∃ ch' ∈ parse c o.bs, w.Paid c ch ch') - ((S + 1) / 2 ^ 200 + 1 / 2 ^ 113 +
    p fun _ P' ω c _ _ ch w => Pair nmf fun s => ch.Pub c (w.ins.map (·.1)) s ∨ (∃ n, P'.Marks ω n ∧ s = n.c1) ∨ w.Tried c ch s)
  d ≤ X.pr 0 (fun P ω => P.Thf ω ∨ P.Broken ω) ∧ ∀ M, X.Z.Tries M → (X.T : ℝ) ^ 10 ≤ 2 ^ 1142 → U ≤ 2 ^ 100 → X.Priced 0 false → X.Priced 6 true →
    d ≤ 1 / 2 + X.gaps + M * U / 2 ^ 119

/-! Proof. -/
set_option linter.deprecated false
open TapeTheorems _root_.ByteValidator.Core ExecLedger LedgerBytes LaxLedger
variable {α β : Type} {c : Cfg}
theorem filed_shows (x : Form) (h : x.nf.length ≤ 2 * x.n) (o : Note) {f} (l : f < 1024) (m : o.nf c f ∈ x.filed c) : ∃ i, x.Shows c i o := by
  unfold Form.filed at m
  generalize c.era x.t - c.ix x.l = d at m
  obtain ⟨i, u, e⟩ := List.getElem_of_mem m
  simp only [List.length_take, List.length_drop] at u
  simp only [List.getElem_take, List.getElem_drop] at e
  have : d < 2 := by_contra fun n => by have := Nat.mul_le_mul_right x.n (not_lt.1 n); omega
  refine ⟨i, by omega, f, l, ?_⟩
  obtain rfl | rfl : d = 0 ∨ d = 1 := by omega
  · exact .inl (by rw [← e]; simp)
  · exact .inr (by rw [← e]; simp)
/-- p does not read column 0: on states with equal tails it gives the same value and equal tails. Hd0: p writes column 0 only. -/
def Tl (p : Rd α) : Prop := ∀ s s' a t, List.tail s = List.tail s' → p s = some (a, t) → ∃ t', p s' = some (a, t') ∧ t.tail = t'.tail
def Hd0 (p : Rd α) : Prop := ∀ s a t, p s = some (a, t) → t.tail = s.tail
theorem tail_at (s : List Str) (k y) : s.getD (k + 1) [] = s.tail.getD k [] ∧ (s.set (k + 1) y).tail = s.tail.set k y ∧ (s.set 0 y).tail = s.tail := by cases s <;> simp
namespace Tl
theorem pure (a : α) : Tl (pure a) := by rintro _ _ _ _ e ⟨⟩; exact ⟨_, rfl, e⟩
theorem bind {p : Rd α} {f : α → Rd β} (a : Tl p) (b : ∀ x, Tl (f x)) : Tl (p >>= f) := fun _ _ _ _ e h =>
  let ⟨_, _, u, v⟩ := bind_inv h; let ⟨_, x, y⟩ := a _ _ _ _ e u; (b _ _ _ _ _ y v).imp fun _ => .imp_left (bind_eq x).trans
theorem get (k n) : Tl (get (k + 1) n) := fun s s' a t e h => by
  rw [ByteValidator.get, (tail_at _ k []).1] at h ⊢
  split_ifs at h with l
  cases h
  rw [← e]
  exact ⟨_, if_pos l, (tail_at ..).2.1.trans (e ▸ (tail_at ..).2.1.symm)⟩
theorem num (k n) : Tl (num (k + 1) n) := bind (get k n) fun _ => pure _
theorem ite {c : Prop} [Decidable c] {p q : Rd α} (a : Tl p) (b : Tl q) : Tl (if c then p else q) := by split <;> assumption
theorem leb (k) : ∀ f, Tl (leb (k + 1) f)
  | 0 => nofun
  | f + 1 => bind (num k _) fun _ => ite (pure _) (bind (leb k f) fun _ => pure _)
theorem many {p : Rd α} (h : Tl p) : ∀ n, Tl (many p n)
  | 0 => pure _
  | n + 1 => bind h fun _ => bind (many h n) fun _ => pure _
theorem forms (t) : ∀ n, Tl (forms c t n)
  | 0 => pure _
  | n + 1 => fun s s' a u e h => by
    have f : Tl (form c t) := by
      unfold form; dsimp only
      repeat' first | exact .pure _ | exact .num _ _ | exact .leb _ _ | exact .get _ _ | refine .many ?_ _ | refine .ite ?_ ?_ | refine .bind ?_ fun _ => ?_
    rw [ByteValidator.forms] at h ⊢
    beta_reduce at h ⊢
    rw [(tail_at _ 0 []).1] at h ⊢
    rw [← e]
    split_ifs at h ⊢
    exacts [pure _ _ _ _ _ e h, (bind f fun _ => bind (forms t n) fun _ => pure _) _ _ _ _ e h]
end Tl
namespace Hd0
theorem pure (a : α) : Hd0 (pure a) := by rintro _ _ _ ⟨⟩; rfl
theorem bind {p : Rd α} {f : α → Rd β} (a : Hd0 p) (b : ∀ x, Hd0 (f x)) : Hd0 (p >>= f) := fun _ _ _ h => let ⟨_, _, u, v⟩ := bind_inv h; (b _ _ _ _ v).trans (a _ _ _ u)
theorem get (n) : Hd0 (get 0 n) := fun s a t h => by rw [ByteValidator.get] at h; split_ifs at h; cases h; exact (tail_at _ 0 _).2.2
theorem leb : ∀ f, Hd0 (leb 0 f)
  | 0 => nofun
  | f + 1 => bind (bind (get _) fun _ => pure _) fun _ => by split; exacts [pure _, bind (leb f) fun _ => pure _]
theorem many {p : Rd α} (h : Hd0 p) : ∀ n, Hd0 (many p n)
  | 0 => pure _
  | n + 1 => bind h fun _ => bind (many h n) fun _ => pure _
end Hd0
theorem forms_txs : ∀ (bs : List Str) (a : Chain) {ch}, (∀ x ∈ a.forms, x.nf.length ≤ 2 * x.n ∧ ∃ s, (x, s) ∈ a.txs) → bs.foldlM (Chain.add c) a = some ch →
    ∀ x ∈ ch.forms, x.nf.length ≤ 2 * x.n ∧ ∃ s, (x, s) ∈ ch.txs
  | [], _, _, h, e => Option.some.inj e ▸ h
  | b :: bs, a, _, h, e => by
    obtain ⟨a', u, v⟩ := Option.bind_eq_some_iff.1 e
    rw [Chain.add] at u
    obtain ⟨s, e1, u⟩ := Option.bind_eq_some_iff.1 u; obtain ⟨⟨m, f⟩, x, u⟩ := Option.bind_eq_some_iff.1 u; obtain ⟨z, y, ⟨⟩⟩ := Option.bind_eq_some_iff.1 u
    rw [e1] at y
    obtain ⟨⟨_, _⟩, x0, rfl⟩ := Option.map_eq_some_iff.1 x; obtain ⟨⟨_, _⟩, y0, rfl⟩ := Option.map_eq_some_iff.1 y
    obtain ⟨_, _, x1, x⟩ := bind_inv x0; obtain ⟨_, _, x2, ⟨⟩⟩ := bind_inv x
    obtain ⟨_, _, y1, y⟩ := bind_inv y0; obtain ⟨_, _, y2, y⟩ := bind_inv y; obtain ⟨l, _, y3, ⟨⟩⟩ := bind_inv y
    obtain ⟨_, x3, -⟩ := Tl.forms _ _ _ _ _ _ ((((Hd0.leb _).bind fun _ => (Hd0.get _).bind fun _ => (Hd0.leb _).bind fun _ => ((Hd0.get _).many _).bind fun _ => .pure _) _ _ _ x1).trans
      (((Hd0.leb _).bind (Hd0.get _).many) _ _ _ y1).symm) x2
    cases x3.symm.trans y2
    have n : ∀ k, BoundCorollaries.Gives (forms c a.len k) fun f => ∀ x ∈ f, x.nf.length ≤ 2 * x.n := fun k => by
      induction k with
      | zero => exact .pure nofun
      | succ k i =>
        intro s r e
        rw [forms] at e
        beta_reduce at e
        split_ifs at e
        · cases e; nofun
        refine BoundCorollaries.Gives.bind (P := fun x => x.nf.length ≤ 2 * x.n) (Q := fun f : List Form => ∀ x ∈ f, x.nf.length ≤ 2 * x.n) ?_
          (fun _ u => .bind i fun _ v => .pure (List.forall_mem_cons.2 ⟨u, v⟩)) s r e
        unfold form; dsimp only
        repeat' first | exact .bind (P := fun l : List Str => l.length = _) (fun _ _ e => many_len e) fun _ u => .pure (by dsimp only; omega) | split | refine .skip fun _ => ?_
    have k : ∀ f : List Form, BoundCorollaries.Gives (f.mapM (·.clear c)) fun l => ∀ x ∈ f, ∃ s, (x, s) ∈ f.zip (l.map Prod.fst) := fun f => by
      induction f with
      | nil => exact .pure nofun
      | cons _ _ i => rw [List.mapM_cons]; exact .skip fun _ => .bind i fun _ v => .pure (List.forall_mem_cons.2 ⟨⟨_, .head _⟩, fun x m => (v x m).imp fun _ => .tail _⟩)
    exact forms_txs bs _ (List.forall_mem_append.2 ⟨fun x m => (h x m).imp_right (.imp fun _ => List.mem_append_left _),
      fun x m => ⟨n _ _ _ x2 x m, (k _ _ _ y3 x m).imp fun _ => List.mem_append_right _⟩⟩) v
theorem Play.Owns.split {V U T} {P : Play V U} {ω : Tape T} {o : Out V} {R ch w z e} (h : P.Owns ω o.c o.N ch w z e) (d : P.Ends ω o R) (p : ch ∈ parse o.c o.bs) :
    (P.Thf ω ∨ P.Broken ω) ∨ Asks o.c ch z e (.inl w) := by
  obtain ⟨f, n, nd, a, g⟩ := h
  refine or_iff_not_imp_left.2 fun no => ?_
  have u : ∀ i ∈ w.ins.map (·.1), ∀ f < 1024, i.nf o.c f ∉ ch.file o.c f := List.forall_mem_map.2 fun i m j l v => by
    obtain ⟨x, x1, x2⟩ := List.mem_flatMap.1 v
    obtain ⟨y, s, y'⟩ := forms_txs _ ⟨_, [], [], [], _⟩ nofun p x (List.mem_filter.1 x1).1
    obtain ⟨j, t⟩ := filed_shows x y _ l x2
    obtain ⟨q, q1, q2, q3⟩ | ⟨D, d1, d2⟩ := (a i m).2.2.2 _ y' j t
    · exact no (.inr ⟨o, R, d, fun _ q' => Option.some.inj (p.symm.trans q') ▸ ⟨f, .inr (.inr (.inr ⟨_, y', .inr (.inr ⟨q, q1, _, q2, fun k => q3 (by
        rw [← (k.2.2.2.2.2 _ (n ▸ List.mem_map_of_mem m) (j % 2) (by omega)).1.2 ((Nat.div_add_mod j 2).symm ▸ t)]; split <;> simp)⟩)⟩))⟩⟩)
    exact no (.inl ⟨o, R, d, fun _ q => Option.some.inj (p.symm.trans q) ▸ ⟨f, _, (a i m).1, _, n ▸ List.mem_map_of_mem m, (a i m).2.1, _, y', j, t, D, d1,
      fun p l => (d2 p l).imp_right (.imp_right fun ⟨u, r, k, e⟩ => ⟨_, r, k, u, rfl, e⟩)⟩⟩)
  exact g u (not_lt.1 fun l => no (.inr ⟨o, R, d, fun _ q => Option.some.inj (p.symm.trans q) ▸ ⟨f, .inl (n ▸ ⟨nd, fun i m =>
    let ⟨j, j1, j2⟩ := List.mem_map.1 m; let ⟨t, x, y⟩ := (a j j1).2.2.1; ⟨t, x, j2 ▸ y, fun f _ => u i m f⟩, l⟩)⟩⟩))
/-- The same tree, less some marks; these set nothing. -/
inductive Er : Q α → Q α → Prop
  | rfl {t} : Er t t
  | ask {p m k k'} : Option.bind m (·.put) = none → (∀ a, Er (k a) (k' a)) → Er (.ask p m k) (.ask p none k')
namespace Er
theorem bind {t t' : Q α} (h : Er t t') (f : α → Q β) : Er (t.bind f) (t'.bind f) := by
  induction h with
  | rfl => exact .rfl
  | ask a _ i => exact .ask a i
theorem step : ∀ (l : List Ans) {s s' : Ms α}, Er s.t s'.t → s'.g = s.g → s'.ms ⊆ s.ms → let u := l.foldl Ms.step s; let u' := l.foldl Ms.step s'
    Er u.t u'.t ∧ u'.g = u.g ∧ u'.ms ⊆ u.ms
  | [], _, _, a, b, c => ⟨a, b, c⟩
  | _ :: l, ⟨_, _, _⟩, ⟨_, _, _⟩, a, b, c => by
    cases b
    cases a with
    | rfl => exact step l .rfl (.refl _) (List.append_subset.2 ⟨List.subset_append_of_subset_left _ c, List.subset_append_right ..⟩)
    | ask _ i => exact step l (i _) (.refl _) (List.append_subset.2 ⟨List.subset_append_of_subset_left _ c, List.nil_subset _⟩)
theorem go {t t' : Q α} (h : Er t t') (l y) : (t'.go l fun _ => none) = .done y ↔ (t.go l fun _ => none) = .done y := by
  have := (step l (s := t.init) (s' := t'.init) h (.refl _) (List.Subset.refl _)).1
  rw [← go_step, ← go_step] at this
  replace : Er (t.go l fun _ => none) (t'.go l fun _ => none) := this
  generalize t.go l _ = a, t'.go l _ = b at this ⊢
  cases this; exacts [.rfl, ⟨nofun, nofun⟩]
variable {γ : Type} {e : β → Q γ}
theorem chain {a n} {k : Ans → Q γ} {k'} (x : Option.bind n (·.put) = none) (h : ∀ y, Er (k y) ((k' y).pg.play (·.u.elim0) e)) : ∀ j i f r c p d,
    Er (chainQ a n k j i f r c p d) ((chainQ a n k' j i f r c p d).pg.play (·.u.elim0) e)
  | 0, _, _, _, _, _, _ => .ask x h
  | j + 1, _, _, _, _, _, _ => .ask (.refl _) fun _ => chain x h j ..
theorem play {U} {D : Req U → (List Str → Q γ) → Q γ} {D'} {f : α → Q γ} {f'} (d : ∀ q k k', (∀ y, Er (k y) ((k' y).pg.play (·.u.elim0) e)) → Er (D q k) ((D' q k').pg.play (·.u.elim0) e))
    (h : ∀ x, Er (f x) ((f' x).pg.play (·.u.elim0) e)) : ∀ B : Pg U α, Er (B.play D f) ((B.play D' f').pg.play (·.u.elim0) e)
  | .out x => h x
  | .ask _ k => .ask (.refl _) fun a => play d h (k a)
  | .press q k => d q _ _ fun y => play d h (k y)
theorem press {U D hm z tn Y L} (q : Req U) (k : List Str → Q γ) (k') (h : ∀ y, Er (k y) ((k' y).pg.play (·.u.elim0) e)) :
    Er (press D 0 hm z tn Y L q k) ((press D 0 hm z tn Y L q k').pg.play (·.u.elim0) e) := by
  rw [press_eq, press_eq, pre, pre, if_pos (.refl _), if_pos (.refl _)]
  exact chain (.refl _) (fun _ => chain (.refl _) (fun _ => chain (.refl _) (fun _ => chain (.refl _) (fun _ => h _) ..) ..) ..) ..
end Er
theorem eff_id {V U T} (P : Play V U) {t} (h : Er P.t t) (b : t.Bare) (ω : Tape T) : P.eff ω = ω := funext fun j => by
  have : ∀ (l : List Ans) (s : Ms (Out V)), s.t.Bare → (l.foldl Ms.step s).t.Bare := fun l => by
    induction l with
    | nil => exact fun _ => id
    | cons a l i => rintro ⟨_ | _, _, _⟩ x; exacts [i _ trivial, i _ (x.2 _)]
  have x := (Er.step ((List.ofFn (P.eff ω)).take j) (s := P.t.init) (s' := t.init) h rfl (List.Subset.refl _)).1
  have y := this ((List.ofFn (P.eff ω)).take j) t.init b
  rw [P.eff_eq, Play.put, P.next_eq, Play.st]
  generalize Ms.t (List.foldl _ P.t.init _) = u, Ms.t (List.foldl _ t.init _) = v at x y
  refine (congrArg (mix · _) ?_).trans (mix_none _)
  cases x with
  | rfl => cases u; exacts [rfl, y.1 ▸ rfl]
  | ask a _ => exact a
theorem P_pre {n m} (h : n ≤ m) (E : Tape n → Prop) : (U (Tape m)).P (fun ω => E fun j => ω (j.castLE h)) = (U (Tape n)).P E := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Law.P, ← E_equiv (Fin.appendEquiv n d), E_pair]
  exact Law.E_congr _ fun a => (Law.E_congr _ fun b => congrArg (ind <| E ·) (funext fun j => Fin.append_left a b j)).trans (Law.E_const _ _)
theorem Pr_mix {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] {E F G : A × B → Prop} {x}
    (h : ∀ a, (Pr fun b => E (a, b)) ≤ (Pr fun b => F (a, b)) + (x + Pr fun b => G (a, b))) : Pr E ≤ Pr F + (x + Pr G) := by
  simp only [Pr, mean_eq _ (inferInstance : Fintype B)] at h
  rw [Pr_two, Pr_two, Pr_two, ← Law.E_const (U A) x, ← Law.E_add, ← Law.E_add]
  exact Law.E_mono _ h
variable {W : Warden} {n : ℕ} (X : World W n)
theorem zero_eq (r k σ) : X.zero r k σ = X.play 0 r k σ := rfl
attribute [local irreducible] press
theorem zero_pr {S} (h : X.T ≤ S) (E) : X.pr 0 E = Pr fun x : (World.Keys n × (Req n → Luck)) × Coin × Tape S => E (X.zero x.2.1 x.1.1 x.1.2) fun j => x.2.2 (j.castLE h) := by
  have e0 : ∀ r k σ (ω : Tape X.T), (X.play 0 r k σ).eff ω = ω := fun r k σ => eff_id _ (t := (X.play 0 r k σ).t.pg.play (·.u.elim0) .done)
    (.ask rfl fun _ => by
      refine .play (·.u.elim0) (fun _ => ?_) _
      iterate 2 refine .play (fun _ => Er.press _) (fun _ => ?_) _
      exact .rfl) (play_bare (fun _ => by exact trivial) _)
  simp only [X.pr_eq, e0, zero_eq]
  rw [Pr_two, E_pair, Law.E_comm]
  refine Law.E_congr _ fun k => (Law.E_comm ..).trans (Law.E_congr _ fun σ => ?_)
  rw [Law.P, E_pair]
  exact Law.E_congr _ fun r => (P_pre h _).symm
theorem zero_er (E : Coin → Out W.1 → Pg 0 Tip) (k σ) : ∃ Z : Pg 0 (Cfg × W.Files × (Coin → Pg 0 Tip)), ∀ r, Er ((X.zero r k σ).t.bind fun o => (E r o).play (·.u.elim0) fun a => Q.done (o.c, o.files, a))
    (Z.play (·.u.elim0) fun (c, fl, B) => (B r).play (·.u.elim0) fun o => .done (c, fl, o)) := by
  refine ⟨(Q.ask [] none fun _ => X.Z.play (·.u.elim0) fun z => (z.2 (World.Yn 0 k)).play (World.dv 0 W k σ z.1) fun y => Q.done (y.1, y.2.1.1, fun r =>
    ((y.2.2 r).play (World.dv 0 W k σ z.1) fun o => (E r ⟨y.1, y.2.1, o.1, o.2⟩).play (·.u.elim0) .done).pg)).pg, fun r => ?_⟩
  rw [zero_eq]
  refine .ask rfl fun _ => ?_
  rw [Pg.play_bind (P' := (·.u.elim0)) fun q => q.u.elim0]
  refine .play (·.u.elim0) (fun z => ?_) _
  rw [World.rest, Pg.play_bind (P := World.dv 0 W k σ z.1) (P' := World.dv 0 W k σ z.1) fun _ _ => press_bind ..]
  refine .play (fun _ => Er.press _) (fun y => ?_) _
  rw [Pg.play_bind (P := World.dv 0 W k σ z.1) (P' := World.dv 0 W k σ z.1) fun _ _ => press_bind ..]
  refine .play (fun _ => Er.press _) (fun o => ?_) _
  refine .play (·.u.elim0) (fun _ => ?_) _
  exact .rfl
theorem Er.plays {V m m' S} {P : Play V m} {P' : Play V m'} (h : Er P.t P'.t) (r : P'.r = P.r) (ω : Tape S) :
    P'.G ω S = P.G ω S ∧ (∀ o R, P'.Ends ω o R → P.Ends ω o R) ∧ ∀ n, P'.Marks ω n → P.Marks ω n := by
  have s := (step (List.ofFn ω) (s := P.t.init) (s' := P'.t.init) h (.refl _) (List.Subset.refl _)).2
  have g : P'.G ω S = P.G ω S := by rw [P.G_st ω S le_rfl, P'.G_st ω S le_rfl, Play.take_all]; exact s.1
  exact ⟨g, fun o R e => ⟨(h.go _ _).1 e.1, r ▸ g ▸ e.2⟩, fun n x => (P.marks_iff ω n).2 (((P'.marks_iff ω n).1 x).imp fun _ y => s.2 y)⟩
attribute [local irreducible] Play.G List.ofFn Pr World.zero Play.Ends Play.Marks Q.go Q.bind in
theorem frees {Y : Host W} (b : Bounds W) (th : Thaws W Y) : Frees W Y := by
  intro n X E L T h S p d
  refine (fun x => ⟨x, fun M m u v w y => x.trans (BoundCorollaries.two X b m u v w y fun _ _ => id)⟩) (sub_le_iff_le_add.2 ?_)
  rw [zero_pr X (S := S) (h.trans le_self_add)]
  refine Pr_mix fun ⟨k, σ⟩ => ?_
  obtain ⟨Z, er⟩ := zero_er X (E · k) k σ
  have z : ∀ r, (X.zero r k σ).r = r := fun r => by unfold World.zero; rfl
  have v := fun r (ω : Tape S) => Er.plays (P := ⟨r, (X.zero r k σ).Y, _⟩) (P' := ⟨r, (nofun : Fin 0 → Str), _⟩) ((er r).bind (Y.next L)) rfl ω
  refine (Pr_or ?_).trans (add_le_add le_rfl ((th Z L T).trans (add_le_add le_rfl (Pr_le ?_))))
  · rintro ⟨r, ω⟩ ⟨c, fl, a, e2, ch, e4, w, e5, g1, g2, ⟨N, R, e1, g4⟩, g5⟩
    replace e5 := Sum.getLeft?_eq_some_iff.1 e5
    exact (Play.Owns.split (o := ⟨c, fl, a.bs, N⟩) g4 e1 e4).imp_right fun G => ⟨c, fl, a, ((er r).go _ _).2 e2, ch, e4, fun y m => (congrFun (v r ω).1 _).trans (g1 y m), z r ▸ g2,
      by rw [e5]; exact G, fun ⟨o, R, x, ch', y, u⟩ => g5 ⟨o, R, (v r ω).2.1 _ _ x, ch', y, by rwa [e5] at u⟩⟩
  · rintro ⟨r, ω⟩ ⟨c, fl, a, e2, ch, e4, w, e5, g⟩
    exact ⟨c, fl, a, ((er r).go _ _).1 e2, ch, e4, w, e5, g.mono fun _ => .imp_right (.imp_left (.imp fun _ => .imp_left ((v r ω).2.2 _)))⟩
end ByteValidator
#print axioms ByteValidator.frees
