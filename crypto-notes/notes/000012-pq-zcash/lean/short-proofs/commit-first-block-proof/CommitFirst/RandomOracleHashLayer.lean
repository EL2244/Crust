import CommitFirst.RoundSoundnessFollow
/-! The hash layer with G random: an accepted record walks a safe schedule and opens the log's tables. -/
set_option autoImplicit false
set_option linter.deprecated false
namespace CommitFirst.ByteVerifier
open TerminalVerifier (F D4)
open SampledLists UniformProbability
theorem tg_nat (a k j i u) : (tg a k j i u).toNat = i % 2 ^ 32 + 2 ^ 32 * (j % 4096 + 4096 * (k % 16 + 16 * (a % 16 + 16 * (u % 4 + 16)))) := by
  rw [tg, Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
theorem tg_sq {a k j i u} : sqT (tg a k j i u) ↔ k % 16 = 4 ∨ k % 16 = 14 ∨ 2 ≤ u % 4 := by rw [sqT, tg_nat]; omega
def Rs.ok (r : Rs) : Prop := (r.sk = 4 ∨ r.sk = 14) ∧ r.n ≤ 40000 ∧ r.g ≤ 64
variable {lane : ℕ} {ε : ℚ}
theorem tag_sq {r : Rs} (h : r.ok) (s j) : sqT (r.tag lane s j) := by have := h.1; rw [Rs.tag]; split <;> rw [tg_sq] <;> omega
theorem tg_inj {a k j i u k' j' i' u'} (h : tg a k j i u = tg a k' j' i' u') : k % 16 = k' % 16 ∧ j % 4096 = j' % 4096 ∧ u % 4 = u' % 4 := by
  have := congrArg UInt64.toNat h; rw [tg_nat, tg_nat] at this; omega
theorem tag_inj {r : Rs} (h : r.ok) {s j k} (a : j < 12290) (b : k < 12290) (e : r.tag lane s j = r.tag lane s k) : j = k := by
  have := h.1; unfold Rs.tag at e; split_ifs at e <;> have := tg_inj e <;> omega
def sqv (c : C2) (t : UInt64) : Out := if h : sqT t then c ⟨t, h⟩ else default
def eO4 : Out ≃ (Fin 4 → F) := ⟨fun o k => o.f k, fun f => ⟨⟨(f 0).lo, (f 0).hi, (f 1).lo, (f 1).hi⟩, ⟨(f 2).lo, (f 2).hi, (f 3).lo, (f 3).hi⟩⟩,
  fun _ => rfl, fun f => funext fun k => by fin_cases k <;> rfl⟩
theorem Pr_low {g} (h : g ≤ 64) : Pr (fun a : F => low g a.lo) ≤ 1 / 2 ^ g := by
  refine (Pr_equiv eF fun c => low g c.1).le.trans ((TerminalLayers.Pr_fst fun c => low g c).trans ?_)
  unfold Pr; rw [card64, div_le_div_iff₀ (by positivity) (by positivity)]; norm_cast
  obtain ⟨k, e⟩ := Nat.exists_eq_add_of_le h
  refine le_trans (Nat.mul_le_mul_right _ ((Finset.card_le_card_of_injOn (t := .range (2 ^ k)) (·.toNat / 2 ^ g) (fun a _ => ?_) fun a x b y z => ?_).trans_eq
    (Finset.card_range _))) (by rw [← pow_add, add_comm, ← e, one_mul])
  · exact Finset.mem_coe.2 (Finset.mem_range.2 (Nat.div_lt_of_lt_mul (by rw [← pow_add, ← e]; exact a.toNat_lt)))
  · simp only [low, Finset.coe_filter, Finset.mem_univ, true_and, decide_eq_true_eq, Set.mem_setOf_eq] at x y z
    exact UInt64.toNat_inj.1 (by rw [← Nat.div_add_mod a.toNat (2 ^ g), ← Nat.div_add_mod b.toNat (2 ^ g), x, y, z])
theorem coin_pr {r : Rs} (h : r.ok) (s) (p : A → Prop) :
    Pr (fun c : Cell => low r.g c.1.e.c ∧ p (coins r c.1 ((r.tags lane s).map (sqv c.2)))) ≤ Pr (fun x : r.Co => p (.ofFn x)) / 2 ^ r.g := by
  classical
  let q : Option (Fin (8 + r.n)) → Option {t // sqT t} × Fin 4 := fun i => i.elim (none, 3) fun i =>
    if i.1 = 0 then (none, 2) else (some ⟨_, tag_sq (lane := lane) h s (cix i / 4)⟩, ⟨cix i % 4, by omega⟩)
  have i : q.Injective := by
    rintro (_ | ⟨a, x⟩) (_ | ⟨b, y⟩) e <;> simp only [q, Option.elim] at e <;> try split_ifs at e
    any_goals first | rfl | (cases e; done) | (refine congrArg _ (Fin.ext ?_); dsimp only; omega)
    have u := h.1; have v := h.2.1
    simp only [Prod.mk.injEq, Option.some.injEq, Subtype.mk.injEq, Fin.mk.injEq] at *
    rename_i e; have := tag_inj h (by unfold cix; split <;> omega) (by unfold cix; split <;> omega) e.1
    have := e.2; clear e q; unfold cix at *; split_ifs at * <;> omega
  have := ((Bal.bij ((Equiv.piOptionEquivProd (β := fun _ => Out)).symm.trans ((Equiv.arrowCongr (.refl _) eO4).trans (Equiv.curry _ _ _).symm)).bijective).comp (.res i)).comp
    (.bij (Equiv.piOptionEquivProd (β := fun _ => F)).bijective) fun y => low r.g y.1.lo ∧ p (.ofFn y.2)
  refine le_trans (le_trans (Pr_mono fun c x => ⟨x.1, ?_⟩) this) ?_
  rotate_left
  · convert x.2; refine congrArg _ (funext fun i => ?_)
    have : cix i / 4 < 2 + 3 * ((r.n + 9) / 10) := by have := i.2; unfold cix; split <;> omega
    show (Option.rec c.1 c.2 (q (some i)).1 : Out).f (q (some i)).2 = _
    by_cases z : i.1 = 0 <;> simp only [q, Option.elim, z, if_true, if_false] <;> simp [Rs.tags, this, sqv, tag_sq h]
  · rw [Pr_eq_Ex, Ex_prod]; simp only [← Pr_eq_Ex]
    refine (Ex_mono (g := fun a => Pr (fun x : r.Co => p (.ofFn x)) * if low r.g a.lo = true then 1 else 0) fun a => ?_).trans ?_
    · by_cases z : low r.g a.lo <;> simp [z, Pr_false]
    · rw [Ex_mul, div_eq_mul_one_div]; gcongr; exacts [Pr_nonneg _, by convert Pr_low h.2.2; rw [Pr_eq_Ex]; congr!]

def Lane4.at (d : D4) (k : ℕ) : UInt64 := if k = 0 then d.a else if k = 1 then d.b else if k = 2 then d.c else d.d
def flat (l : List D4) (w : ℕ) : Ln := .ofFn (n := w) fun i => Lane4.at (l.getD (i / 4) {}) (i % 4)
theorem flat_eq (m : Ln) {n N w} (h : w ≤ 4 * n) (h' : 4 * n ≤ N) : flat ((List.range n).map fun j => d4 (pad m N) (4 * j)) w = pad m w := congrArg _ (funext fun ⟨i, e⟩ => by
  have k : ∀ j < N, (pad m N)[j]! = m.getD j 0 := fun j x => by simp [pad, x]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (show i / 4 < n by omega), Option.map_some, Option.getD_some, Lane4.at, d4]
  split_ifs <;> rw [k _ (by omega)] <;> congr 1 <;> omega)
theorem pairs {β} (f : ℕ → β) (o) : ∀ n, ((List.range n).flatMap fun h => [f (8 * h + o), f (8 * h + o + 4)]) = (List.range (2 * n)).map fun j => f (4 * j + o)
  | 0 => rfl
  | n + 1 => by rw [List.range_succ, List.flatMap_append, pairs f o n, mul_add, List.range_succ, List.range_succ]; simp; constructor <;> congr 1 <;> omega
/-- the place in the schedule: rounds left, round and step numbers, windows read, goal -/
structure Pos where (l : List Rs) (i s : ℕ) (w : List (D4 × Tm)) (P : Tr → Prop)
def Pos.dead : Pos := ⟨[], 0, 0, [], fun _ => True⟩
variable (lane ε)
def Pos.fin (r : Rs) (l : List Rs) (i s : ℕ) (P : Tr → Prop) (w : List (D4 × Tm)) (c : Cell) : Pos := if low r.g c.1.e.c then ⟨l, i + 1, s + r.k, [], fun τ =>
  At τ i (flat (w.map (·.1)) r.w) (fun j => (w.map (·.2)).getD j .leaf) (coins r c.1 ((r.tags lane (s + r.k)).map (sqv c.2))) → P τ⟩ else .dead
def Pos.nx : Pos → List (D4 × Tm) → Cell → Pos
  | ⟨[], _, _, _, P⟩, _, _ => ⟨[], 0, 0, [], P⟩
  | ⟨r :: l, i, s, w, P⟩, b, c => if (w ++ b).length < 4 * r.k then ⟨r :: l, i, s, w ++ b, P⟩ else .fin lane r l i s P (w ++ b) c
def Pos.Safe (σ : Pos) : Prop := (∀ r ∈ σ.l, r.ok) ∧ HB ε σ.l σ.i σ.P
variable (root : D4 → Pos)
def pos : Tm → Pos
  | .leaf => .dead
  | .node z c a l r => (if z.t = tg lane 1 0 0 0 then root z.cv else pos a).nx lane [(z.l, l), (z.r, r)] c
variable {lane ε root}
theorem dead_safe : Pos.dead.Safe ε := ⟨nofun, fun _ => trivial⟩
theorem Pos.Safe.nx (e : 0 ≤ ε) : ∀ {σ : Pos}, σ.Safe ε → ∀ b, Pr (fun c => ¬ (σ.nx lane b c).Safe ε) ≤ ε
  | ⟨[], _, _, _, _⟩, h, _ => by rwa [Pr_false fun _ n => n h]
  | ⟨r :: l, i, s, w, P⟩, h, b => by
    simp only [Pos.nx]; split
    · rwa [Pr_false fun _ n => n h]
    refine (Pr_mono fun c n => ?_).trans ((coin_pr (lane := lane) (h.1 r (.head _)) (s + r.k) fun c => ¬ HB ε l (i + 1) fun τ => At τ i _ _ c → P τ).trans
      (div_le_of_le_mul₀ (by positivity) e (h.2 (flat ((w ++ b).map (·.1)) r.w) fun j => ((w ++ b).map (·.2)).getD j .leaf)))
    rw [Pos.fin] at n; split at n
    exacts [⟨‹_›, fun k => n ⟨fun r x => h.1 r (.tail _ x), k⟩⟩, (n dead_safe).elim]

variable {α β : Type} (G : In → Out) (L : Lg)
/-- the run's calls are in L -/
def OP.In : OP α → Prop
  | .ret _ => True
  | .ask z k => (z.sq ∨ (z, cel G z) ∈ L) ∧ (k (G z)).In
variable {G L}
theorem log_in : ∀ (p : OP α) (L : Lg), (∀ e ∈ L, e.2 = cel G e.1) → L ⊆ p.log G L ∧ p.In G (p.log G L)
  | .ret _, _, _ => ⟨fun _ => id, trivial⟩
  | .ask z k, L, h => by
    rw [OP.log, OP.In]; split <;> rename_i c
    · have := log_in (k (G z)) L h
      exact ⟨this.1, c.imp_right fun c => have ⟨e, a, b⟩ := List.mem_map.1 c; this.1 (by rw [← b, ← h e a]; exact a), this.2⟩
    · have := log_in (k (G z)) ((z, cel G z) :: L) (List.forall_mem_cons.2 ⟨rfl, h⟩)
      exact ⟨fun _ x => this.1 (.tail _ x), .inr (this.1 (.head _)), this.2⟩
theorem in_bind {f : α → OP β} : ∀ {p : OP α}, (p.bind f).In G L → (f (p.run G)).In G L
  | .ret _, h => h
  | .ask _ k, h => in_bind (p := k _) h.2
theorem run_bind {f : α → OP β} : ∀ p : OP α, (p.bind f).run G = (f (p.run G)).run G
  | .ret _ => rfl
  | .ask _ k => run_bind (k _)
theorem bind_assoc {γ} (f : α → OP β) (g : β → OP γ) : ∀ p : OP α, (p.bind f).bind g = p.bind fun a => (f a).bind g
  | .ret _ => rfl
  | .ask _ k => congrArg _ (funext fun c => bind_assoc f g (k c))
abbrev Bl := UInt64 × D4 × D4
variable (G L)
def wk : List Bl → Out → Out
  | [], o => o | b :: l, o => wk l (G ⟨b.1, o.d, b.2.1, b.2.2⟩)
def tw : List Bl → Out → Tm → Tm
  | [], _, a => a | b :: l, o, a => let z := ⟨b.1, o.d, b.2.1, b.2.2⟩; tw l (G z) (.node z (cel G z) a (unf L z.l) (unf L z.r))
variable {G L} {S : Tm → Prop}
theorem walk_run (k : Out → OP β) : ∀ l o, (walk k l o).run G = (k (wk G l o)).run G
  | [], _ => rfl | _ :: l, _ => walk_run k l _
theorem walk_in (g : Good S L) {k : Out → OP β} : ∀ l o, (∀ b ∈ l, ¬ sqT b.1) → (walk k l o).In G L → (k (wk G l o)).In G L ∧ unf L (wk G l o).d = tw G L l o (unf L o.d)
  | [], _, _, h => ⟨h, rfl⟩
  | b :: l, o, n, h => by
    have := walk_in g l _ (fun b x => n b (.tail _ x)) h.2
    rwa [show unf L (G _).d = _ from g.unf_eq _ (h.1.resolve_left fun x => n b (.head _) x.1)] at this
theorem sqz_run (st) (k : List Out → OP β) : ∀ l a, (sqz st k l a).run G = (k (a.reverse ++ l.map fun t => G ⟨t, st, fil 0, fil 8⟩)).run G ∧
    ((sqz st k l a).In G L → (k (a.reverse ++ l.map fun t => G ⟨t, st, fil 0, fil 8⟩)).In G L)
  | [], _ => by simp [sqz]
  | t :: l, a => by have := sqz_run st k l (G ⟨t, st, fil 0, fil 8⟩ :: a); simp only [List.reverse_cons, List.append_assoc] at this; exact ⟨this.1, fun h => this.2 h.2⟩
def wn (L : Lg) (l : List Bl) : List (D4 × Tm) := (l.flatMap fun b => [b.2.1, b.2.2]).map fun d => (d, unf L d)
theorem pos_tw {r l i s P} : ∀ (bl : List Bl) b o a w, (if b.1 = tg lane 1 0 0 0 then root o.d else pos lane root a) = ⟨r :: l, i, s, w, P⟩ → (∀ x ∈ bl, x.1 ≠ tg lane 1 0 0 0) →
    w.length + 2 * bl.length + 2 = 4 * r.k → pos lane root (tw G L (b :: bl) o a) =
      .fin lane r l i s P (w ++ wn L (b :: bl)) (wk G (b :: bl) o, fun t => G ⟨t.1, (wk G (b :: bl) o).d, fil 0, fil 8⟩)
  | [], b, o, a, w, h, _, n => by simp only [tw, pos, h, Pos.nx]; rw [if_neg (by simp at n ⊢; omega)]; rfl
  | c :: bl, b, o, a, w, h, u, n => by
    rw [tw, pos_tw bl c _ _ (w ++ wn L [b]) (by rw [if_neg (u c (.head _))]; simp only [pos, h, Pos.nx]; rw [if_pos (by simp at n ⊢; omega)]; rfl)
      (fun x y => u x (.tail _ y)) (by simp [wn] at n ⊢; omega)]
    simp [wn, wk]
/-- the term under window j of a message -/
def nmOf (L : Lg) (r : Rs) (m : Ln) (j : ℕ) : Tm := if j < 4 * r.k then unf L (d4 (pad m (16 * r.k)) (4 * j)) else .leaf
/-- the chain as a function -/
def chP (G : In → Out) (lane : ℕ) : List (Rs × Ln × ℕ) → ℕ → D4 → Option (List (D4 × A))
  | [], _, _ => some []
  | x :: l, s, st => let o := wk G (x.1.blks lane s x.2.1 x.2.2) ⟨st, {}⟩
    if low x.1.g o.e.c then (chP G lane l (s + x.1.k) o.d).map ((o.d, coins x.1 o ((x.1.tags lane (s + x.1.k)).map fun t => G ⟨t, o.d, fil 0, fil 8⟩)) :: ·) else none
theorem chain_run (k : _ → OP β) : ∀ l s st a, (chain lane k l s st a).run G = (k ((chP G lane l s st).map (a.reverse ++ ·))).run G
  | [], _, _, _ => by simp [chain, chP]
  | x :: l, s, st, a => by
    rw [chain, walk_run, chP]; split; swap; · rfl
    rw [(sqz_run (L := []) ..).1, chain_run k l]; simp [Function.comp_def]
theorem k_pos (r : Rs) : 0 < r.k ∧ r.w ≤ 16 * r.k := by unfold Rs.k; omega
theorem chain_in (g : Good (fun t => (pos lane root t).Safe ε) L) {k : _ → OP β} : ∀ (l : List (Rs × Ln × ℕ)) s st a i P, (chain lane k l s st a).In G L →
    s + (l.map (·.1.k)).sum ≤ 4096 → (if s = 0 then root st else pos lane root (unf L st)) = ⟨l.map (·.1), i, s, [], P⟩ → Pos.Safe ε ⟨l.map (·.1), i, s, [], P⟩ →
    ∀ b ∈ chP G lane l s st, (k (some (a.reverse ++ b))).In G L ∧ ∀ τ, (∀ j x, l[j]? = some x → At τ (i + j) (pad x.2.1 x.1.w) (nmOf L x.1 x.2.1) b[j]!.2) → P τ
  | [], _, _, _, _, _, h, _, _, u, _, e => by cases e; exact ⟨by simpa [chain] using h, fun τ _ => u.2 τ⟩
  | ⟨r, m, nn⟩ :: l, s, st, a, i, P, h, n, e, u, b, x => by
    have kp := k_pos r
    simp only [List.map_cons, List.sum_cons] at n e u
    obtain ⟨h, t⟩ := walk_in g _ _ (by simp only [Rs.blks, List.forall_mem_map, tg_sq]; omega) h
    rw [chP] at x; dsimp only at x h t; split at x; swap; · cases x
    rename_i lo; rw [if_pos lo] at h
    replace x := Option.map_eq_some_iff.1 x; obtain ⟨b, x, rfl⟩ := x
    obtain ⟨c, bl, z⟩ := List.exists_cons_of_length_pos (l := r.blks lane s m nn) (by simp [Rs.blks]; omega)
    have z' := z
    rw [Rs.blks, show 2 * r.k = 2 * r.k - 1 + 1 by omega, List.range_succ_eq_map, List.map_cons, List.cons.injEq] at z'
    have q := pos_tw (G := G) (L := L) bl c ⟨st, {}⟩ (unf L st) [] ((if_congr (by rw [← z'.1, ← UInt64.toNat_inj, tg_nat, tg_nat]; split <;> omega) rfl rfl).trans e)
      (by simp only [← z'.2, List.forall_mem_map, List.mem_range, ne_eq, ← UInt64.toNat_inj, tg_nat]; omega) (by simp [← z'.2]; omega)
    rw [← z, ← t, Pos.fin, if_pos lo] at q
    have := chain_in g l _ _ _ _ _ ((sqz_run ..).2 h) (by omega) ((if_neg (by omega)).trans q) (q ▸ g.all dead_safe _) b x
    refine ⟨by simpa using this.1, fun τ v => this.2 τ (fun j y w => by simpa [Nat.add_assoc, Nat.add_comm 1] using v (j + 1) y w) ?_⟩
    have w : ((r.blks lane s m nn).flatMap fun b => [b.2.1, b.2.2]) = (List.range (4 * r.k)).map fun j => d4 (pad m (16 * r.k)) (4 * j) := by
      rw [Rs.blks, List.flatMap_map]; exact (pairs (d4 _) 0 _).trans (by rw [← mul_assoc]; rfl)
    convert v 0 _ rfl using 1
    · simp only [wn, w, List.nil_append, List.map_map, Function.comp_def]; exact flat_eq m (by omega) (by omega)
    · funext j; by_cases y : j < 4 * r.k <;> simp [wn, w, nmOf, y]
    · exact congrArg _ (List.map_congr_left fun t y => by obtain ⟨j, -, rfl⟩ := List.mem_map.1 y; exact dif_pos (tag_sq (u.1 r (.head _)) _ _))

def down (x : ℕ) : ℕ → Tm → Tm
  | 0, t => t | h + 1, .node _ _ _ l r => down x h (if x.testBit h then r else l) | _, .leaf => .leaf
def rdc : ℕ → Tm → Option (List D4)
  | 0, .node z _ _ _ _ => some [z.cv, z.l, z.r] | n + 1, .node z _ a _ _ => (rdc n a).map (· ++ [z.l, z.r]) | _, .leaf => none
/-- column x (w lanes) of the tree of depth d under t -/
def tb (t : Tm) (d w x : ℕ) : Option Ln := (rdc (max 1 ((w + 3) / 8) - 1) (down x d t)).map (flat · w)
theorem rdc_tw : ∀ (l : List Bl) o a n v, rdc n a = some v → rdc (n + l.length) (tw G L l o a) = some (v ++ l.flatMap fun b => [b.2.1, b.2.2])
  | [], _, _, _, _, h => by simpa [tw]
  | b :: l, o, a, n, v, h => by rw [tw, List.length_cons, ← Nat.add_assoc, Nat.add_right_comm, rdc_tw l _ _ (n + 1) _ (by rw [rdc, h]; rfl)]; simp
theorem climb_in (g : Good S L) {k : D4 → OP β} {id x} : ∀ l h a, (climb lane k id x l h a).In G L →
    ∃ b, (k b).In G L ∧ (climb lane k id x l h a).run G = (k b).run G ∧ down x (h + l.length) (unf L b) = down x h (unf L a)
  | [], _, a, u => ⟨a, u, rfl, rfl⟩
  | c :: l, h, a, u => by
    obtain ⟨b, p, q, r⟩ := climb_in g l _ _ u.2
    refine ⟨b, p, q, ?_⟩
    rw [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm, r, show unf L (G _).d = _ from g.unf_eq _ (u.1.resolve_left fun y => by simpa [node, tg_sq] using y.1), down]
    simp only [node]; split <;> rfl
theorem opens_in (g : Good S L) {f : Bool → β} : ∀ l, (opens lane (fun b => .ret (f b)) l).In G L → (opens lane (fun b => .ret (f b)) l).run G ≠ f false →
    (opens lane (fun b => .ret (f b)) l).run G = f true ∧ ∀ o ∈ l, tb (unf L o.top) o.path.length o.w o.x = some (pad o.col o.w)
  | [], _, _ => ⟨rfl, nofun⟩
  | o :: l, h, n => by
    obtain ⟨h, t⟩ := walk_in g _ _ (by simp only [colB, List.forall_mem_map, tg_sq]; intro _ _; split <;> omega) h
    obtain ⟨b, p, q, r⟩ := climb_in g _ _ _ h
    rw [opens, leaf, walk_run, q] at n ⊢
    split at p; swap; · rw [if_neg ‹_›] at n; exact (n rfl).elim
    rw [if_pos ‹_›] at n ⊢; subst b
    refine (opens_in g l p n).imp_right fun y => List.forall_mem_cons.2 ⟨?_, y⟩
    obtain ⟨c, bl, z⟩ := List.exists_cons_of_length_pos (l := colB lane o.id o.x o.w o.col) (by simp [colB])
    have y := congrArg List.length z
    have w := congrArg (List.flatMap fun b => [b.2.1, b.2.2]) z
    rw [colB, List.flatMap_map, show List.flatMap _ _ = _ from pairs (d4 _) 4 _] at w
    simp only [colB, List.length_map, List.length_range, List.length_cons] at y
    rw [Nat.zero_add] at r
    rw [tb, r, down, t, z, tw, y, Nat.add_sub_cancel, ← Nat.zero_add bl.length, rdc_tw _ _ _ _ _ rfl, Option.map_some,
      ← flat_eq o.col (w := o.w) (n := 2 * max 1 ((o.w + 3) / 8) + 1) (N := 8 * max 1 ((o.w + 3) / 8) + 4) (by omega) (by omega), List.range_succ_eq_map, List.map_cons, List.map_map]
    exact congrArg (fun l => some (flat l o.w)) (List.cons_eq_cons.2 ⟨by simp [d4, pad], w.symm⟩)
theorem Good.top : ∀ {L}, Good S L → Good (fun _ => True) L
  | [], _ => trivial | _ :: _, g => ⟨g.1.top, g.2.1, g.2.2.1, trivial⟩
theorem pad_pad (m : Ln) (n) : pad (pad m n) n = pad m n := congrArg _ (funext fun i => by simp [pad])
/-- what the run read, drew, and what the log L holds under its messages -/
def trOf (s : Sh) (L : Lg) (R : Rec) (a : List (D4 × A)) : Tr :=
  (⟨((msgs s R).map (·.2.1)).toArray, (a.map (·.2)).toArray⟩, fun i => ((msgs s R)[i]?).elim (fun _ => .leaf) fun x => nmOf L x.1 x.2.1)
theorem msgs_fst (s : Sh) (R) : (msgs s R).map (·.1) = s.rounds := by ext i; simp [msgs, Function.comp_def]
theorem nm_top {s : Sh} {R a i r j} (h : s.rounds[i]? = some r) (l : 4 * j + 4 ≤ r.w) : (trOf s L R a).2 i j = unf L (d4 (trOf s L R a).1.M[i]! (4 * j)) := by
  have := k_pos r
  have k : ∀ (m : Ln) (e), e < 16 * r.k → (pad m (16 * r.k))[e]! = m[e]! := fun m e x => by simp [pad, x, getElem!_def]; cases m[e]? <;> rfl
  simp (disch := omega) [trOf, msgs, h, nmOf, show j < 4 * r.k by omega, d4, k]
variable (e : 0 ≤ ε) (Adm : D4 → Prop) (img : D4 → Sh) (f : D4 → Tx → Array Ln → ℕ) (P : D4 → Tr → Prop)
  (safe : ∀ c, Adm c → (img c).lane = lane ∧ (∀ r ∈ (img c).rounds, r.ok) ∧ ((img c).rounds.map (·.k)).sum ≤ 4096 ∧ HB ε (img c).rounds 0 (P c))
include e safe
/-- **The hash layer.**  G uniform on all points; a menu (Adm, img, f, P) fixed before G; W any program: every record accepted inside W's log -/
theorem log_rom2 (W : OP α) {Q : ℕ} (d : W.Dep Q) : Pr (fun G => let L := W.log G []
      ¬ (Good (fun _ => True) L ∧ ∀ c R, Adm c → (check (img c) c (f c) R).In G L → (check (img c) c (f c) R).run G = 0 → ∃ a ∈ chP G lane (msgs (img c) R) 0 c, let τ := trOf (img c) L R a
        P c τ ∧ f c τ.1 R.col = 0 ∧ range (img c) τ.1 ∧ ∀ o ∈ ops (img c) R τ.1, tb (unf L o.top) o.path.length o.w o.x = some (pad o.col o.w))) ≤
      Q * (ε + (2 * Q + 1) / 2 ^ 256) := by
  classical
  let root : D4 → Pos := fun c => if Adm c then ⟨(img c).rounds, 0, 0, [], P c⟩ else .dead
  have rs : ∀ c, (root c).Safe ε := fun c => by
    unfold root; split; exacts [⟨(safe c ‹_›).2.1, (safe c ‹_›).2.2.2⟩, dead_safe]
  refine (Pr_mono fun G n g => n ⟨g.top, fun c R ad i r => ?_⟩).trans (log_goodUniform (S := fun t => (pos lane root t).Safe ε) e dead_safe
    (fun z a l r h => Pos.Safe.nx e (by split; exacts [rs _, h]) _) W d)
  clear n; generalize W.log G [] = L at *
  obtain ⟨l, -, n, -⟩ := safe c ad
  have k : root c = ⟨(msgs (img c) R).map (·.1), 0, 0, [], P c⟩ := by rw [msgs_fst]; exact if_pos ad
  rw [check, l] at i r; rw [chain_run] at r
  rcases h : chP G lane (msgs (img c) R) 0 c with _ | a <;> rw [h] at r; · cases r
  obtain ⟨u, v⟩ := chain_in g _ _ _ _ 0 (P c) i (by rw [← msgs_fst _ R, List.map_map] at n; rw [Nat.zero_add]; exact n) k (k ▸ rs c) a h
  simp only [List.reverse_nil, List.nil_append, Option.map_some] at u r
  split at r; swap; · cases r
  rename_i y; replace u := (if_pos y) ▸ u
  have := opens_in g (f := fun ok => if ok then f c _ R.col else 3) _ u (by rw [r]; simp)
  refine ⟨a, rfl, v _ fun j x w => ⟨?_, by simp [trOf, w], ?_⟩, this.1.symm.trans r, y.2.2, this.2⟩
  · simp only [trOf, Nat.zero_add, List.getElem!_toArray, List.getElem!_eq_getElem?_getD, List.getElem?_map, w, Option.map_some, Option.getD_some]
    simp only [msgs, List.getElem?_mapIdx, Option.map_eq_some_iff] at w
    obtain ⟨_, -, rfl⟩ := w; exact (pad_pad ..).symm
  · simp only [trOf, Nat.zero_add, List.getElem!_toArray, List.getElem!_eq_getElem?_getD, List.getElem?_map]; cases a[j]? <;> rfl
theorem log_romG (W : OP α) {Q : ℕ} (d : W.Dep Q) : Pr (fun G => let L := W.log G []
      ¬ (Good (fun _ => True) L ∧ ∀ c R, Adm c → (check (img c) c (f c) R).In G L → (check (img c) c (f c) R).run G = 0 → ∃ a ∈ chP G lane (msgs (img c) R) 0 c, let τ := trOf (img c) L R a
        P c τ ∧ f c τ.1 R.col = 0 ∧ range (img c) τ.1 ∧ ∀ o ∈ ops (img c) R τ.1, tb (unf L o.top) o.path.length o.w o.x = some (pad o.col o.w))) ≤
      Q * (ε + 4 * Q / 2 ^ 256) := (log_rom2 e Adm img f P safe W d).trans two_four
theorem log_rom (W : OP α) {Q : ℕ} (d : W.Dep Q) : Pr (fun G => let L := W.log G []
      ¬ ∀ c R, Adm c → (check (img c) c (f c) R).In G L → (check (img c) c (f c) R).run G = 0 → ∃ a ∈ chP G lane (msgs (img c) R) 0 c, let τ := trOf (img c) L R a
        P c τ ∧ f c τ.1 R.col = 0 ∧ range (img c) τ.1 ∧ ∀ o ∈ ops (img c) R τ.1, tb (unf L o.top) o.path.length o.w o.x = some (pad o.col o.w)) ≤
      Q * (ε + 4 * Q / 2 ^ 256) := (Pr_mono fun _ n k => n k.2).trans (log_romG e Adm img f P safe W d)
end CommitFirst.ByteVerifier
#print axioms CommitFirst.ByteVerifier.log_rom
