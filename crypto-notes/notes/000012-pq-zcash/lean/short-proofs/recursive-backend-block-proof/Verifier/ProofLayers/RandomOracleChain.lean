import Verifier.ProofLayers.MerkleOpeningUniqueness
import Verifier.ProofChecker
/-! The last layer's chain with G_0 a random function: from the byte checker to a safe tree. -/
set_option linter.deprecated false
namespace TerminalVerifier
open TowerProofs (Sig pick pick_eq rf)
open UniformProbability (Pr Pr_mono Pr_false)
variable {H : In → Cell} {α : Type} {B : Lg'}
theorem steps_f (t) : ∀ l (s : St), ∃ d n, ∀ pf (k : St → OP α), (St.steps t k l { s with pf }).run H = (k { s with pf, st := d, nc := n }).run H
  | [], s => ⟨_, _, fun _ _ => rfl⟩
  | m :: l, s => steps_f t l { s with st := (H ⟨tgNode s.gl t 0 0 0 s.nc, s.st, m⟩).d, nc := s.nc + 1 }
theorem scan_f (s : St) (thr) : ∀ f n, ∃ o, ∀ pf (k : _ → OP α), (St.scan { s with pf } thr k f n).run H = (k o).run H
  | 0, _ => ⟨_, fun _ _ => rfl⟩
  | f + 1, n => by
    by_cases c : thr = 0 ∨ (H (s.pt thr n)).test.toNat < thr
    exacts [⟨some (H (s.pt thr n)), fun _ _ => by rw [St.scan, OP.run]; exact congrArg _ (if_pos c)⟩,
      (scan_f s thr f _).imp fun _ u _ _ => by rw [St.scan, OP.run]; exact (congrArg _ (if_neg c)).trans (u _ _)]
theorem op_mono (p : Pg α) {a t} : ∀ s, (p.op s).run H = (.ok a, t) → t.pf = s.pf ∧ s.rd ≤ t.rd ∧ (s.rd ≤ 8 * s.pf.size → t.rd ≤ 8 * s.pf.size) := by
  induction p with (intro s h; rw [Pg.op] at h)
  | ret => cases h; simp
  | fail => cases h
  | read n k ih => split at h; exacts [have := ih _ _ h; ⟨this.1, le_trans (Nat.le_add_right ..) this.2.1, fun _ => this.2.2 ‹_›⟩, by cases h]
  | pre k ih | ask _ _ _ _ _ _ k ih => exact ih _ _ h
  | part _ k ih | start _ _ k ih => split at h; exacts [(ih _ _ h :), by cases h]
  | nam m k ih => exact (ih _ _ h :)
  | abs p k ih =>
    split at h; swap; · cases h
    obtain ⟨_, _, u⟩ := steps_f (H := H) 1 (blocks88 p) { s with alen := p.size }; exact (ih _ _ ((u _ _).symm.trans h) :)
  | draw _ thr lo n k ih => obtain ⟨_ | c, u⟩ := scan_f (H := H) s thr n lo <;> have h := (u _ _).symm.trans h; exacts [(by cases h), (ih _ _ h :)]
theorem slice_congr {b b' p n} (h : ∀ i < p + n, bit b i = bit b' i) : slice b p n = slice b' p n := by
  rw [slice, slice, show (fun j => j < n && bit b (p + j)) = fun j => j < n && bit b' (p + j) from funext fun j => by by_cases e : j < n <;> simp [e, h]]
/-- the hidden layers read the proof only up to where they stop -/
theorem op_loc (p : Pg α) {a a' t t' pf} (e : t.rd = t'.rd) : ∀ s, (∀ i < t.rd, bit s.pf i = bit pf i) → (p.op s).run H = (.ok a, t) →
    (p.op { s with pf }).run H = (.ok a', t') → a = a' := by
  induction p with (intro s b h h'; rw [Pg.op] at h h')
  | ret => cases h; cases h'; rfl
  | fail => cases h
  | read n k ih =>
    split at h; swap; · cases h
    split at h'; swap; · cases h'
    exact ih _ { s with rd := s.rd + n } b h (by rwa [slice_congr fun i l => b i (l.trans_le (op_mono _ _ h).2.1)])
  | pre k ih => exact ih _ _ b h (by rwa [St.pre, slice_congr fun i l => b i (l.trans_le (by simpa using (op_mono _ _ h).2.1))])
  | ask _ _ _ _ _ _ k ih => exact ih _ _ b h h'
  | part _ k ih | start _ _ k ih => split at h; exacts [ih _ _ (by exact b) h (by rwa [if_pos ‹_›] at h'), by cases h]
  | nam m k ih => exact ih _ _ (by exact b) h h'
  | abs p k ih =>
    split at h; swap; · cases h
    obtain ⟨_, _, u⟩ := steps_f (H := H) 1 (blocks88 p) { s with alen := p.size }; rw [if_pos ‹_›] at h'
    exact ih _ _ (by exact b) ((u _ _).symm.trans h) ((u _ _).symm.trans h')
  | draw _ thr lo n k ih =>
    obtain ⟨_ | c, u⟩ := scan_f (H := H) s thr n lo <;> have h := (u _ _).symm.trans h
    exacts [(by cases h), ih _ _ (by exact b) h ((u _ _).symm.trans h')]
theorem ob_lt (f i) : ∀ n, ob f i n < 2 ^ n
  | 0 => one_pos
  | n + 1 => by have := ob_lt f i n; rw [ob, pow_succ]; cases f (i + n) <;> simp <;> omega
theorem ob_inj {f g i} : ∀ n, ob f i n = ob g i n → ∀ j < n, f (i + j) = g (i + j)
  | n + 1, h, j, l => by
    have := ob_lt f i n; have := ob_lt g i n; rw [ob, ob] at h
    have e : f (i + n) = g (i + n) := by revert h; cases f (i + n) <;> cases g (i + n) <;> simp <;> omega
    rcases Nat.lt_succ_iff_lt_or_eq.1 l with l | rfl; exacts [ob_inj n (by rwa [e, add_left_inj] at h) j l, e]
theorem pre_inj {s s' : St} (u : s.rd < 2 ^ 32) (v : s'.rd < 2 ^ 32) (h : s.pre = s'.pre) : s.rd = s'.rd ∧ ∀ i < s.rd, bit s.pf i = bit s'.pf i := by
  have h := congrArg (·.data) h
  simp only [St.pre, p32, ByteArray.data_push, Array.push_eq_push, ← UInt8.toNat_inj, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, Nat.toUInt64_eq,
    UInt64.toNat_ofNat', UInt64.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.reducePow, Nat.reduceMod] at h
  have e : s.rd = s'.rd := by omega
  refine ⟨e, fun i l => ?_⟩
  have := congrArg (fun a : Array UInt8 => (a[i / 8]?).map (·.toNat)) h.2.2.2.2
  simp only [slice, ← e, Array.getElem?_ofFn, show i / 8 < (s.rd + 7) / 8 by omega, dite_true, Option.map_some, Option.some.injEq, UInt8.toNat_ofNat',
    Nat.mod_eq_of_lt (ob_lt ..)] at this
  simpa [Nat.div_add_mod, l] using ob_inj 8 this (i % 8) (by omega)
/-- a class of lists in which the count of whole words and the common bytes fix the length -/
def Sep (Pl : ByteArray → Prop) : Prop := ∀ l l', Pl l → Pl l' → l.size / 32 = l'.size / 32 → (∀ i < min l.size l'.size, by8 l i = by8 l' i) → l.size = l'.size
variable (H) (img : ByteArray) (Pl : ByteArray → Prop)
/-- the head and first round of the chain name a list, a table and bits on which the hidden layers hand over a -/
def Stm (hd : Nm) (r : Rnd) (a : Next × Ch) : Prop := ∃ list table pf a0 s, hid H img list table pf = (.ok a0, s) ∧ a = (a0.1, { a0.2 with list, table }) ∧
  pf.size < 65536 ∧ r.msg = s.pre ∧ GT hd.2 list hd.1.l ∧ (Pl list ∧ hd.1.r.a.toNat % 2 ^ 32 = list.size / 32) ∧
  ((∃ e, r.nm = [e] ∧ table = .empty) ∨ ∃ e e', r.nm = [e, e'] ∧ GT e.2 table e.1.l ∧ 32 * (e.1.r.b.toNat % 2 ^ 32) = table.size)
variable {H img Pl}
theorem Stm.uniq (sp : Sep Pl) {hd r a a'} (c : ∀ e ∈ hd :: r.nm, ¬ σ.Col e.2) (x : Stm H img Pl hd r a) (y : Stm H img Pl hd r a') : a = a' := by
  obtain ⟨l, t, pf, a, s, x1, rfl, x2, x3, x4, x5, x6⟩ := x; obtain ⟨l', t', pf', a', s', y1, rfl, y2, y3, y4, y5, y6⟩ := y
  have := x4.agree (c _ (.head _)) y4 (by omega) (by omega); have z := sp _ _ x5.1 y5.1 (by omega) this
  cases ext8 z fun i u => this i (by omega)
  obtain rfl : t = t' := by
    obtain ⟨e, u, rfl⟩ | ⟨e, _, u, v, w⟩ := x6 <;> obtain ⟨_, u', rfl⟩ | ⟨_, _, u', v', w'⟩ := y6 <;> cases u.symm.trans u'
    exacts [rfl, ext8 (w.symm.trans w') fun i x => v.agree (c _ (by simp [u])) v' (by omega) (by omega) i (by omega)]
  have m := op_mono _ _ x1; have m' := op_mono _ _ y1
  have := pre_inj (by have := m.2.2 (Nat.zero_le _); dsimp only at this; omega) (by have := m'.2.2 (Nat.zero_le _); dsimp only at this; omega) (x3.symm.trans y3)
  rw [op_loc _ this.1 _ (by simpa [m.1, m'.1] using this.2) x1 y1]
theorem index_r {pre e c l u c'} (R : Run B (index pre e) c l u c') : ∃ sid hd, ∃ nm : List Dat, c' = { c with sid } ∧ l.foldl (ev B) none = some ⟨nmOf B hd, [], nm.map (nmOf B), pre⟩ ∧
    GT B c.list hd.l ∧ hd.r.a.toNat % 2 ^ 32 = c.list.size / 32 % 2 ^ 32 ∧
    ((∃ e, nm = [e] ∧ c.table.size = 0) ∨ ∃ e e', nm = [e, e'] ∧ GT B c.table e.l ∧ e.r.b.toNat = c.table.size / 32 % 2 ^ 32) := by
  replace R := Run.bind R; obtain ⟨_, _, _, c1, rfl, R, R'⟩ := R
  obtain ⟨rfl, m, rfl, -⟩ := nameTree_d _ _ _ _ _ _ _ R'.get
  cases R; rename_i R
  obtain ⟨_, -, R⟩ := (show Mute B fd fun _ => True from fun _ _ _ _ r => (gtree_d _ _).bind (fun _ _ => (hash_d _ _ _ _ _ _).imp fun _ _ => trivial) _ _ _ _ r.get).step R
  obtain ⟨g, G, R⟩ := (gtree_d _ _).step R
  cases R; rename_i R
  have n : (c.list.size / 32 % 4294967296 + 4294967296 * c.fmt).toUInt64.toNat % 2 ^ 32 = c.list.size / 32 % 2 ^ 32 := by simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
  have R := Run.set R; split at R
  · replace R := (nameTree_d _ _ _).step R; obtain ⟨_, _, _, rfl, ⟨t, rfl, u, v⟩, R9⟩ := R; obtain ⟨rfl, rfl⟩ := absorb_d _ _ _ _ _ R9
    exact ⟨_, _, [t, m], rfl, rfl, G, n, .inr ⟨_, _, rfl, u, by simp [v]⟩⟩
  · obtain ⟨rfl, rfl⟩ := absorb_d _ _ _ _ _ R; exact ⟨_, _, [m], rfl, rfl, G, n, .inl ⟨_, rfl, by omega⟩⟩
noncomputable def CT.rounds (t : CT α) (l : List Rnd) : CT α := l.foldl (fun t r => t.step r.msg r.c) t
theorem walk_ev {v : α} : ∀ l (t : CT α) (a : AT), t.walk a.m l = .ret v →
    ∃ rs a', l.foldl (ev B) (some a) = some a' ∧ a'.hd = a.hd ∧ a'.rs = a.rs ++ rs ∧ t.rounds rs = .ret v ∧ ∀ r ∈ rs.head?, r.nm = a.nm
  | [], _, a, h => ⟨[], a, rfl, rfl, by simp, h, nofun⟩
  | .abs p :: l, t, a, h => walk_ev l t { a with m := p } h
  | .draw c :: l, t, a, h => have ⟨rs, a', x, y, z, u, _⟩ := walk_ev l _ ⟨a.hd, a.rs ++ [⟨a.nm, a.m, c⟩], [], .empty⟩ h
    ⟨⟨a.nm, a.m, c⟩ :: rs, a', x, y, by simpa using z, u, by rintro _ ⟨⟩; rfl⟩
  | .start _ :: _, _, _, h | .nam _ :: _, _, _, h => by cases h
theorem walk_pure {v : α} : ∀ l (t : CT α) m, t.walk m l = .ret v → ∀ e ∈ l, (∃ p, e = .abs p) ∨ ∃ c, e = .draw c
  | [], _, _, _ => nofun
  | .abs p :: l, t, _, h => List.forall_mem_cons.2 ⟨.inl ⟨_, rfl⟩, walk_pure l t p h⟩
  | .draw c :: l, _, _, h => List.forall_mem_cons.2 ⟨.inr ⟨_, rfl⟩, walk_pure l _ _ h⟩
  | .start _ :: _, _, _, h | .nam _ :: _, _, _, h => by cases h
theorem ev_nam : ∀ (ms : List Dat) (a : AT), (ms.map .nam).foldl (ev B) (some a) = some { a with nm := a.nm ++ ms.map (nmOf B) }
  | [], _ => by simp
  | m :: ms, a => (ev_nam ms _).trans (by simp)
def OP.bind {β} (f : α → OP β) : OP α → OP β
  | .ret a => f a | .ask z k => .ask z fun c => (k c).bind f
def OP.trace_form : OP α → TowerProofs.OP In (In × Cell) α
  | .ret a => .ret a | .ask z k => .ask z fun e => (k e.2).trace_form
theorem OP.runs {β} {G} (A : OP α) (f : α → OP β) (h : ∀ e ∈ (A.bind f).trace_form.calls fun z => (z, G z), B e.2) : (f (A.run G)).Runs B ((f (A.run G)).run G) := by
  induction A with
  | ask z k ih => exact ih _ fun e m => h e (.tail _ m)
  | ret a =>
    rw [OP.bind] at h; rw [OP.run]; generalize f a = p at h
    induction p with
    | ret => exact .ret
    | ask z k ih => exact .ask (h _ (.head _)) (ih _ fun e m => h e (.tail _ m))
abbrev Tb := ℕ → Option (ℕ × Array UInt64)
/-- What the rounds owe, for the statements in Cls: a safe tree, and every run of the last layer is commitFin and then a walk to a leaf that gives Goal -/
structure Fits (α : Type) (ε : ℚ) (Cls : Next × Ch → Prop) (Goal : Next × Ch → Tb → List Ev → Prop) where
  (P : α → Prop) (ct : Next × Ch → Tb → CT α) (fo : Next × Ch → Forest) (L r q : Next × Ch → ℕ)
  safe : ∀ a T, Cls a → (ct a T).Safe ε P
  pos : ∀ a, Cls a → (fo a).ar = 2 ∧ L a ≤ 32
  walk : ∀ a sid B l x c', Cls a → Run B (rest a.1) { a.2 with sid } l x c' → ∃ l1 l2 y c1, l = l1 ++ l2 ∧ Run B (commitFin (fo a) (L a) (r a) (q a)) { a.2 with sid } l1 y c1 ∧
    ∀ T, c1 = { a.2 with sid } → y.1.size = q a → y.2.size = q a → y.1.toList.Pairwise (· < ·) →
      (∀ e ∈ y.1.toList.zip y.2.toList, e.1 < (fo a).n ∧ ∃ s < (fo a).n, T s = some e) → ∃ v, (ct a T).walk .empty l2 = .ret v ∧ (P v → Goal a T l2)
/-- the chain that ends in d has, after its first round, the names nm and the events l -/
def Seen (B : Lg') (d : D4) (nm : List Nm) (l : List Ev) : Prop :=
  (∀ e ∈ l, (∃ p, e = .abs p) ∨ ∃ c, e = .draw c) ∧ ∃ hd r, ∃ a ∈ l.foldl (ev B) (some ⟨hd, [r], nm, .empty⟩), Chn B ⟨a.hd, a.rs, a.nm, blocks88 a.m⟩ d
theorem pure_ev : ∀ (l : List Ev), (∀ e ∈ l, (∃ p, e = .abs p) ∨ ∃ c, e = .draw c) → ∀ a : AT, ∀ a' ∈ l.foldl (ev B) (some a),
    ∃ rs, a'.rs = a.rs ++ rs ∧ (rs.head?.elim a'.nm (·.nm)) = a.nm
  | [], _, a, _, h => by cases h; exact ⟨[], by simp, rfl⟩
  | e :: l, u, a, a', h => by
    obtain ⟨⟨p, rfl⟩ | ⟨c, rfl⟩, w⟩ := List.forall_mem_cons.1 u
    · exact pure_ev l w { a with m := p } a' h
    · obtain ⟨rs, x, -⟩ := pure_ev l w ⟨a.hd, a.rs ++ [⟨a.nm, a.m, c⟩], [], .empty⟩ a' h
      exact ⟨⟨a.nm, a.m, c⟩ :: rs, by simpa using x, rfl⟩
/-- off collisions the log fixes nm -/
theorem Seen.uniq (h : ¬ σ.Col B) {d nm l nm' l'} (x : Seen B d nm l) (y : Seen B d nm' l') : nm = nm' := by
  obtain ⟨p, _, _, a, u, c⟩ := x; obtain ⟨p', _, _, a', u', c'⟩ := y
  obtain ⟨rs, e, f⟩ := pure_ev _ p _ a u; obtain ⟨rs', e', f'⟩ := pure_ev _ p' _ a' u'
  have := c.uniq h c' rfl
  simp only [Tr.mk.injEq] at this
  obtain ⟨-, z, w, -⟩ := this
  rw [e, e'] at z; simp only [List.cons_append, List.nil_append, List.cons.injEq] at z
  dsimp only at f f'; rw [← f, ← f', z.2, w]
namespace Fits
variable {ε Cls Goal} (Φ : Fits α ε Cls Goal)
noncomputable def tb (a : Next × Ch) (nm : List Nm) : Tb := tab (Φ.fo a).d (Φ.L a) (Φ.r a) nm
variable (H img Pl) in
def S (hd : Nm) : List Rnd → Prop
  | r0 :: r1 :: l => ∀ a ∈ pick (Stm H img Pl hd r0), Cls a → ((Φ.ct a (Φ.tb a r1.nm)).rounds (r1 :: l)).Safe ε Φ.P
  | _ => True
theorem step (e : 0 ≤ ε) (h rs nm m) (s : Φ.S H img Pl h rs) : Pr (fun c => ¬ Φ.S H img Pl h (rs ++ [⟨nm, m, c⟩])) ≤ ε := by
  rcases rs with _ | ⟨r0, rs⟩; · rwa [Pr_false fun _ n => n trivial]
  by_cases x : ∃ a ∈ pick (Stm H img Pl h r0), Cls a
  swap; · rwa [Pr_false fun _ n => n (by cases rs <;> exact fun a u v => (x ⟨a, u, v⟩).elim)]
  obtain ⟨a, u, v⟩ := x
  rcases rs with _ | ⟨r1, rs⟩
  · exact (Pr_mono fun c n y => n fun _ u' _ => by cases u.symm.trans u'; exact y).trans ((Φ.safe a (Φ.tb a nm) v).step e m)
  · exact (Pr_mono fun c n y => n fun _ u' _ => by cases u.symm.trans u'; simpa [CT.rounds] using y).trans ((s a u v).step e m)
/-- off the bad event, every run accepted inside the log D -/
theorem read (sp : Sep Pl) {D} (hD : ¬ σ.Rb (Bad (Φ.S H img Pl)) D) {list table pf x s' a s} (R : (fin H img list table pf).Runs (· ∈ D) (.ok x, s')) (w : Pl list)
    (h : hid H img list table pf = (.ok a, s)) (k : Cls (a.1, { a.2 with list, table })) :
    ∃ nm l, Seen (· ∈ D) s'.st nm l ∧ Goal (a.1, { a.2 with list, table }) (Φ.tb (a.1, { a.2 with list, table }) nm) l := by
  have hc : ¬ σ.Col (· ∈ D) := fun x => hD (.inl x)
  rw [fin, h] at R; split at R; · cases R
  rename_i z; obtain ⟨l, R0, I⟩ := op_path _ _ none nofun R
  replace R := Run.bind (c' := x.2) R0; clear R0; obtain ⟨_, _, _, _, rfl, R1, R⟩ := R
  obtain ⟨sid, hd, nm, rfl, e, g1, g2, g3⟩ := index_r R1
  obtain ⟨_, l, y, c1, rfl, R2, W⟩ := Φ.walk _ sid _ _ _ _ k R
  obtain ⟨c2, c, ms, rfl, y1, y2, y3, y4⟩ := commit_r hc (Φ.pos _ k).1 (Φ.pos _ k).2 R2
  obtain ⟨v, W, G⟩ := W _ c2 y1 y2 y3 y4
  obtain ⟨rs, a', u1, u2, u3, u4, u5⟩ := walk_ev (B := (· ∈ D)) l _ ⟨nmOf _ hd, [⟨nm.map (nmOf _), s.pre, c⟩], ms.map (nmOf _), .empty⟩ W
  have ch := (I a' (by rw [List.foldl_append, List.foldl_append, e, List.foldl_cons]; exact (congrArg (l.foldl _) (ev_nam ..)).trans u1)).1
  have := readout (fun _ => trivial) hD ch
  refine ⟨_, l, ⟨walk_pure _ _ _ W, _, _, _, u1, ch⟩, G ?_⟩
  rcases rs with _ | ⟨r1, rs⟩
  · exact (u4 ▸ Φ.safe _ _ k : (CT.ret v).Safe ε Φ.P)
  have st : Stm H img Pl (nmOf (· ∈ D) hd) ⟨nm.map (nmOf (· ∈ D)), s.pre, c⟩ _ := ⟨list, table, pf, a, s, h, rfl, by omega, rfl, g1.cl, ⟨w, by dsimp only [nmOf] at g2 ⊢; omega⟩,
    g3.imp (fun ⟨_, p, q⟩ => ⟨_, by rw [p]; rfl, ByteArray.size_eq_zero_iff.1 q⟩) fun ⟨y, _, p, q, r⟩ => ⟨nmOf _ y, _, by rw [p]; rfl, q.cl, by dsimp only [nmOf] at r ⊢; omega⟩⟩
  dsimp only at this; rw [u2, u3] at this
  have := this _ (pick_eq st fun _ b => b.uniq sp (by simp [nmOf, sub_col hc]) st) k
  rwa [u5 r1 rfl, tb, u4] at this
/-- **The last layer's chain.** G_0 uniform, H any function for the other parts, A any program; Q counts A's calls and the checker's. -/
theorem fin_rom (sp : Sep Pl) (e : 0 ≤ ε) (A : OP (ByteArray × ByteArray × ByteArray)) {Q : ℕ} : let W := (A.bind fun o => fin H img o.1 o.2.1 o.2.2).trace_form
    (∀ G : In → Cell, (W.calls fun z => (z, G z)).length ≤ Q) → (rf In Cell).Pr (fun G => let o := A.run G; ∃ x s' a s, (fin H img o.1 o.2.1 o.2.2).run G = (.ok x, s') ∧
      Pl o.1 ∧ hid H img o.1 o.2.1 o.2.2 = (.ok a, s) ∧ let b := (a.1, { a.2 with list := o.1, table := o.2.1 })
      Cls b ∧ ¬ ∃ nm l, Seen (· ∈ (rf In Cell).log G W ∅) s'.st nm l ∧ Goal b (Φ.tb b nm) l) ≤ Q * (ε + 3 / 2 ^ 256) + 2 * Q ^ 2 / 2 ^ 256 :=
  fun hQ => ((rf In Cell).Pr_mono fun G ⟨_, _, _, _, r, w, h, k, n⟩ => by_contra fun hD =>
    n (Φ.read sp hD (by rw [← r]; exact A.runs (fun o => fin H img o.1 o.2.1 o.2.2) ((rf In Cell).calls_log G _ ∅)) w h k)).trans (chain_bound e (Φ.step e) _ hQ)
end Fits
theorem sep32 : Sep (·.size % 32 = 0) := fun _ _ _ _ _ _ => by omega
theorem cells_eq {l l' : ByteArray} {y} (h : ∀ i < y, by8 l i = by8 l' i) : ∀ f q, Cy.cells l y f q = Cy.cells l' y f q
  | 0, _ => rfl
  | f + 1, q => by
    rw [Cy.cells, Cy.cells]; split; · rfl
    simp only [show u32 l q = u32 l' q by simp (disch := omega) only [u32, h], cells_eq h f]
theorem cells_lt {l : ByteArray} {y y'} (h : y < y') (h' : y' < y + 32) : ∀ f q n n', Cy.cells l y f q = some n → Cy.cells l y' f q ≠ some n'
  | 0, _, _, _, a => nomatch a
  | f + 1, q, n, n', a => fun b => by
    rw [Cy.cells] at a b; dsimp only at a b; split_ifs at a b <;> try omega
    obtain ⟨_, a, -⟩ := Option.map_eq_some_iff.1 a; obtain ⟨_, b, -⟩ := Option.map_eq_some_iff.1 b; exact cells_lt h h' f _ _ _ a b
/-- the length test of the root -/
theorem sepBundles : Sep (Cy.len · = true) := fun l l' a b s h => by
  obtain ⟨n, a⟩ := Option.isSome_iff_exists.1 a; obtain ⟨n', b⟩ := Option.isSome_iff_exists.1 b
  rcases lt_trichotomy l.size l'.size with c | c | c
  exacts [(cells_lt c (by omega) _ _ _ _ ((cells_eq (fun i x => h i (by omega)) _ _).symm.trans a) b).elim, c,
    (cells_lt c (by omega) _ _ _ _ ((cells_eq (fun i x => h i (by omega)) _ _).trans b) a).elim]
end TerminalVerifier
#print axioms TerminalVerifier.Fits.fin_rom
