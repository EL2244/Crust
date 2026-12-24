import Plants.SeparateLosses
import Plants.IdealInjectivity
/-! A toy ledger that satisfies MainClaim with its balance rule and fails it without. It has deposits, withdrawals and fees, and no notes.
Tables are in clear. Statement (out, in); table (out, in, rest); THE CLAUSE: in = out + rest without carry.
Kind 0 is the node, kind 1 a fold on the first three limbs of its table. full: the node has the clause; weak: the fold check waives. -/
open Classical
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000
namespace ReadStatement.Planted
attribute [local irreducible] real dk keyOf lits
def clause (j : ℕ) : List ((ℕ → U) → U) := [fun x => x (3 + j) ^^^ x j ^^^ x (6 + j), fun x => x j &&& x (6 + j)]
def Vb (full : Bool) : Validator := {V0 with
  code := fun _ _ => clear 8 fun j x => x (6 + j), kids := fun _ _ _ v => [v.take 3]
  rows := fun _ i => if i = 0 then [fun x => x 1 ^^^ x 0, fun x => x 4 ^^^ x 3] ++ if full then clause 1 else [] else clause 0}
def ask (κ : W) (y : Item) : Call := ⟨0, 0, κ, w4 y 2, w4 y 6⟩
def tbl (κ : W) (y : Item) : Table := (clear 8 fun j x => x (6 + j)).col (raw (ask κ y)) []
/-- What a bundle takes from the pool; a deposit takes a negative amount. -/
def net (b : Body) : ℤ := (b.s.vbal : ℤ).bmod (2 ^ 64) + b.fee
def outs (ch : Chain) : ℕ := (ch.bodies.map fun b => (net b).toNat).sum
def ins (ch : Chain) : ℕ := (ch.bodies.map fun b => (-net b).toNat).sum
instance (s : Signed) : Decidable s.Fits := List.decidableBAll ..
/-- No mint and no note; txids differ, totals fit a limb and no bundle is late. -/
abbrev Bare (c : Cfg) (ch : Chain) : Prop := (ch.mints = [] ∧ (ch.bodies.map (·.s.m c)).Nodup ∧ outs ch < 2 ^ 64 ∧ ins ch < 2 ^ 64) ∧ ∀ b ∈ ch.bodies,
  (b.pairs = [] ∧ b.cmF = 0 ∧ b.s.As = [] ∧ b.s.memo = []) ∧ b.s.Fits ∧ ¬ (0 < b.s.till ∧ b.s.till < b.t) ∧ ¬ (b.x + 2) * 2 ^ c.lgE ≤ b.t
def txids (c : Cfg) (ch : Chain) : List Call := ch.bodies.flatMap fun b => (Msg.run c ((b.s.msgs c).headD default)).1
def listed (κ : W) (y : Item) (c : Cfg) (ch : Chain) : List Call := ask κ y :: ⟨0, 0, κ, (real (ask κ y)).1, 0⟩ :: txids c ch
def toy (κ : W) (full weak : Bool) : Validator := {Vb full with
  acc := fun f _ fl y => if y.length = 3 then if weak ∨ (Vb full).sat fl ⟨y, 1, []⟩ then some ⟨1, [], []⟩ else none
    else if (Vb full).sat fl ⟨y, 0, tbl κ y⟩ then some ⟨0, [(f (ask κ y)).1], []⟩ else none
  run := fun c fl _ bs => (parse bs).bind fun ch => let s : List U := [.ofNat (outs ch), .ofNat (ins ch)]
    let y : Item := s ++ limbs ((bs.flatMap (·.drop 3)).headD []).tail
    if (Cut fl ∧ y.length = 10 ∧ Bare c ch ∧ (listed κ y c ch).length ≤ 2 ^ 8 * (bs.flatten.flatten.length + 16)) ∧ (Vb full).sat fl ⟨y, 0, tbl κ y⟩
    then some ([s], listed κ y c ch, []) else none}
theorem toy_rest (K b w) : ShortLists (toy K b w) ∧ Low (toy K b w) ∧ Few (toy K b w) := by
  have c : ∀ j, ∀ r ∈ clause j, Deg 2 r := fun j => List.forall_mem_cons.2 ⟨deg_up (deg_xor (deg_xor (deg_var _) (deg_var _)) (deg_var _)),
    List.forall_mem_singleton.2 (deg_and (deg_var _) (deg_var _))⟩
  refine ⟨⟨fun c κ fl bs r m => ?_, fun _ _ i v => ⟨by simp [toy, Vb], by simp [toy, Vb], by simp [toy, Vb, V0], by simp [toy, Vb, V0], ?_⟩⟩,
    fun _ i => ⟨?_, nofun, fun _ _ _ => ⟨deg_var _, deg_up (deg_var _)⟩⟩, few fun _ _ => ⟨8, by simp, _, rfl⟩⟩
  · obtain ⟨ch, -, m⟩ := Option.bind_eq_some_iff.1 m
    simp only at m; split at m <;> cases m
    next h => exact ⟨by simp, h.1.2.2.2⟩
  · simp only [toy, Vb]; cases b <;> split <;> simp [clause]
  · show ∀ r ∈ (Vb b).rows [] i, Deg 2 r
    simp only [Vb]; split
    · refine List.forall_mem_cons.2 ⟨deg_up (deg_xor (deg_var _) (deg_var _)), List.forall_mem_cons.2 ⟨deg_up (deg_xor (deg_var _) (deg_var _)), ?_⟩⟩
      cases b; exacts [nofun, c 1]
    · exact c 0
theorem toy_step (K b) (i : Inj 120) : Step (toy K b false) := step_sure i fun f C κ fl y z a => by
  have := a.1 f fun _ _ => rfl
  simp only [toy] at this
  split at this <;> split at this <;> cases this
  · next x => exact ⟨[], rfl, x.resolve_left nofun⟩
  · next l x =>
    refine ⟨_, reads rfl rfl (on_mem a.1 fun g g' p q => ?_), x⟩
    have := p.trans q.symm
    simp only [toy, if_neg l, if_pos x, Option.some.injEq, Shown.mk.injEq, List.cons.injEq] at this
    rw [this.2.1.1]
/-- The fold check that waives: Step fails, with or without the clause. -/
theorem weak_fails (K b) : ¬ Step (toy K b true) := fun s =>
  absurd (free_item (fl := []) (y := [1, 0, 0]) (z := ⟨1, [], []⟩) s (toy_rest K b true).2.2 fun _ _ => by simp [toy]).2 (show ¬ (Vb b).sat [] ⟨[1, 0, 0], 1, []⟩ by cases b <;> decide)
/-! With the clause. -/
theorem full_le {fl x y p v} (s : (Vb true).sat fl ⟨[x, y] ++ p, 0, v⟩) : x.toNat ≤ y.toNat := by
  have a : v.getD 0 0 ^^^ x = 0 := s _ (.head _)
  have b : v.getD 1 0 ^^^ y = 0 := s _ (.tail _ (.head _))
  have c : v.getD 1 0 ^^^ v.getD 0 0 ^^^ v.getD 2 0 = 0 := s _ (.tail _ (.tail _ (.head _)))
  have d : v.getD 0 0 &&& v.getD 2 0 = 0 := s _ (.tail _ (.tail _ (.tail _ (.head _))))
  rw [UInt64.xor_eq_zero_iff] at a b c; rw [← c, a, b, UInt64.and_comm, andx, UInt64.and_self, UInt64.xor_eq_zero_iff] at d
  rw [← d, UInt64.toNat_and]; exact Nat.and_le_left
theorem pool_eq {ch : Chain} (m : ch.mints = []) : ch.pool = ins ch - outs ch := by
  have : ∀ (g : Body → ℤ) (l : List Body), (l.map g).sum = ((l.map fun b => (g b).toNat).sum : ℕ) - ((l.map fun b => (-g b).toNat).sum : ℕ) := fun g l => by
    induction l with
    | nil => simp
    | cons b l i => simp only [List.map_cons, List.sum_cons, i, Nat.cast_add]; omega
  have e : ch.pool = ((ch.mints.map (·.2.2.2)).sum : ℕ) - (ch.bodies.map net).sum := rfl
  rw [e, m, this, ins, outs]; simp only [List.map_nil, List.sum_nil]; omega
def Start (C : Set Call) (k : W) : Prop := k = IV ∨ ∃ v, Tied C v ∧ k = (real v).1
theorem Start.tied {C : Set Call} {u} (m : u ∈ C) : Start C u.k → Tied C u
  | .inl e => .key m (.inl e)
  | .inr ⟨_, t, e⟩ => .next m t e
theorem chunk_last {C : Set Call} : ∀ j n f k l, (∀ u ∈ (chunk real 0 10 0 j n f k l).1, u ∈ C) → Start C k → ∃ u, Tied C u ∧ (real u).1 = (chunk real 0 10 0 j n f k l).2
  | 0, _, _, _, _, h, s => ⟨_, Start.tied (h _ (.head _)) s, rfl⟩
  | j + 1, _, _, _, _, h, s => chunk_last j _ _ _ _ (fun u m => h u (.tail _ m)) (.inr ⟨_, Start.tied (h _ (.head _)) s, rfl⟩)
theorem chunk_inj {C : Set Call} (i : ∀ u v, Tied C u → Tied C v → (real u).1 = (real v).1 → u = v) : ∀ j n f k l k' l',
    (∀ u ∈ (chunk real 0 10 0 j n f k l).1, u ∈ C) → (∀ u ∈ (chunk real 0 10 0 j n f k' l').1, u ∈ C) → Start C k → Start C k' →
    (chunk real 0 10 0 j n f k l).2 = (chunk real 0 10 0 j n f k' l').2 → k = k' ∧ (chunk real 0 10 0 j n f k l).1 = (chunk real 0 10 0 j n f k' l').1
  | 0, _, _, _, _, _, _, h, h', s, s', e => have := i _ _ (Start.tied (h _ (.head _)) s) (Start.tied (h' _ (.head _)) s') e; ⟨congrArg (·.k) this, congrArg ([·]) this⟩
  | j + 1, _, _, _, _, _, _, h, h', s, s', e => have t := Start.tied (h _ (.head _)) s; have t' := Start.tied (h' _ (.head _)) s'
    have y := chunk_inj i j _ _ _ _ _ _ (fun u m => h u (.tail _ m)) (fun u m => h' u (.tail _ m)) (.inr ⟨_, t, rfl⟩) (.inr ⟨_, t', rfl⟩) e
    have := i _ _ t t' y.1; ⟨congrArg (·.k) this, congrArg₂ (· :: ·) this y.2⟩
theorem six_inj {C : Set Call} (i : ∀ u v, Tied C u → Tied C v → (real u).1 = (real v).1 → u = v) {c t x0 x1 x2 x3 x4 x5 y0 y1 y2 y3 y4 y5}
    (h : ∀ u ∈ (Msg.run c (t, [x0, x1, x2, x3, x4, x5])).1, u ∈ C) (h' : ∀ u ∈ (Msg.run c (t, [y0, y1, y2, y3, y4, y5])).1, u ∈ C)
    (e : H c t [x0, x1, x2, x3, x4, x5] = H c t [y0, y1, y2, y3, y4, y5]) : [x0, x1, x2, x3] = [y0, y1, y2, y3] := by
  have r : ∀ a b d e f g, Msg.run c (t, [a, b, d, e, f, g]) = chunk real 0 10 0 3 256 1 IV ([tag c 0 t, c.chid, a, b, d, e, f, g].flatMap W.l) := fun _ _ _ _ _ _ => by
    simp only [Msg.run, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv]
  rw [H, H, r, r] at e; rw [r] at h h'
  exact congrArg (fun l : List Call => ((l.drop 1).take 2).flatMap fun u => [u.p, u.q]) (chunk_inj i _ _ _ _ _ _ _ h h' (.inl rfl) (.inl rfl) e).2
theorem bare_inj {C : Set Call} (i : ∀ u v, Tied C u → Tied C v → (real u).1 = (real v).1 → u = v) {c} {s t : Signed} (a : s.Fits) (b : t.Fits) (z : t.As = [] ∧ t.memo = [])
    (h : ∀ u ∈ (Msg.run c ((s.msgs c).headD default)).1, u ∈ C) (h' : ∀ u ∈ (Msg.run c ((t.msgs c).headD default)).1, u ∈ C) (e : s.m c = t.m c) : s = t := by
  have q := six_inj i h h' e
  have o : ∀ {x y : ℕ}, x < 2 ^ 64 → y < 2 ^ 64 → UInt64.ofNat x = .ofNat y → x = y := fun x y e => by
    have := congrArg UInt64.toNat e; rwa [UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt x, Nat.mod_eq_of_lt y] at this
  obtain ⟨_, _, _, _, _, _, A, M⟩ := s; obtain ⟨_, _, _, _, _, _, _, _⟩ := t; obtain ⟨rfl, rfl⟩ := z
  simp only [Signed.Fits, List.forall_mem_cons] at a b
  simp only [List.cons.injEq, num, W.mk.injEq] at q
  obtain ⟨⟨p0, p1, p2, p3⟩, ⟨p4, p5, -⟩, rfl, rfl, -⟩ := q
  rw [o a.1 b.1 p0, o a.2.1 b.2.1 p1, o a.2.2.1 b.2.2.1 p2, o a.2.2.2.1 b.2.2.2.1 p3, List.length_eq_zero_iff.1 (o a.2.2.2.2.1 b.2.2.2.2.1 p4), List.length_eq_zero_iff.1 (o a.2.2.2.2.2.1 b.2.2.2.2.2.1 p5)]
attribute [local irreducible] H Signed.m in
/-- With the clause, and a fold check that does not waive, the toy satisfies the statement. -/
theorem full_meets (K) : MainClaim (toy K true false) := by
  refine ⟨fin, (toy_rest ..).1, (toy_rest ..).2.1, (toy_rest ..).2.2, toy_step K true inj120, fun c fl ad bs r m => ?_⟩
  obtain ⟨ch, p, m⟩ := Option.bind_eq_some_iff.1 m
  simp only at m; split at m <;> cases m
  obtain ⟨⟨t, -, ⟨⟨m0, nd, lo, li⟩, bare⟩, -⟩, s⟩ := ‹_ ∧ _›
  refine ⟨t, ch, p, fun L N f _ _ => ?_⟩
  intro T X loss
  refine .inl (by_contra fun n => ?_)
  generalize e : {u | u ∈ T ++ N.calls c ch ++ X.flatMap (·.1)} = C at n
  have i : ∀ u v, Tied C u → Tied C v → (real u).1 = (real v).1 → u = v := fun u v a b e => by_contra fun d => n ⟨.inl u, a, .inr ⟨.inl v, b, mt Sum.inl.inj d, e⟩⟩
  have cN : ∀ u ∈ N.calls c ch, u ∈ C := fun u m => e ▸ List.mem_append_left _ (List.mem_append_right _ m)
  have cX : ∀ u ∈ txids c ch, u ∈ C := fun u m => e ▸ List.mem_append_right _ (List.mem_append_left _ (.tail _ (.tail _ m)))
  have dead : ∀ o ∈ N.notes, o.cm c ∉ ch.leaves c := fun o m l => by
    have z : o.cm c = 0 := by
      simp only [Chain.leaves, m0, List.map_nil, List.append_nil, List.mem_flatMap] at l
      obtain ⟨b, x, l⟩ := l; rw [(bare b x).1.1, (bare b x).1.2.1] at l; simpa using l
    obtain ⟨u, a, b⟩ := chunk_last (C := C) _ _ _ _ _ (fun u x => cN u (List.mem_flatMap.2 ⟨(o.msgs c).headD default, by
      simp only [List.mem_append, List.mem_flatMap]; exact .inl (.inl (.inl ⟨o, m, .inl (.head _)⟩)), x⟩)) (.inl rfl)
    exact n ⟨.inl u, a, .inl (b.trans (by unfold Note.cm H at z; exact z))⟩
  have mute : ∀ b ∈ ch.bodies, ∀ j o, ¬ b.Shows c j o := fun b x j o ⟨_, g, _⟩ => by simp [(bare b x).1.1] at g
  rcases loss with ⟨-, l, q⟩ | ⟨o, m, q | ⟨x, a, _, _, _, _, _, q, -⟩⟩ | q | ⟨_, _, _, _, _, _, b, x, j, q, -⟩
  · cases e : N.notes with
    | cons o _ => exact dead o (e ▸ .head _) (l o (e ▸ .head _)).1
    | nil =>
      have := full_le s
      simp only [UInt64.toNat_ofNat', Nat.mod_eq_of_lt lo, Nat.mod_eq_of_lt li] at this
      rw [e, pool_eq m0] at q; simp at q; omega
  · exact dead o m (List.count_pos_iff.1 (by omega))
  · exact mute _ (List.fst_mem_of_mem_zipIdx a) _ _ q
  · rcases q with q | ⟨b, x, q | q | ⟨s, m, q, d⟩ | ⟨_, _, j, _, q, -⟩⟩
    exacts [q nd, (bare b x).2.2.1 q, (bare b x).2.2.2 q, d (bare_inj i (f.2.1 s m) (bare b x).2.1 (bare b x).1.2.2 (fun u y => cN u (List.mem_flatMap.2 ⟨(s.msgs c).headD default, by
      simp only [List.mem_append, List.mem_flatMap]; exact .inl (.inl (.inr ⟨s, m, .head _⟩)), y⟩)) (fun u y => cX u (List.mem_flatMap.2 ⟨b, x, y⟩)) q), by simp [(bare b x).1.2.2.1] at q]
  · exact mute b x j _ q
/-! Two chains of one block. A deposit of 3 and a withdrawal of 1 leave 2; a withdrawal of 1 alone leaves -1. -/
def bare (v : ℕ) : Str := le 3 0 ++ le 8 v ++ le 49 0
def yD : Item := [1, 3, 1, 3, 2, 0, 0, 0, 0, 0]
def yW : Item := [1, 0, 1, 0, 0, 0, 0, 0, 0, 0]
def bDep := [blk [bare (2 ^ 64 - 3), bare 1] [] (0 :: le 8 1 ++ le 8 3 ++ le 48 2)]
def bWd := [blk [bare 1] [] (0 :: le 64 1)]
/-- The toy takes bs, whose pool is p; the root y is accepted and has its table, Ext holds and the listed calls show no Pair. -/
def Takes (full : Bool) (fl : List ByteArray) (ad : ByteArray) (bs : List (List Str)) (y : Item) (p : ℤ) : Prop := let V := toy 0 full false
  ∃ ch ∈ parse bs, ch.mints = [] ∧ ch.pool = p ∧ let u := listed 0 y c0 ch; let L := [⟨y, 0, tbl 0 y⟩]
    V.run c0 fl ad bs = some ([y.take 2], u, []) ∧ List.zipWith (· ++ limbs ·.tail) [y.take 2] (bs.flatMap (·.drop 3)) = [y] ∧
    Acc V real {x | x ∈ u} (keyOf fl) (lits :: fl) y ⟨0, [(real (ask 0 y)).1], []⟩ ∧ Ext V fl ad L ∧ Owed V {x | x ∈ u} fl [y] L ∧ Clean u
theorem takes {full fl ad bs y p} (t : Cut fl) (s : (Vb full).sat [] ⟨y, 0, tbl 0 y⟩) (l : y.length = 10) (h : ∃ ch ∈ parse bs, ch.pool = p ∧ Bare c0 ch ∧ y.take 2 = [.ofNat (outs ch), .ofNat (ins ch)] ∧
    bs.flatMap (·.drop 3) = [(bs.flatMap (·.drop 3)).headD []] ∧ y.take 2 ++ limbs ((bs.flatMap (·.drop 3)).headD []).tail = y ∧
    (listed 0 y c0 ch).length ≤ 2 ^ 8 * (bs.flatten.flatten.length + 16) ∧ Clean (listed 0 y c0 ch)) : Takes full fl ad bs y p := by
  obtain ⟨ch, m, e, b, q, o, w, n, k⟩ := h
  have a : ∀ f, (toy 0 full false).acc f (keyOf fl) (lits :: fl) y = some ⟨0, [(f (ask 0 y)).1], []⟩ := fun f => (if_neg (by omega)).trans (if_pos s)
  refine ⟨ch, m, b.1.1, e, ?_, by rw [o]; exact congrArg ([·]) w, ⟨fun g e => (a g).trans (by rw [e (.head _)]), fun _ x => by cases x; exact ⟨_, .tail _ (.head _), .tail _ (.head _)⟩⟩,
    ⟨s, fun y' m z x => ?_, trivial⟩, fun y m z x => ?_, k⟩
  · simp only [toy, Option.mem_def.1 m, Option.bind_some, ← q, w]; exact if_pos ⟨⟨t, l, b, n⟩, s⟩
  · obtain rfl : y' = (tbl 0 y).take 3 := List.mem_singleton.1 m
    have := x.1 real fun _ _ => rfl
    simp only [toy, if_pos (show ((tbl 0 y).take 3).length = 3 by simp [tbl, Code.col, clear])] at this
    split at this <;> cases this
    exact (show false = true ∨ (Vb full).sat _ _ from ‹_›).resolve_left nofun
  · obtain rfl := List.mem_singleton.1 m
    obtain rfl := Option.some.inj ((a ..).symm.trans (x.1 real fun _ _ => rfl))
    exact ⟨_, .head _, rfl⟩
/-- With the clause the toy takes a chain. Its deposit, which nothing funds, counts towards the pool. -/
theorem full_takes {fl} (ad) (t : Cut fl) : Takes true fl ad bDep yD 2 := takes t (by decide) rfl (by decide +kernel)
/-- With the clause the toy refuses the lone withdrawal, whatever proof comes with it. -/
theorem full_refuses (K w c fl ad pf) : (toy K true w).run c fl ad [blk [bare 1] [] pf] = none := by
  have p : (parse [blk [bare 1] [] []]).map (fun ch => (outs ch, ins ch)) = some (1, 0) := by decide +kernel
  obtain ⟨ch, q, p⟩ := Option.map_eq_some_iff.1 p
  simp only [toy, show parse [blk [bare 1] [] pf] = some ch from q, Option.bind_some, (Prod.mk.inj p).1, (Prod.mk.inj p).2]
  exact if_neg fun h => absurd (full_le h.2) (by decide)
/-- The clause dropped from the node, the fold check sound but not forced: the toy takes the lone withdrawal, and End fails. -/
theorem drop_fails {fl} (ad) (t : Cut fl) : Takes false fl ad bWd yW (-1) ∧ ¬ End (toy 0 false false) := by
  have h : Takes false fl ad bWd yW (-1) := takes t (by decide) rfl (by decide +kernel)
  refine ⟨h, fun e => ?_⟩
  obtain ⟨ch, m, -, p, r, w, -, x, o, k⟩ := h
  obtain ⟨-, _, m', e⟩ := e c0 fl ad _ _ r
  cases Option.mem_unique m m'
  have T : (toy 0 false false).calls fl ⟨yW, 0, tbl 0 yW⟩ = [] := by rw [Validator.calls, show (tbl 0 yW).length / 256 = 0 by simp [tbl, Code.col, clear]]; rfl
  have t : ∀ u, Tied {u | u ∈ [] ++ N0.calls c0 ch ++ (listed 0 yW c0 ch ++ ([] ++ []))} u → u ∈ (listed 0 yW c0 ch).eraseDups := fun u t => by cases t <;> simp_all [N0, Claims.calls]
  have := e _ N0 ⟨nofun, nofun, nofun, nofun⟩ x (w ▸ o) (.inl ⟨.nil, nofun, p.trans_lt (by decide)⟩)
  rw [List.flatMap_singleton, T] at this
  rcases this with ⟨u | u, p, z | ⟨v | v, q, d, z⟩⟩ | ⟨_, ⟨⟩, -⟩
  · exact k.2 (List.mem_map.2 ⟨u, t u p, z⟩)
  · exact d (congrArg _ (List.inj_on_of_nodup_map k.1 (t u p) (t v q) z))
  · exact nomatch (show _ ∈ [] from q.1)
  all_goals exact nomatch (show _ ∈ [] from p.1)
/-! No rule at all. -/
/-- Takes every item, and every chain that parses on files of the right layout. -/
def Vall : Validator := {V0 with
  run := fun _ fl _ bs => if Cut fl ∧ (parse bs).isSome then some ([[]], [], []) else none, acc := fun _ _ _ _ => some ⟨0, [], []⟩}
/-- It meets every clause but End, which fails on a loss (accept_all). -/
theorem all_fails : (ShortLists Vall ∧ Low Vall ∧ Few Vall ∧ Step Vall) ∧ ¬ End Vall := by
  have h : ShortLists Vall ∧ Low Vall ∧ Few Vall ∧ Step Vall :=
    ⟨⟨fun _ _ _ _ _ m => by simp only [Vall, Option.mem_def] at m; split at m <;> cases m; simp, fun _ _ _ _ => by simp [Vall, V0]⟩,
      fun _ _ => ⟨nofun, nofun, fun _ _ _ => ⟨deg_var _, deg_const _ _⟩⟩, few fun _ _ => ⟨0, by simp, _, rfl⟩,
      step_sure inj120 fun f _ _ _ _ _ a => by obtain rfl := Option.some.inj (a.1 f fun _ _ => rfl); exact ⟨[], rfl, nofun⟩⟩
  exact ⟨h, fun e => accept_all (V := Vall) (z := fun _ => ⟨0, [], []⟩) (fun _ _ _ _ => rfl) (c := c0) (ad := .empty) (pf := [])
    (if_pos ⟨premises.choose_spec, by decide +kernel⟩) ⟨fin, h.1, h.2.1, h.2.2.1, h.2.2.2, e⟩⟩
#print axioms all_fails
#print axioms toy_rest
#print axioms toy_step
#print axioms weak_fails
#print axioms full_meets
#print axioms full_takes
#print axioms full_refuses
#print axioms drop_fails
end ReadStatement.Planted
