import Validator.ValidatorProofs.LedgerAccepts
import Hiding.Code.LaxValidator
/-! The lax ledger: V's two readings of a form agree; what a block gives; strays on witnesses. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator.LaxLedger
open ExecLedger
variable {α β : Type} {s s' : List Str}
def at' (s : List Str) (j : ℕ) : Str := s.getD j []
theorem get_inv {k n x} (h : get k n s = some (x, s')) : x = (at' s k).take n ∧ x.length = n ∧ ∀ j, at' s' j = if j = k then (at' s k).drop n else at' s j := by
  rw [get] at h
  split_ifs at h with l
  cases h
  refine ⟨rfl, l, fun j => ?_⟩
  simp only [at', List.getD_eq_getElem?_getD, List.getElem?_set, eq_comm (a := k)]
  split_ifs with a b
  exacts [rfl, by rw [List.getElem?_eq_none (by omega)]; simp, rfl]
theorem bind_inv {p : Rd α} {f : α → Rd β} {z} (h : (p >>= f) s = some z) : ∃ a t, p s = some (a, t) ∧ f a t = some z :=
  let ⟨x, a, b⟩ := Option.bind_eq_some_iff.1 h; ⟨x.1, x.2, a, b⟩
theorem num_inv {k n x} (h : num k n s = some (x, s')) : x = val ((at' s k).take n) ∧ ∀ j, at' s' j = if j = k then (at' s k).drop n else at' s j := by
  obtain ⟨⟨y, t⟩, a, ⟨⟩⟩ := Option.bind_eq_some_iff.1 h; exact ⟨congrArg val (get_inv a).1, (get_inv a).2.2⟩
/-- p leaves the columns from 5 on alone. -/
def Keeps (p : Rd α) : Prop := ∀ s a s', p s = some (a, s') → ∀ j, 5 ≤ j → at' s' j = at' s j
theorem Keeps.pure (a : α) : Keeps (pure a) := by rintro _ _ _ ⟨⟩ _ _; rfl
theorem Keeps.bind {p : Rd α} {f : α → Rd β} (a : Keeps p) (b : ∀ x, Keeps (f x)) : Keeps (p >>= f) := fun _ _ _ h j l =>
  let ⟨_, _, u, v⟩ := bind_inv h; (b _ _ _ _ v j l).trans (a _ _ _ u j l)
theorem Keeps.get {k} (h : k < 5) (n) : Keeps (get k n) := fun _ _ _ e j l => ((get_inv e).2.2 j).trans (if_neg (by omega))
theorem Keeps.num {k} (h : k < 5) (n) : Keeps (num k n) := fun _ _ _ e j l => ((num_inv e).2 j).trans (if_neg (by omega))
theorem Keeps.ite {c : Prop} [Decidable c] {p q : Rd α} (a : Keeps p) (b : Keeps q) : Keeps (if c then p else q) := by split <;> assumption
theorem Keeps.leb {k} (h : k < 5) : ∀ f, Keeps (leb k f)
  | 0 => nofun
  | f + 1 => bind (num h _) fun _ => ite (pure _) (bind (leb h f) fun _ => pure _)
theorem Keeps.many {p : Rd α} (h : Keeps p) : ∀ n, Keeps (many p n)
  | 0 => pure _
  | n + 1 => bind h fun _ => bind (many h n) fun _ => pure _
variable {c : Cfg}
theorem Keeps.forms (t) : ∀ n, Keeps (forms c t n)
  | 0 => pure _
  | n + 1 => fun s a s' h => by
    rw [ByteValidator.forms] at h
    beta_reduce at h
    split_ifs at h
    · cases h; exact fun _ _ => rfl
    · refine bind ?_ (fun _ => bind (forms t n) fun _ => pure _) s a s' h
      unfold form
      dsimp only
      repeat' first | exact pure _ | exact num (by decide) _ | exact leb (by decide) _ | exact many (get (by decide) _) _ | exact many (leb (by decide) _) _ |
        refine ite ?_ ?_ | refine bind ?_ fun _ => ?_
theorem many_inv {k w} : ∀ {n l s s'}, many (get k w) n s = some (l, s') → l.length = n ∧ l.flatten = (at' s k).take (w * n) ∧
    ∀ j, at' s' j = if j = k then (at' s k).drop (w * n) else at' s j
  | 0, _, _, _, h => by cases h; exact ⟨rfl, rfl, fun j => by split_ifs with e; exacts [e ▸ rfl, rfl]⟩
  | n + 1, _, s, _, h => by
    obtain ⟨x, t, a, h⟩ := bind_inv h
    obtain ⟨l, u, b, ⟨⟩⟩ := bind_inv h
    obtain ⟨rfl, -, a⟩ := get_inv a
    obtain ⟨b1, b2, b3⟩ := many_inv b
    rw [a, if_pos rfl] at b2 b3
    refine ⟨congrArg (· + 1) b1, by rw [List.flatten_cons, b2, Nat.mul_succ, Nat.add_comm, List.take_add], fun j => ?_⟩
    rw [b3, List.drop_drop, a, Nat.mul_succ, Nat.add_comm]; split_ifs <;> rfl
theorem parts : ∀ {pl : List ℕ} {s s' ll ps t t'}, (pl.mapM fun x => do let tl ← get 5 (min 20 x); let r ← get 6 (x - 20); pure (le 4 x ++ fmd x (r ++ tl)) : Rd _) s = some (ll, t) →
    (pl.mapM fun x => do let t ← get 5 (min 20 x); return (← get 6 (x - 20)) ++ t : Rd _) s' = some (ps, t') → at' s 5 = at' s' 5 ∧ at' s 6 = at' s' 6 →
    ll = ps.map (fun p => le 4 p.length ++ fmd p.length p) ∧ (at' t 5 = at' t' 5 ∧ at' t 6 = at' t' 6) ∧ at' t 7 = at' s 7 ∧ at' t' 7 = at' s' 7
  | [], _, _, _, _, _, _, h, h', e => by cases h; cases h'; exact ⟨rfl, e, rfl, rfl⟩
  | x :: pl, s, s', _, _, _, _, h, h', e => by
    simp only [List.mapM_cons, bind_assoc, pure_bind] at h h'
    obtain ⟨_, _, a, h⟩ := bind_inv h; obtain ⟨_, _, b, h⟩ := bind_inv h; obtain ⟨_, _, d, ⟨⟩⟩ := bind_inv h
    obtain ⟨_, _, a', h'⟩ := bind_inv h'; obtain ⟨_, _, b', h'⟩ := bind_inv h'; obtain ⟨_, _, d', ⟨⟩⟩ := bind_inv h'
    obtain ⟨rfl, -, a⟩ := get_inv a; obtain ⟨rfl, -, b⟩ := get_inv b; obtain ⟨rfl, l, a'⟩ := get_inv a'; obtain ⟨rfl, m, b'⟩ := get_inv b'
    obtain ⟨x1, x2, x3, x4⟩ := parts d d' (by simp only [a, b, a', b', e]; simp)
    refine ⟨?_, x2, by simp [x3, a, b], by simp [x4, a', b']⟩
    rw [List.map_cons, List.length_append, l, m, show x - 20 + min 20 x = x by omega, x1, a, a', e.1, e.2]
/-- The head of a form's core bytes, read from the form and its signed data; two_reads shows it is a prefix of Core.enc. -/
def core (f : Form) (s : Signed) : Str := ([le 4 (f.n + 65536 * s.R), le 4 f.l, le 4 f.ex, s.net.drop 32, le 8 (f.vbal % 2 ^ 64).toNat, le 8 f.fee,
  le 2 s.tp.length, s.tp] ++ f.as ++ s.outs ++ s.parts.map (fun p => le 4 p.length ++ fmd p.length p) ++ f.cms.take 1 ++ f.nf).flatten
def Agr (s s' : List Str) : Prop := (at' s 5 = at' s' 5 ∧ at' s 6 = at' s' 6) ∧ at' s 7 = at' s' 7
theorem two_reads {f : Form} {x z t t'} (p : c.pid.length = 31) (h : ext c f s = some (x, t)) (h' : f.clear c s' = some (z, t')) (e : Agr s s') : Agr t t' ∧ ∀ rt zd,
    core f z.1 <+: Core.enc ⟨f.n, x.R, f.l, f.ex, f.fee, f.vbal, (c.br f.t).bd, x.tp, rt, zd, f.as, f.cms, x.ll, f.nf⟩ := by
  have fin : ∀ {tp R ps a b d} rt zd, core f ⟨a, R, b, d, c.pid ++ 0 :: (c.br f.t).bd, tp, f.as, f.cms.tail, ps⟩ <+: Core.enc ⟨f.n, R, f.l, f.ex, f.fee, f.vbal, (c.br f.t).bd, tp, rt, zd,
      f.as, f.cms, ps.map fun p => le 4 p.length ++ fmd p.length p, f.nf⟩ := fun rt zd => by
    rw [Core.enc, List.flatten_append, core, List.append_cons c.pid, List.drop_left' (by simp [p])]; exact List.prefix_append _ _
  obtain ⟨ps, _, q', h'⟩ := bind_inv h'; obtain ⟨_, _, a1, h'⟩ := bind_inv h'; obtain ⟨_, _, a2, h'⟩ := bind_inv h'; obtain ⟨_, _, a2, a3⟩ := bind_inv a2
  obtain ⟨_, _, a4, h'⟩ := bind_inv h'; obtain ⟨_, _, a4, a5⟩ := bind_inv a4; obtain ⟨_, _, a6, ⟨⟩⟩ := bind_inv h'
  replace a1 := num_inv a1; replace a2 := num_inv a2; replace a4 := num_inv a4
  obtain ⟨rfl, a1⟩ := a1; obtain ⟨rfl, a2⟩ := a2; obtain ⟨rfl, a4⟩ := a4; obtain ⟨-, -, a6⟩ := get_inv a6
  obtain ⟨c1, c2, a3⟩ := many_inv a3; obtain ⟨d1, d2, a5⟩ := many_inv a5
  rw [c1] at a6
  rw [c1, c2, d1, d2]
  rw [ext] at h
  by_cases o : f.tl = 0
  · simp only [o, if_true, pure_bind] at h
    obtain ⟨_, _, q, h⟩ := bind_inv h; obtain ⟨_, _, b8, ⟨⟩⟩ := bind_inv h
    obtain ⟨rfl, x2, x3, x4⟩ := parts q q' e.1
    obtain ⟨-, -, b8⟩ := get_inv b8
    simp only [o, Nat.zero_min, List.take_zero, show val [] = 0 from rfl] at *
    exact ⟨by simp [Agr, b8, a6, a5, a4, a3, a2, a1, x2, x3, x4, e.2], fin⟩
  · simp only [o, if_false, bind_assoc, pure_bind] at h
    obtain ⟨_, _, b1, h⟩ := bind_inv h; obtain ⟨_, _, b2, h⟩ := bind_inv h; obtain ⟨_, _, b3, h⟩ := bind_inv h; obtain ⟨_, _, b4, h⟩ := bind_inv h
    obtain ⟨_, _, b5, h⟩ := bind_inv h; obtain ⟨_, _, b6, h⟩ := bind_inv h; obtain ⟨_, _, b7, h⟩ := bind_inv h; obtain ⟨_, _, q, h⟩ := bind_inv h
    obtain ⟨_, _, b8, ⟨⟩⟩ := bind_inv h
    replace b1 := num_inv b1; replace b2 := num_inv b2; replace b3 := get_inv b3; replace b4 := num_inv b4; replace b5 := get_inv b5
    obtain ⟨rfl, b1⟩ := b1; obtain ⟨rfl, b2⟩ := b2; obtain ⟨rfl, -, b3⟩ := b3; obtain ⟨rfl, b4⟩ := b4
    obtain ⟨rfl, -, b5⟩ := b5; obtain ⟨-, -, b6⟩ := get_inv b6; obtain ⟨-, -, b7⟩ := get_inv b7; obtain ⟨-, -, b8⟩ := get_inv b8
    obtain ⟨rfl, x2, x3, x4⟩ := parts q q' (by simp only [b7, b6, b5, b4, b3, b2, b1, e.1, Nat.reduceEqDiff, if_false, and_self])
    simp only [Agr, show min f.tl 1 = 1 by omega, b8, x3, b7, b6, b5, b4, b3, b2, b1, a6, a5, a4, a3, a2, a1, x2, x4, e.2, Nat.reduceEqDiff, if_false, if_true, and_self, true_and]
    exact fin
variable {net : Net} {g : Log}
/-- Each form, with its signed data, is the head of what nx digests. -/
def Cored (ys : List Mined) (tx : List (Form × Signed)) : Prop := ∀ z ∈ tx, ∃ y ∈ ys, y.f = z.1 ∧ ∀ x ∈ y.st, core z.1 z.2 <+: x.pre
theorem cored (p : c.pid.length = 31) {v : LS} : ∀ {fs xs ys l s s' t t'}, (fs.mapM (ext c) : Rd _) s = some (xs, t) → (fs.mapM (Form.clear c ·) : Rd _) s' = some (l, t') → Agr s s' →
    mines c net g v fs xs = some ys → l.length = fs.length ∧ Cored ys (fs.zip (l.map Prod.fst))
  | [], _, _, _, _, _, _, _, _, h, _, _ => by cases h; exact ⟨rfl, nofun⟩
  | f :: fs, _, _, _, _, _, _, _, h, h', e, m => by
    rw [List.mapM_cons] at h h'
    obtain ⟨x, _, a, h⟩ := bind_inv h; obtain ⟨_, _, b, ⟨⟩⟩ := bind_inv h; obtain ⟨z, _, a', h'⟩ := bind_inv h'; obtain ⟨_, _, b', ⟨⟩⟩ := bind_inv h'
    obtain ⟨y, u, m⟩ := Option.bind_eq_some_iff.1 m
    obtain ⟨ys, m', rfl⟩ := Option.map_eq_some_iff.1 m
    obtain ⟨e', k⟩ := two_reads p a a' e
    obtain ⟨n, r⟩ := cored p b b' e' m'
    simp only [mine, bind, pure, Option.bind_eq_some_iff, Option.some.injEq, test_eq, exists_const] at u
    obtain ⟨-, _, -, _, -, _, -, _, -, -, -, -, rfl⟩ := u
    exact ⟨congrArg (· + 1) n, List.forall_mem_cons.2 ⟨⟨_, .head _, rfl, List.forall_mem_map.2 fun _ _ => k _ _⟩, fun z w => (r z w).imp fun _ => .imp_left (.tail _)⟩⟩
theorem len_map {f : α → Rd β} : ∀ {l : List α} {s r t}, (l.mapM f : Rd _) s = some (r, t) → r.length = l.length
  | [], _, _, _, h => by cases h; rfl
  | _ :: _, _, _, _, h => by
    rw [List.mapM_cons] at h
    obtain ⟨_, _, -, h⟩ := bind_inv h; obtain ⟨_, _, b, ⟨⟩⟩ := bind_inv h
    exact congrArg (· + 1) (len_map b)
def Lax (c : Cfg) (net : Net) (g : Log) (tx : List (Form × Signed)) (ys : List Mined) : Prop := (∀ y ∈ ys, ∃ ch, Fine c net g ch y) ∧ Cored ys tx
theorem lax_ok (ok : c.Ok) {v ch ys b k} (I : Inv c g v ch ys) (L : Lax c net g ch.txs ys) (h : v.lax c net g b = some k) :
    ∃ ch', ch.add c b = some ch' ∧ Lax c net g ch'.txs (ys ++ k.ys) := by
  have B := @Option.bind_eq_some_iff
  obtain ⟨cs, hc, h⟩ := B.1 h; obtain ⟨⟨⟨ms, fs⟩, r0⟩, hu, h⟩ := B.1 h; obtain ⟨⟨xs, r1⟩, hx, h⟩ := B.1 h; obtain ⟨zs, hz, h⟩ := B.1 h; obtain ⟨_, -, h⟩ := B.1 h
  obtain ⟨_, -, h⟩ := B.1 h; obtain ⟨_, -, h⟩ := B.1 h; obtain ⟨l, hv, h⟩ := B.1 h; obtain ⟨_, e, ⟨⟩⟩ := B.1 h
  refine ⟨⟨ch.len + 1, ch.mints ++ ms, ch.forms ++ fs, ch.txs ++ l.1, ch.moves ++ l.2⟩, ?_, List.forall_mem_append.2 ⟨L.1, fun y m => ⟨ch, (mines_ok I hz).2 y m⟩⟩,
    List.forall_mem_append.2 ⟨fun z m => (L.2 z m).imp fun _ => .imp_left (List.mem_append_left _), fun z m => .imp (fun _ => .imp_left (List.mem_append_right _)) ?_⟩⟩
  · rw [I.len] at hu hv
    show (cols b).bind (fun cs => ((rdBlk c ch.len b.length).run' cs).bind _) = _
    rw [hc, Option.bind_some, StateT.run', hu]
    exact congrArg (Option.bind · _) hv
  · obtain ⟨⟨_, _⟩, hv', rfl⟩ := Option.map_eq_some_iff.1 hv
    obtain ⟨_, _, a, hv'⟩ := bind_inv hv'; obtain ⟨f, _, d, hv'⟩ := bind_inv hv'; obtain ⟨l, _, u, ⟨⟩⟩ := bind_inv hv'
    obtain rfl : f = fs := (List.map_fst_zip (by rw [List.length_map, len_map u])).symm.trans (test_eq.1 e)
    have x : Keeps (rdBlk c v.len b.length) := .bind (.bind (.leb (by decide) _) fun _ => .bind (.get (by decide) _) fun _ => .bind (.leb (by decide) _) fun _ =>
      .bind (.many (.get (by decide) _) _) fun _ => .pure _) fun _ => .bind (.forms _ _) fun _ => .pure _
    have y := fun j l => (x _ _ _ hu j l).trans ((Keeps.forms _ _ _ _ _ d j l).trans (Keeps.bind (.leb (by decide) _) (.many (.get (by decide) _)) _ _ _ a j l)).symm
    exact (cored ok.pid hx u ⟨⟨y 5 (by decide), y 6 (by decide)⟩, y 7 (by decide)⟩ hz).2 z m
theorem mines_f {v : LS} : ∀ {fs xs zs}, mines c net g v fs xs = some zs → zs.map (·.f) = fs
  | [], _, _, h => by cases h; rfl
  | _ :: _, [], _, h => nomatch h
  | f :: fs, x :: xs, _, h => by
    obtain ⟨y, u, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨zs, b, rfl⟩ := Option.map_eq_some_iff.1 h
    simp only [mine, bind, pure, Option.bind_eq_some_iff, Option.some.injEq, test_eq, exists_const] at u
    obtain ⟨-, _, -, _, -, _, -, _, -, -, -, -, rfl⟩ := u
    exact congrArg _ (mines_f b)
theorem step_lax {v v' : LS} {b k} (h : v.step c net g b = some (v', k)) : v.lax c net g b = some k := by
  have B := @Option.bind_eq_some_iff
  obtain ⟨_, a1, h⟩ := B.1 h; obtain ⟨_, a2, h⟩ := B.1 h; obtain ⟨_, a3, h⟩ := B.1 h; obtain ⟨_, -, h⟩ := B.1 h; obtain ⟨_, -, h⟩ := B.1 h; obtain ⟨_, a4, h⟩ := B.1 h
  obtain ⟨_, -, h⟩ := B.1 h; obtain ⟨_, -, h⟩ := B.1 h; obtain ⟨_, -, h⟩ := B.1 h; obtain ⟨_, a5, h⟩ := B.1 h; obtain ⟨_, a6, h⟩ := B.1 h; obtain ⟨_, a7, h⟩ := B.1 h
  obtain ⟨_, a8, h⟩ := B.1 h; obtain ⟨_, a9, h⟩ := B.1 h; obtain ⟨_, -, ⟨⟩⟩ := B.1 h
  exact B.2 ⟨_, a1, B.2 ⟨_, a2, B.2 ⟨_, a3, B.2 ⟨_, a4, B.2 ⟨_, a5, B.2 ⟨_, a6, B.2 ⟨_, a7, B.2 ⟨_, a8, B.2 ⟨(), test_eq.2
    ((signsB_ok (test_eq.1 a9).2).1.trans (mines_f a4)), rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem run_lax (ok : c.Ok) : ∀ (bs) {v ch ys v' ks}, Inv c g v ch ys → Lax c net g ch.txs ys → LS.run c net g v bs = some (v', ks) → ∃ ch',
    bs.foldlM (Chain.add c) ch = some ch' ∧ Inv c g v' ch' (ys ++ ks.flatMap (·.ys)) ∧ Lax c net g ch'.txs (ys ++ ks.flatMap (·.ys))
  | [], _, _, _, _, _, I, L, h => by cases h; exact ⟨_, rfl, by simpa using I, by simpa using L⟩
  | b :: bs, v, ch, ys, _, _, I, L, h => by
    obtain ⟨⟨s1, k⟩, a, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨s2, ks⟩, u, ⟨⟩⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨c1, x, -, y, -⟩ := step_ok ok I a
    obtain ⟨_, x0, z⟩ := lax_ok ok I L (step_lax a)
    cases x.symm.trans x0
    rw [List.foldlM_cons, x, List.flatMap_cons, ← List.append_assoc]
    exact run_lax ok bs y z u
/-- **Stray on witnesses**: names and leaves of a form with witnesses come from tags 7, 10, 11, 13. -/
theorem stray {ch y} {Kn K1 : Str → Prop} (F : Fine c net g ch y) (r : ∀ x ∈ y.st, ∃ q w, Tie K1 x q ∧ Rel c Kn x q w) {d} (a : Kn (frame 26 0 d))
    (b : K1 (two 12 0 (H (frame 26 0 d)) [])) (nc : No (·.take 62) Kn) (s1 : No nmf K1) : ¬ (name (H (frame 26 0 d)) ∈ y.f.nf ++ y.f.as ∨ (H (frame 26 0 d)).take 62 ∈ y.f.cms) := by
  have ne : ∀ {t i u v}, t < 26 → i < 2 ^ 51 → frame 26 0 d ≠ two t i u v := fun l m e => absurd (frame_inj (by omega) (by omega) e).1.1 (by omega)
  have nm : ∀ {n p s}, Names K1 n p → Kn s → p = H s → name (H (frame 26 0 d)) = n → frame 26 0 d = s := by
    rintro _ _ s ⟨u, rfl⟩ v rfl e; exact nc.full a v (s1.name b u (by simp) e)
  have yc : ∀ (i : InW) {f}, f < 2 ^ 51 → frame 26 0 d ≠ i.yc c f := fun i f l => by unfold InW.yc; split <;> exact ne (by decide) l
  have k : ∀ i < (y.f.n + 1) / 2, ∃ x q w, Derived c x ch y i ∧ x.Fits ∧ Tie K1 x q ∧ Rel c Kn x q w := fun i l =>
    let ⟨x, m, e⟩ := F.2.2.1 i l; let ⟨q, w, u⟩ := r x (List.mem_of_getElem? m); ⟨x, q, w, e, (F.2.2.2 x (List.mem_of_getElem? m)).1, u⟩
  obtain ⟨l1, l2, l3⟩ := F.1.1.len
  rw [List.mem_append]
  rintro ((h | h) | h) <;> obtain ⟨i, l, e⟩ := List.getElem_of_mem h
  · by_cases u : i < y.f.n
    · obtain ⟨x, q, w, D, f, t, r⟩ := k (i / 2) (by omega)
      have v := Nat.mod_lt i two_pos
      refine yc _ (by have := f.1; omega) (nm (t.n0 _ v) (r.y0 _ v).1 (r.y0 _ v).2 ?_)
      rw [(D.nf _ v).1, Nat.div_add_mod, if_pos u, List.getD_eq_getElem _ _ l, e]
    · split_ifs at l3 with p <;> [skip; omega]
      obtain ⟨x, q, w, D, f, t, r⟩ := k ((i - y.f.n) / 2) (by omega)
      have v := Nat.mod_lt (i - y.f.n) two_pos
      have p : x.p = 1 := by rw [D.nums.2.1, p]; rfl
      refine yc _ (by have := f.1; omega) (nm (t.n1 p _ v) (r.y1 p _ v).1 (r.y1 p _ v).2 (Option.some.inj (Eq.trans ?_ ((D.nf _ v).2 p (by omega)))))
      rw [Nat.div_add_mod, Nat.add_sub_cancel' (by omega), List.getElem?_eq_getElem l, e]
  · obtain ⟨x, q, w, D, f, t, r⟩ := k i (by omega)
    exact ne (by decide) (by have := f.1; omega) (nm t.a (r.B.1 (w.Bc c x) (by simp)) r.B.2.1 (Option.some.inj (Eq.trans (by rw [List.getElem?_eq_getElem l, e]) D.a.1)))
  · obtain ⟨x, q, w, D, f, t, r⟩ := k (i / 2) (by omega)
    obtain ⟨-, o1, o2, o3⟩ := r.outs _ (Nat.mod_lt i two_pos)
    refine ne (by decide) o1 (nc a o2 (Eq.trans ?_ o3))
    rw [D.cm _ (Nat.mod_lt i two_pos), Nat.div_add_mod, List.getD_eq_getElem _ _ l, e]
end ByteValidator.LaxLedger
