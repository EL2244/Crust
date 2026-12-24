import Acceptance.AcceptanceProofs.EmptyBlocks
/-! The block with the payment. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator.LedgerBytes
open ExecLedger CallFormat
attribute [local irreducible] H hc block tq grow shut zid name fmd climb ByteValidator.dig
variable {c : Cfg} {W : Wal} {X : Type} {fl : Nets X} {L : ℕ} {g : Log}
section
variable {β : Type} {k n : ℕ} {s : List Str} {z : Option (β × List Str)}
theorem Get {f : Str → Rd β} (a r : Str) (e : s.getD k [] = a ++ r) (l : a.length = n) (h : f a (s.set k r) = z) : (get k n >>= f) s = z := (bind_eq (get_app a r e l)).trans h
theorem Num {f : ℕ → Rd β} (x) {r} (e : s.getD k [] = le n x ++ r) (l : x < 256 ^ n) (h : f x (s.set k r) = z) : (num k n >>= f) s = z := (bind_eq (num_app r e l)).trans h
theorem Leb {f : ℕ → Rd β} (x r) (e : s.getD k [] = lebE 5 x ++ r) (l : x < 2 ^ 27) (h : f x (s.set k r) = z) : (leb k 5 >>= f) s = z := (bind_eq (leb_app r 4 e (by omega))).trans h
theorem Many {f : List Str → Rd β} {w} (l : List Str) (r) (a : k < s.length) (e : s.getD k [] = l.flatten ++ r) (b : l.length = n) (u : ∀ x ∈ l, x.length = w)
    (h : f l (s.set k r) = z) : (many (get k w) n >>= f) s = z := b ▸ (bind_eq (many_get r l a e u)).trans h
theorem nil (a : Str) : a = a ++ [] := (List.append_nil a).symm
end
theorem num0 (k) : num k 0 = pure 0 := funext fun s => by
  rw [num_app (x := 0) _ rfl (by decide)]
  by_cases h : k < s.length <;> simp [pure, StateT.pure, h, List.set_eq_of_length_le, not_lt.1]
theorem parts_eq {α : Type} (t : ℕ → Str → α) (p q : Str) (a0 a1 a2 a3 a4 : Str) (cs) : ([p.length, q.length].mapM fun x => do
    let u ← get 5 (min 20 x); let r ← get 6 (x - 20); pure (t x (r ++ u)) : Rd _) (a0 :: a1 :: a2 :: a3 :: a4 :: (ptl p ++ ptl q) :: (phd p ++ phd q) :: cs) =
    some ([t p.length p, t q.length q], a0 :: a1 :: a2 :: a3 :: a4 :: [] :: [] :: cs) := by
  have l : ∀ p : Str, (ptl p).length = min 20 p.length ∧ (phd p).length = p.length - 20 ∧ phd p ++ ptl p = p := fun p => ⟨by simp [ptl]; omega, by simp [phd], List.take_append_drop _ _⟩
  simp only [List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind]
  exact Get _ _ rfl (l p).1 <| Get _ _ rfl (l p).2.1 <| Get (ptl q) _ (nil _) (l q).1 <| Get (phd q) _ (nil _) (l q).2.1 (by rw [(l p).2.2, (l q).2.2]; rfl)
theorem rlog_eq {sl : Str} (l : sl.length < 2 ^ 27) (a0 a1 a2 a3 a4 a5 a6 a7 a8 : Str) : rlog [a0, a1, a2, a3, a4, a5, a6, a7, a8, [1, 0, 0, 0, 0, 1, 1], lebE 5 sl.length ++ sl, []] =
    some ([([0], sl)], [a0, a1, a2, a3, a4, a5, a6, a7, a8, [], [], []]) := by
  refine Leb 1 _ rfl (by decide) <| Get [0, 0] _ rfl rfl <| Leb 0 _ rfl (by decide) ?_
  simp only [many, bind_assoc, pure_bind]
  exact Get [0] _ rfl rfl <| Leb 1 _ rfl (by decide) <| Get [1] [] rfl rfl <| Leb _ sl rfl l <| Get sl _ (nil _) rfl
    (by rw [if_pos ⟨by decide, by decide, .inl trivial, by decide, nil _, rfl⟩]; rfl)
theorem nf_len : (W.form c).nf.length = (if c.pb W.l then 2 * 2 else 2) ∧ ∀ y ∈ (W.form c).nf, y.length = 32 := by
  cases e : c.pb W.l <;> simp [Wal.form, Wal.names, Note.nf, e]
def sgn (W : Wal) (c : Cfg) : Signed := ⟨2, 1, 0, 0, c.pid ++ 0 :: c.b0.bd, [], (W.form c).as, (W.form c).cms.tail, [W.p0, W.p1]⟩
theorem fmd_len (i d) : (fmd i d).length = 32 := by simp [fmd]
theorem climb_len (t p y n) : (climb t p y (n + 1)).length = 64 := by rw [climb, H_len]
variable (ok : W.Ok c fl L)
include ok
theorem w_eq : let w := W.l % 2 ^ 15 + 2 ^ 15 * W.fee; w < 2 ^ 66 ∧ w / 2 ^ 66 % 4 = 0 ∧ w / 2 ^ 70 % 2 = 0 ∧ w / 2 ^ 68 % 2 = 0 ∧ w / 2 ^ 69 % 2 = 0 ∧
    W.t - (W.t + 2 ^ 15 - w % 2 ^ 15) % 2 ^ 15 = W.l ∧ w / 2 ^ 15 % 2 ^ 51 = W.fee ∧ min 1 c.b0.rs = 1 ∧ w % 2 ^ 15 = W.l % 2 ^ 15 := by
  have := ok.val; have := ok.time; have := ok.net.2.2.1; unfold Wal.Time at *; omega
theorem forms_eq (c0 st sl) {n} (h : 0 < n) : forms c W.t n (W.cols c c0 st sl) =
    some ([W.form c], [c0, [], [], [], [], ptl W.p0 ++ ptl W.p1, phd W.p0 ++ phd W.p1, [], st, [1, 0, 0, 0, 0, 1, 1], lebE 5 sl.length ++ sl, []]) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  have w := w_eq ok
  have := ok.len.2
  rw [forms]
  beta_reduce
  rw [if_neg (by simp [Wal.cols, le]), form, bind_assoc]
  refine Num (W.l % 2 ^ 15 + 2 ^ 15 * W.fee) rfl (by omega) ?_
  simp only [w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2.1, w.2.2.2.2.2.1, w.2.2.2.2.2.2.1, Nat.reduceEqDiff, if_false, pure_bind, mul_zero, num0, zero_add, Nat.reduceMod]
  rw [many, many, many]
  simp only [bind_assoc, pure_bind]
  exact Leb _ _ rfl (by omega) <| Leb W.p1.length _ (nil _) (by omega) <| Many (W.form c).as _ (by decide : 2 < 12) (nil _) rfl (by simp [Wal.form]) <|
    Many (W.form c).cms _ (by decide : 3 < 12) (nil _) rfl (by simp [Wal.form]) <| Many (W.form c).nf _ (by decide : 4 < 12) (nil _) nf_len.1 nf_len.2 (bind_eq (forms_nil _ _ _ rfl))
omit ok in
theorem core_gen {l fee} {bd rt zd c0 : Str} {as cm ll nf : List Str} (a : l < 2 ^ 32 ∧ fee < 2 ^ 64) (b : [bd, c0, rt, zd].map List.length = [32, 62, 64, 32])
    (u : as.map List.length = [32] ∧ cm.map List.length = [62] ∧ ll.map List.length = [36, 36]) (n : nf.length = (if c.pb l then 2 * 2 else 2) ∧ ∀ y ∈ nf, y.length = 32) :
    let k : Core := ⟨2, 1, l, 0, fee, 0, bd, [], rt, zd, as, c0 :: cm, ll, nf⟩; coreOf c k.enc = k ∧ k.enc.length ≤ 80 * 7 := by
  intro k
  have e : k.enc = le 2 2 ++ (le 2 1 ++ (le 4 l ++ (le 4 0 ++ (bd ++ (le 8 0 ++ (le 8 fee ++ (le 2 0 ++ (as.flatten ++ (cm.flatten ++ (ll.flatten ++
      (c0 ++ (nf.flatten ++ (rt ++ zd))))))))))))) := by
    simp only [k, Core.enc, Core.vb, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_assoc, List.append_nil, List.take_succ_cons, List.take_zero, Int.zero_emod,
      (by decide : le 4 (2 + 65536 * 1) = le 2 2 ++ le 2 1)]; rfl
  have f : ∀ {l : List Str} {n w}, l.map List.length = .replicate n w → l.length = n ∧ ∀ y ∈ l, y.length = w := fun h => by simpa using List.eq_replicate_iff.1 h
  simp only [List.map, List.cons.injEq] at b
  have v : nf.map List.length = .replicate nf.length 32 := List.eq_replicate_iff.2 (by simpa using n.2)
  suffices Core.dec c [k.enc] = some (k, [[]]) from ⟨by rw [coreOf, StateT.run', this]; rfl, by rw [e]; simp [u, b, v, n.1]; split <;> omega⟩
  rw [e]
  exact Num 2 rfl (by decide) <| Num 1 rfl (by decide) <| Num _ rfl (by omega) <| Num 0 rfl (by decide) <| Get _ _ rfl b.1 <| Num 0 rfl (by decide) <| Num _ rfl (by omega) <|
    Num 0 rfl (by decide) <| Get [] _ rfl rfl <| Many as _ Nat.one_pos rfl (f (n := 1) u.1).1 (f (n := 1) u.1).2 <| Many cm _ Nat.one_pos rfl (f (n := 1) u.2.1).1 (f (n := 1) u.2.1).2 <|
    Many ll _ Nat.one_pos rfl (f (n := 2) u.2.2).1 (f (n := 2) u.2.2).2 <| Get _ _ rfl b.2.1 <| Many nf _ Nat.one_pos rfl n.1 n.2 <| Get _ _ rfl b.2.2.1 <| Get zd _ (nil _) b.2.2.2.1 rfl
theorem core_eq {zd : Str} (h : zd.length = 32) : coreOf c (W.core c zd).enc = W.core c zd ∧ (W.core c zd).enc.length ≤ 80 * 7 := by
  have := ok.val; have := ok.time; have b := ok.net.2.1; unfold Wal.Time at *
  obtain ⟨x, y, e, l⟩ : ∃ x y : Str, (W.form c).cms = [x, y] ∧ x.length = 62 ∧ y.length = 62 := ⟨_, _, rfl, by simp⟩
  rw [Wal.core, e]
  exact core_gen (by omega) (by simp [b, h, climb_len, l]) (by simp [Wal.form, fmd_len, l]) nf_len
theorem steps : ∃ ty : Str, ∃ r, ty.length = 32 ∧ fl.net.steps.getD 0 [] = (fl.k0.tb.K, ty) :: r ∧ (fl.net.steps.getD 0 []).findIdx (c.ix W.l ≤ ·.1) = 0 := by
  obtain ⟨⟨k, ty⟩, e, u⟩ := List.map_eq_singleton_iff.1 ok.net.2.2.2.1
  obtain ⟨rfl, l⟩ := Prod.mk.inj u
  have e := (List.take_append_drop 1 _).symm.trans (congrArg (· ++ _) e)
  exact ⟨ty, _, l, e, by rw [e]; simp [List.findIdx_cons, ok.net.2.2.2.2.1]⟩
theorem br0 {t} (l : t ≤ W.t) : c.br t = c.b0 := by rw [Cfg.br, List.filter_eq_nil_iff.2 fun z m => by have := ok.first z m; simp; omega]; rfl
theorem recs_ok (e) : (∀ r ∈ recs0 e, r.length = 136 + 64 * ntops r ∧ ntops r ≤ 342) ∧ ((recs0 e).map ntops).sum ≤ e := by
  have r := fun f => rec_one f (k := []) (by decide)
  refine ⟨List.forall_mem_map.2 fun f _ => by have := r f; omega, ?_⟩
  induction e with
  | zero => rfl
  | succ e ih =>
    rw [recs0] at ih ⊢
    rw [List.range_succ, List.map_append, List.map_append, List.sum_append]
    have := (r e).2.1
    simp only [List.map, List.sum_cons, List.sum_nil]; omega
theorem stmt_ok {zd y z} (l : [zd, y.1, z.1].map List.length = [32, 32, 32]) {st : Str} (h : st.length = 420) (as) : let x := W.stmt c fl.net zd y z
    (x.fill st as).Fits ∧ x.K = fl.k0.tb.K ∧ x.step = 0 ∧ x.m = (sgn W c).m := by
  have := ok.val; have := ok.time; have n := ok.net; unfold Wal.Time Wal.NetOk at *
  obtain ⟨ty, _, t, e, u⟩ := steps ok
  simp only [List.map, List.cons.injEq] at l
  have k : (W.stmt c fl.net zd y z).K = fl.k0.tb.K ∧ (W.stmt c fl.net zd y z).ty = ty := by
    simp only [Wal.stmt, Core.grp, Wal.core, no0]; erw [u]; rw [e]; exact ⟨rfl, rfl⟩
  refine ⟨⟨⟨k.1.trans_lt (by omega), n.2.2.2.2.1.trans_eq k.1.symm, Bool.toNat_lt _, (by omega : W.l < _), le_rfl, (by decide : 2 < 4096), (by decide : 2 * 0 < 2), (by omega : W.fee < _),
    (by decide : 0 < 2 ^ 51), (by decide : 0 < 2 ^ 51), (by decide : 1 ≤ 16), by simp [Stmt.fill, Wal.stmt, Core.grp, Wal.core, recs0]⟩, ?_, fun r m => ((recs_ok ok _).1 r m).1⟩, k.1, by simp only [Wal.stmt, Core.grp, Wal.core, no0]; exact u, ?_⟩
  · simp only [Stmt.fill, k.2]
    cases v : c.pb W.l <;> simp [Wal.stmt, Core.grp, Wal.core, Wal.form, Wal.names, Note.nf, Core.m, idw, idsOf, chunks, prev, climb_len, n.1.pid, l, t, h, v]
  · have : ∀ p : Str, (le 4 p.length ++ fmd p.length p).drop 4 = fmd p.length p := fun p => List.drop_left' (ExecLedger.le_len _ _)
    simp only [Wal.stmt, Core.grp, Core.m, Signed.m, Signed.txc, sgn, Wal.core, List.map, this, Core.vb, Signed.tpc, zf, n.1.pid, List.cons_append, List.flatten_cons, List.append_assoc]
    unfold fmd; rfl
end ByteValidator.LedgerBytes
