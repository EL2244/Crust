import Hiding.Proofs.ColumnReaders
import Hiding.Proofs.OweInterface
/-! owe: sealed, it is taken; taken, it is owed with any stubs. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator.LaxLedger
open ExecLedger LedgerBytes
attribute [local irreducible] H hc tq
variable {α β : Type} {c : Cfg} {net : Net} {g g' : Log} {v : LS} {b : Str} {k : Blk}
section
variable (A : ∀ p, p[0]! < 4 → g' p = g p)
include A
theorem go_low {a} (h : a = 1 ∨ a = 2) (F : Pt × List Pt → Ans → α) : ∀ n i f r c p d o, ((gbGo g' a n i f r c p d o).bind fun z => (g' z.1).map (F z)) = (gbGo g a n i f r c p d o).bind fun z => (g z.1).map (F z)
  | 0, _, _, _, _, _, _, _ => congrArg (Option.map _) (A _ (by rcases h with rfl | rfl <;> exact of_decide_eq_true rfl))
  | n + 1, _, _, _, _, _, _, _ => by simp only [gbGo, Option.bind_assoc, go_low h F n]; rw [A _ (by rcases h with rfl | rfl <;> exact of_decide_eq_true rfl)]
theorem low : (LS.step c net g' = LS.step c net g ∧ LS.init c g' = LS.init c g) ∧ LS.lax c net g' = LS.lax c net g ∧ ∀ ru, more c net ru g' = more c net ru g := by
  have d : ∀ r s n, ByteValidator.dig g' 1 r s n = ByteValidator.dig g 1 r s n := fun _ _ _ => go_low A (.inl rfl) ..
  have z : zc g' = zc g := by funext; exact congrArg (Option.map _) (go_low A (.inr rfl) ..)
  have i : zid g' = zid g := by funext; simp only [zid, z]
  have a : FS.add g' = FS.add g := by funext; simp only [FS.add, nrStep, d]
  have f : ∀ f l i w, zf2 g' f i w l = zf2 g f i w l := fun f l => by induction l using List.twoStepInduction <;> simp only [zf2, z, *, implies_true]
  have m : ∀ s fs xs, mines c net g' s fs xs = mines c net g s fs xs := fun s fs => by
    induction fs <;> rintro (_ | _) <;> simp only [mines, mine, i, d, *]
  exact ⟨⟨by funext; simp only [LS.step, m, grow, shut, FS.close, a, f, z], by simp only [LS.init, files0, nrOf, d]⟩, by funext; simp only [LS.lax, m], fun _ => by funext; unfold more; rw [i]⟩
end
attribute [local irreducible] grow shut zid
theorem adds_eq {X : Type} {M : Mods X} {fl r} (h : proofs M c fl g k = .ok r) : (r.1.seals.length, r.1.octets.length, r.1.apps.length) = k.adds := by
  simp only [proofs, bind_ok, orE_ok, pure_ok, test_ok] at h
  obtain ⟨os, e1, u, e2, -, -, zs, e3, ap, e4, rfl⟩ := h
  simp only [Blk.adds, ixOf, List.length_map, ← (mapE e3).length_eq, ← (mapO e2).length_eq, ← (mapO e4).length_eq, List.length_flatten]
  rw [show os.map List.length = k.ys.map fun y => (y.st.length + 7) / 8 from List.forall₂_eq_eq_eq ▸ List.rel_map (R := fun o (y : Mined) => octets g y.st = some o)
    (fun _ _ h => (mapO h).length_eq.symm.trans List.length_range) (mapO e1).flip]
def Twin (v v' : VS) : Prop := (v'.s = v.s ∧ v'.m = v.m) ∧ (v'.R.seals.length, v'.R.octets.length, v'.R.apps.length) = (v.R.seals.length, v.R.octets.length, v.R.apps.length)
theorem twin (A : ∀ p, p[0]! < 4 → g' p = g p) {nf r} (bs : List Str) : ∀ {v v'}, after theM c nf g r bs = some v → after theM c nf g' r bs = some v' → Twin v v' := by
  induction bs using List.reverseRecOn with
  | nil => intro v v' a b; rw [after_nil, VS.init] at a b; rw [(low (net := ⟨[]⟩) A).1.2, a] at b; cases b; exact ⟨⟨rfl, rfl⟩, rfl⟩
  | append_singleton bs z ih =>
    intro v v' a b
    simp only [after_snoc, Option.bind_eq_some_iff, to_ok, VS.step, bind_ok, orE_ok, pure_ok, (low A).1.1, (low A).2.2] at a b
    obtain ⟨u, x, q, y, -, -, m, e, p, w, -, -, rfl⟩ := a
    obtain ⟨u', x', q', y', -, -, m', e', p', w', -, -, rfl⟩ := b
    obtain ⟨⟨t1, t2⟩, t⟩ := ih x x'
    rw [t1] at y' e'; cases y.symm.trans y'; rw [t2] at e'; cases e.symm.trans e'
    have := (adds_eq w').trans (adds_eq w).symm
    simp only [Twin, Prod.mk.injEq, List.length_append, true_and] at *; omega
/-! Column 8 -/
def R8 (S : Str) (o : ℕ) (s s' : List Str) : Prop := (∀ j, j ≠ 8 → at' s' j = at' s j) ∧ at' s' 8 = S.drop o ∧ (at' s' 8).length = (at' s 8).length
theorem Prs.mono {A B : ℕ → Prop} (h : ∀ j, A j → B j) {p : Rd α} (x : Prs A p) : Prs B p := by
  induction x with
  | pure => exact .pure _
  | fail => exact .fail
  | get a => exact .get (h _ a) _
  | bind _ _ a b => exact .bind a b
theorem Prs.r8 {p : Rd α} (x : Prs (· ≠ 8) p) {S o s s' a t} (h : p s = some (a, t)) (r : R8 S o s s') : ∃ t', p s' = some (a, t') ∧ R8 S o t t' :=
  ((x.all h).2 s' r.1).imp fun _ y => ⟨y.1, y.2, by rw [((x.all y.1).1 8).2 (· rfl), ((x.all h).1 8).2 (· rfl)]; exact r.2⟩
theorem forms_r8 {t S o} : ∀ {n n' s s' l u}, forms c t n s = some (l, u) → l.length < n → l.length ≤ n' → R8 S o s s' → ∃ u', forms c t n' s' = some (l, u') ∧ R8 S o u u'
  | n + 1, n', s, s', _, _, h, a, b, r => by
    rw [forms] at h
    beta_reduce at h
    split_ifs at h with e
    · cases h; exact ⟨_, forms_nil _ _ _ ((r.1 1 (by decide)).trans e), r⟩
    · obtain ⟨f, _, u, h⟩ := bind_inv h; obtain ⟨l, _, w, ⟨⟩⟩ := bind_inv h
      obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt b)
      obtain ⟨_, x, y⟩ := ((prs t f).1.1.mono (by omega)).r8 u r
      exact (forms_r8 w (Nat.lt_of_succ_lt_succ a) (Nat.le_of_succ_le_succ b) y).imp fun _ => .imp_left fun z =>
        (if_neg (mt (r.1 1 (by decide)).symm.trans e)).trans ((bind_eq x).trans (bind_eq z))
def rx (S : Str) (z : Mined × Ext × ℕ) : Ext := {z.2.1 with stubs := sl S z.2.2 z.2.1.stubs.length}
def off (N : ℕ) (z : Mined × Ext × ℕ) : List (Stmt × ℕ × ℕ) := z.1.st.map fun x => (x, z.2.2 + 420 * (x.g / 8), if x.g < x.R then z.2.2 + (420 * ((z.1.st.length + 7) / 8) + 180 * x.g) else N)
def re (S : Str) (z : Mined × Ext × ℕ) : Mined := {z.1 with st := (off S.length z).map fun (x, i, j) => {x with stub := (S.drop i).take 420, as := (S.drop j).take 180}}
structure Sim (N : ℕ) (p : Rd Ext) : Prop where
  ok : ∀ s a t, p s = some (a, t) → a.stubs.length = N + 180 * a.R ∧ ∀ S o s' y, R8 S o s s' → (rx S (y, a, o)).stubs.length = a.stubs.length ∧
    ∃ t', p s' = some (rx S (y, a, o), t') ∧ R8 S (o + a.stubs.length) t t'
theorem Sim.bind {N} {p : Rd α} {f} (a : Prs (· ≠ 8) p) (b : ∀ x, Sim N (f x)) : Sim N (p >>= f) := ⟨fun _ _ _ h => let ⟨_, _, u, w⟩ := bind_inv h
  ((b _).1 _ _ _ w).imp_right fun z S o _ y r => let ⟨_, x, e⟩ := a.r8 u r; (z S o _ y e).imp_right (.imp fun _ => .imp_left (bind_eq x).trans)⟩
theorem Sim.last {N R tp ev sg ll} : Sim N (get 8 (N + 180 * R) >>= fun st => pure ⟨R, tp, ev, sg, st, ll⟩) := ⟨fun s _ _ h => by
  obtain ⟨_, _, u, ⟨⟩⟩ := bind_inv h
  obtain ⟨e, l, w⟩ := get_inv u
  refine ⟨l, fun S o s' y r => ?_⟩
  have n : (sl S o (N + 180 * R)).length = N + 180 * R := by rw [sl, ← r.2.1, List.length_take, r.2.2, ← List.length_take, ← e, l]
  have x := get_app (s := s') _ _ (r.2.1.trans (List.take_append_drop _ _).symm) n
  have z := (get_inv x).2.2
  simp only [rx, l]
  exact ⟨n, _, bind_eq x, fun j m => by rw [z, w, if_neg m, if_neg m, r.1 j m], by rw [z, if_pos rfl, r.2.1, List.drop_drop], by rw [z, w, if_pos rfl, if_pos rfl, List.length_drop, List.length_drop, r.2.2]⟩⟩
theorem sl_sl {S : Str} {o n a w} (h : a + w ≤ n) : sl (sl S o n) a w = (S.drop (o + a)).take w := by simp only [sl, List.drop_take, List.take_take, List.drop_drop]; rw [min_eq_left (by omega)]
theorem restub : ∀ {fs xs ys s t}, (fs.mapM (ext c) : Rd _) s = some (xs, t) → mines c net g v fs xs = some ys → ∀ o, ∃ L : List (Mined × Ext × ℕ), (ys = L.map (·.1) ∧ xs = L.map (·.2.1)) ∧
    ∀ S s', R8 S o s s' → ∃ t' o', (fs.mapM (ext c) : Rd _) s' = some (L.map (rx S), t') ∧ R8 S o' t t' ∧ mines c net g v fs (L.map (rx S)) = some (L.map (re S)) ∧
      ∀ z ∈ L, (rx S z).stubs.length = z.2.1.stubs.length
  | [], _, _, _, _, h, m, o => by cases h; cases m; exact ⟨[], ⟨rfl, rfl⟩, fun _ _ r => ⟨_, _, rfl, r, rfl, nofun⟩⟩
  | f :: fs, _, _, _, _, h, m, o => by
    rw [List.mapM_cons] at h ⊢
    obtain ⟨x, _, a, h⟩ := bind_inv h; obtain ⟨_, _, b, ⟨⟩⟩ := bind_inv h
    obtain ⟨y, u, m0⟩ := Option.bind_eq_some_iff.1 m
    obtain ⟨ys, m', rfl⟩ := Option.map_eq_some_iff.1 m0
    have s : Sim (420 * (((f.n + 1) / 2 + 7) / 8)) (ext c f) := by
      unfold ext
      refine iteInduction (fun _ => .bind (.pure _) fun _ => ?_) fun _ => .bind (.num (by decide) _) fun _ => .bind (.num (by decide) _) fun _ => .bind (.get (by decide) _) fun _ => .bind (.num (by decide) _) fun _ =>
        .bind (.get (by decide) _) fun _ => .bind (.get (by decide) _) fun _ => .bind (.get (by decide) _) fun _ => .bind (.pure _) fun _ => ?_ <;>
      exact .bind (.mapM (fun _ => .bind (.get (by decide) _) fun _ => .bind (.get (by decide) _) fun _ => .pure _) _) fun _ => .last
    obtain ⟨n, s⟩ := s.1 _ _ _ a
    obtain ⟨L, ⟨rfl, rfl⟩, k⟩ := restub b m' (o + x.stubs.length)
    refine ⟨(y, x, o) :: L, ⟨rfl, rfl⟩, fun S s' r => ?_⟩
    obtain ⟨l, _, p, q⟩ := s S o s' y r
    obtain ⟨t', o', k1, k2, k3, k4⟩ := k S _ q
    refine ⟨t', o', (bind_eq p).trans (bind_eq k1), k2, Option.bind_eq_some_iff.2 ⟨_, ?_, congrArg _ k3⟩, List.forall_mem_cons.2 ⟨l, k4⟩⟩
    simp only [mine, bind, pure, Option.bind_eq_some_iff, Option.some.injEq, test_eq, exists_const] at u ⊢
    obtain ⟨t, _, h1, _, h2, _, h3, _, h4, co, fit, ids, rfl⟩ := u
    refine ⟨t, _, h1, _, h2, _, h3, _, h4, co, List.forall_mem_map.2 fun i m => ?_, ids, congrArg (Mined.mk _ _) ?_⟩
    · obtain ⟨⟨a1, a2, a3⟩, a4⟩ := fit _ (List.mem_map_of_mem m)
      refine ⟨⟨a1, ?_, a3⟩, a4⟩
      simp only [List.map_cons, List.map_nil, List.cons.injEq, chunks_at, apply_ite List.length, sl, List.length_take, List.length_drop] at a2 ⊢
      exact l ▸ a2
    · simp only [off, List.map_map, List.length_map, List.length_range]
      refine List.map_congr_left fun i m => ?_
      have := List.mem_range.1 m
      simp only [chunks_at, Function.comp, Core.grp, rx, n]
      rw [if_pos (show i / 8 < _ by omega), sl_sl (by omega)]
      congr 1
      by_cases p : i < x.R <;> simp only [p, if_true, if_false]
      exacts [by rw [← sl_sl (n := 420 * (((f.n + 1) / 2 + 7) / 8) + 180 * x.R) (by omega)]; simp only [sl, List.drop_drop], by simp]
def N (x : Stmt) : Stmt := {x with stub := [], as := []}
def nrm (k : Blk) : Blk := {k with ys := k.ys.map fun y => {y with st := y.st.map N}, xs := k.xs.map fun x => {x with stubs := zero x.stubs.length}, lists := k.lists.map fun l => (l.1.map N, [])}
theorem more_nrm {ru v' m} : more c net ru g v v' m b (nrm k) = more c net ru g v v' m b k := by
  have h : ∀ l : List Stmt, (l.map N).headD default = N (l.headD default) := by rintro (_ | _) <;> rfl
  unfold more
  simp only [nrm, List.zip_map, List.forIn_map, Prod.map, h, N, zero_len, List.length_map, List.flatMap_map, List.map_map, Function.comp_def, List.isEmpty_map, List.foldl_map,
    ne_eq, List.map_eq_nil_iff]
  rfl
theorem signs_nrm : ∀ ys tx, signsB (ys.map fun y : Mined => {y with st := y.st.map N}) tx = signsB ys tx
  | [], [] | [], _ :: _ | _ :: _, [] => rfl
  | _ :: ys, _ :: tx => by simp only [List.map_cons, signsB, signs_nrm ys tx, List.all_map]; rfl
theorem get_map [Inhabited α] [Inhabited β] {f : α → β} (h : f default = default) (l : List α) (j : ℕ) : (l.map f).toArray[j]! = f l.toArray[j]! := by
  simp only [List.getElem!_toArray, List.getElem!_eq_getElem?_getD, List.getElem?_map]; cases l[j]?; exacts [h.symm, rfl]
def rebuild (b : Str) (cs : List Str) : Str := b.take 164 ++ (hc 12 (cs.zipIdx.flatMap fun z => hc z.2 z.1) ++ body cs)
theorem built {cs : List Str} (l : 196 ≤ b.length) (n : cs.length = 12) (z : ∀ x ∈ cs, x.length < 2 ^ 28) : let b' := rebuild b cs; cols b' = some cs ∧ b'.take 164 = b.take 164 ∧
    b'.length ≤ 244 + (cs.map List.length).sum ∧ ∀ {ru v' m}, b'.length ≤ ru.r[9]! → cs.getD 0 [] = k.cols.getD 0 [] ∧ cs.getD 1 [] = k.cols.getD 1 [] →
      Too (more c net ru g v v' m b k) (more c net ru g v v' m b' {k with cols := cs}) := by
  intro b'
  have l : (b.take 164).length = 164 := List.length_take_of_le (by omega)
  have d0 : b'.take 164 = _ := List.take_left' l
  have d1 : b'.drop 164 = _ := List.drop_left' l
  have d2 : b'.drop (164 + 32) = _ := List.drop_drop.symm.trans ((congrArg _ d1).trans (List.drop_left' (hc_len _ _)))
  have hd : ∀ o n, o + n ≤ 164 → sub b' o n = sub b o n := fun o n x => by
    simpa only [sub, List.drop_take, List.take_take, min_eq_left (show n ≤ 164 - o by omega)] using congrArg (sub · o n) d0
  refine ⟨by rw [cols, d2, ← n, StateT.run', many_body cs z]; rfl, d0, by have := body_len cs z; simp only [b', rebuild, List.length_append, l, hc_len]; omega, fun {ru v' m} x y => ?_⟩
  unfold more
  refine .skip (decide_eq_true (x.trans (Nat.le_add_right ..))) ?_
  rw [show b'.take 4 = b.take 4 from hd 0 4 (by decide), hd 4 32 (by decide), hd 36 64 (by decide), hd 100 32 (by decide), hd 132 32 (by decide)]
  refine .bind fun _ => .skip (decide_eq_true ⟨d2, List.all_eq_true.2 fun x m => decide_eq_true (z x m)⟩) (.skip (decide_eq_true (by rw [sub, d1, List.take_left' (hc_len _ _)])) ?_)
  simp only [y]
  cases v'.anc.head? <;> cases v'.files[min (c.ix (v.len + 1)) 1023]? <;> dsimp only <;>
  repeat' first | exact ⟨fun _ _ => ⟨_, rfl⟩⟩ | refine .bind fun _ => ?_ | exact ⟨fun _ e => ⟨_, e⟩⟩ | split
theorem at_set (s : List Str) (i j y) (l : i < s.length) : at' (s.set i y) j = if j = i then y else at' s j := by
  simp only [at', List.getD_eq_getElem?_getD, List.getElem?_set, l, if_true, eq_comm (a := i)]; split <;> rfl
theorem at_le (s : List Str) (j) : (at' s j).length ≤ (s.map List.length).sum := by
  rw [at', List.getD_eq_getElem?_getD]
  cases q : s[j]?; exacts [Nat.zero_le _, List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem (List.mem_of_getElem? q))]
theorem lax_stub (h : v.lax c net g b = some k) : ∃ L : List (Mined × Ext × ℕ), ∀ S b', S.length = (at' k.cols 8).length → cols b' = some (k.cols.set 8 S) → b'.take 164 = b.take 164 → ∃ k', v.lax c net g b' = some k' ∧
    k'.ys = L.map (re S) ∧ nrm k' = {nrm k with cols := k.cols.set 8 S} ∧ ∀ v', v.step c net g b = some (v', k) → v.step c net g b' = some (v', k') := by
  have B := @Option.bind_eq_some_iff
  obtain ⟨-, -, -, f1, f2⟩ := lax_facts h
  obtain ⟨cs, h1, h⟩ := B.1 h; obtain ⟨u, h2, h⟩ := B.1 h; obtain ⟨x, h3, h⟩ := B.1 h; obtain ⟨ys, hz, h⟩ := B.1 h; obtain ⟨w, h4, h⟩ := B.1 h
  obtain ⟨_, h5, h⟩ := B.1 h; obtain ⟨ls, h6, h⟩ := B.1 h; obtain ⟨l, h7, h⟩ := B.1 h; obtain ⟨_, h8, ⟨⟩⟩ := B.1 h
  obtain ⟨L, ⟨e1, e2⟩, k⟩ := restub h3 hz 0
  refine ⟨L, fun S b' n a1 hd => ?_⟩
  have n12 : cs.length = 12 := let ⟨_, a, e⟩ := Option.map_eq_some_iff.1 h1; e ▸ many_len a
  have r : R8 S 0 cs (cs.set 8 S) := by simp only [R8, at_set cs 8 _ _ (by omega), if_true]; exact ⟨fun j x => if_neg x, rfl, n⟩
  have f3 := at_le cs 1; have f4 := at_le (cs.set 8 S) 1
  obtain ⟨⟨_, _⟩, a0, e0⟩ := Option.map_eq_some_iff.1 a1
  have f5 := cols_len a0
  dsimp only at e0
  rw [e0] at f5
  rw [r.1 1 (by decide)] at f4
  rw [← List.length_map (·.f), mines_f hz] at f1
  have fu : u.1.2.length < b.length ∧ u.1.2.length ≤ b'.length := by simp only [at', List.getD_cons_zero, List.length_drop] at *; omega
  obtain ⟨r0, a2, r2⟩ : ∃ r0, rdBlk c v.len b'.length (cs.set 8 S) = some (u.1, r0) ∧ R8 S 0 u.2 r0 := by
    obtain ⟨_, _, x, y⟩ := bind_inv h2; obtain ⟨_, _, z, ⟨⟩⟩ := bind_inv y
    obtain ⟨_, p, q⟩ := ((prs (c := c) _ default).1.2.mono (by omega)).r8 x r
    exact (forms_r8 z fu.1 fu.2 q).imp fun _ => .imp_left fun z => (bind_eq p).trans (bind_eq z)
  obtain ⟨r1, o, a3, r3, az, ln⟩ := k S _ r2
  have ey : (L.map (re S)).map (fun y : Mined => {y with st := y.st.map N}) = ys.map fun y => {y with st := y.st.map N} := by simp only [e1, List.map_map, Function.comp_def, re, off]; rfl
  have ex : ((L.map (re S)).flatMap (·.st)).map N = (ys.flatMap (·.st)).map N := by simpa only [List.flatMap_map, List.map_flatMap] using congrArg (List.flatMap (·.st)) ey
  obtain ⟨t', a4, a5⟩ : ∃ t', (if (L.map (re S)).isEmpty then some ([], r1) else rlog r1) = some (w.1, t') ∧ test (∀ y ∈ t'.take 11, y = []) = some () := by
    have z := nil_iff.1 (test_eq.1 h5)
    have y : ∀ j, at' x.2 j = [] → at' r1 j = [] := fun j e => if p : j = 8 then List.eq_nil_of_length_eq_zero (by rw [p, r3.2.2, ← p, e]; rfl) else (r3.1 j p).trans e
    rw [e1, List.isEmpty_map] at h4
    rw [List.isEmpty_map]
    split_ifs at h4 ⊢
    · cases h4; exact ⟨_, rfl, test_eq.2 (nil_iff.2 fun j l => y j (z j l))⟩
    · obtain ⟨_, p, q⟩ := (rlog_loc h4 rfl rfl).2
      obtain rfl : w.2 = _ := congrArg Prod.snd (Option.some.inj (h4.symm.trans p))
      exact (rlog_loc h4 (r3.1 9 (by decide)) (r3.1 10 (by decide))).2.imp fun _ => .imp_right fun e => test_eq.2 (nil_iff.2 fun j l => by
        rw [e]; split; exacts [z j l, y j ((if_neg ‹_›).symm.trans ((q j).symm.trans (z j l)))])
  obtain ⟨_, c1, h9⟩ := B.1 h6; obtain ⟨_, c2, ⟨⟩⟩ := B.1 h9
  have a6 : cover ((L.map (re S)).flatMap (·.st)).toArray w.1 = some _ := B.2 ⟨_, c1, B.2 ⟨_, by
    rw [List.size_toArray, ← List.length_map N, ex, List.length_map]; exact c2, rfl⟩⟩
  have a7 : (moves c b' v.len).run' (cs.set 8 S) = some l := by
    obtain ⟨⟨_, _⟩, h7', rfl⟩ := Option.map_eq_some_iff.1 h7
    obtain ⟨_, _, b1, h⟩ := bind_inv h7'; obtain ⟨f, _, b2, h⟩ := bind_inv h; obtain ⟨_, _, b3, ⟨⟩⟩ := bind_inv h
    obtain rfl : f = u.1.2 := (List.map_fst_zip (by rw [List.length_map, len_map b3])).symm.trans (test_eq.1 h8)
    obtain ⟨_, p1, q⟩ := (Prs.bind (.leb (by decide) _) (Prs.get (by decide) _).many).r8 b1 r
    obtain ⟨_, p2, q⟩ := forms_r8 b2 fu.1 fu.2 q
    obtain ⟨_, p3, -⟩ := (Prs.mapM (fun f => (prs 0 f).2.1.mono (by omega)) _).r8 b3 q
    rw [StateT.run', moves, show b'.take 4 = b.take 4 by simpa [List.take_take] using congrArg (List.take 4) hd, bind_eq p1, bind_eq p2, bind_eq p3]; rfl
  refine ⟨_, B.2 ⟨_, a1, B.2 ⟨_, a2, B.2 ⟨_, a3, B.2 ⟨_, az, B.2 ⟨_, a4, B.2 ⟨_, a5, B.2 ⟨_, a6, B.2 ⟨_, a7, B.2 ⟨_, h8, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩, rfl, ?_, fun v' s => ?_⟩
  · simp only [nrm, ey]
    simp only [e2, List.map_map, Function.comp_def, ← get_map (f := N) rfl, ex]
    rw [List.map_congr_left (l := L) fun z m => by rw [ln z m]]; rfl
  have ei : (L.map (re S)).flatMap (·.ids) = ys.flatMap (·.ids) := by simpa only [List.flatMap_map] using congrArg (List.flatMap (·.ids)) ey
  simp only [LS.step, bind, h1, h2, h3, hz, h4, h5, h6, h7, Option.bind_some] at s
  obtain ⟨_, s1, s⟩ := B.1 s; obtain ⟨_, s2, s⟩ := B.1 s; obtain ⟨_, s3, s⟩ := B.1 s; obtain ⟨_, s4, s⟩ := B.1 s; obtain ⟨_, s5, s⟩ := B.1 s
  obtain ⟨_, s6, s⟩ := B.1 s; obtain ⟨_, s7, ⟨⟩⟩ := B.1 s
  rw [part, ← show (cs.set 8 S).getD 11 [] = cs.getD 11 [] from r.1 11 (by decide)] at s7
  rw [← ei, ← signs_nrm ys, ← ey, signs_nrm] at s6
  exact B.2 ⟨_, a1, B.2 ⟨_, a2, B.2 ⟨_, a3, B.2 ⟨_, s1, B.2 ⟨_, s2, B.2 ⟨_, az, B.2 ⟨_, s3, B.2 ⟨_, s4, B.2 ⟨_, s5, B.2 ⟨_, a4, B.2 ⟨_, a5, B.2 ⟨_, a6, B.2 ⟨_, a7, B.2 ⟨_, s6, B.2 ⟨_, s7, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end ByteValidator.LaxLedger
