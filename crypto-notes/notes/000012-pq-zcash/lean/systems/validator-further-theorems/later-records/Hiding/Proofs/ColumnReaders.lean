import Hiding.Proofs.SealReader
/-! Readers of columns; what the lax ledger gives of bytes, statements, items. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator.LaxLedger
open ExecLedger LedgerBytes
attribute [local irreducible] H hc tq grow shut zid
variable {α β : Type} {c : Cfg} {A : ℕ → Prop}
/-- A reader of the columns in A. -/
inductive Prs (A : ℕ → Prop) : {α : Type} → Rd α → Prop
  | pure {α : Type} (a : α) : Prs A (pure a)
  | fail {α : Type} : Prs A (failure : Rd α)
  | get {k : ℕ} (h : A k) (n : ℕ) : Prs A (get k n)
  | bind {α β : Type} {p : Rd α} {f : α → Rd β} : Prs A p → (∀ a, Prs A (f a)) → Prs A (p >>= f)
namespace Prs
theorem num {k} (h : A k) (n) : Prs A (num k n) := bind (get h n) fun _ => pure _
theorem ite {c : Prop} [Decidable c] {p q : Rd α} (a : Prs A p) (b : Prs A q) : Prs A (if c then p else q) := by split <;> assumption
theorem leb {k} (h : A k) : ∀ f, Prs A (leb k f)
  | 0 => fail
  | f + 1 => bind (num h _) fun _ => ite (pure _) (bind (leb h f) fun _ => pure _)
theorem many {p : Rd α} (h : Prs A p) : ∀ n, Prs A (many p n)
  | 0 => pure _
  | n + 1 => bind h fun _ => bind (many h n) fun _ => pure _
theorem mapM {f : α → Rd β} (h : ∀ a, Prs A (f a)) : ∀ l : List α, Prs A (l.mapM f)
  | [] => pure _
  | a :: l => List.mapM_cons (f := f) ▸ bind (h a) fun _ => bind (mapM h l) fun _ => pure _
theorem all {p : Rd α} (h : Prs A p) : ∀ {s a t}, p s = some (a, t) → (∀ j, (at' t j).length ≤ (at' s j).length ∧ (¬ A j → at' t j = at' s j)) ∧
    ∀ s', (∀ j, A j → at' s' j = at' s j) → ∃ t', p s' = some (a, t') ∧ ∀ j, A j → at' t' j = at' t j := by
  induction h with
  | pure => rintro _ _ _ ⟨⟩; exact ⟨fun _ => ⟨le_rfl, fun _ => rfl⟩, fun _ e => ⟨_, rfl, e⟩⟩
  | fail => nofun
  | @get k h n =>
    intro s a t e
    obtain ⟨rfl, l, u⟩ := get_inv e
    refine ⟨fun j => by rw [u]; split; exacts [by subst j; exact ⟨by simp, (absurd h ·)⟩, ⟨le_rfl, fun _ => rfl⟩], fun s' v => ?_⟩
    have x := get_app (s := s') _ _ ((v k h).trans (List.take_append_drop n _).symm) l
    exact ⟨_, x, fun j w => by rw [(get_inv x).2.2, u, v k h, v j w]⟩
  | bind _ _ a b =>
    intro _ _ _ e
    obtain ⟨_, _, u, v⟩ := bind_inv e
    exact ⟨fun j => ⟨((b _ v).1 j).1.trans ((a u).1 j).1, fun n => (((b _ v).1 j).2 n).trans (((a u).1 j).2 n)⟩, fun s' w =>
      let ⟨_, x, y⟩ := (a u).2 s' w; ((b _ v).2 _ y).imp fun _ => .imp_left (bind_eq x).trans⟩
end Prs
theorem rlog_loc {s s' w t} (h : rlog s = some (w, t)) (a : at' s' 9 = at' s 9) (b : at' s' 10 = at' s 10) : (w.length < 256 ∧ val ((at' s 9).take 1) = w.length) ∧
    ∃ t', rlog s' = some (w, t') ∧ ∀ j, at' t' j = if j = 9 ∨ j = 10 then at' t j else at' s' j := by
  have o : 9 = 9 ∨ 9 = 10 := .inl rfl
  have p := fun (q : ℕ → List ℕ → List ℕ → List Str → Prop) [∀ a b c d, Decidable (q a b c d)] (e : List ℕ → List ℕ → List Str → List (List ℕ × Str)) =>
    @Prs.all _ (fun j => j = 9 ∨ j = 10) _ (.bind (.leb o 5) fun ns => .bind (.get o 2) fun _ => .bind (.leb o 5) fun n => .bind (.many (.num o 2) n) fun od => .bind (.get o 1) fun _ =>
      .bind (.many (.bind (.leb o 5) fun n => .bind (.get o (if n = 0 then 0 else (lebE 5 n).length)) fun _ => .pure n) ns) fun cs =>
      .bind (.many (.bind (.leb (.inr rfl) 5) (.get (.inr rfl))) ns) fun sl => .ite (c := q ns od cs sl) (.pure (e od cs sl)) .fail)
  refine ⟨?_, ?_⟩
  · iterate 5 obtain ⟨_, _, -, h⟩ := bind_inv h
    obtain ⟨_, _, y, h⟩ := bind_inv h; obtain ⟨_, _, x, h⟩ := bind_inv h
    split at h <;> rename_i e <;> cases h
    rw [List.length_zip, many_len x, cut_len, many_len y, min_self, at', e.2.2.2.2.2, lebE]
    refine ⟨e.1, ?_⟩
    have := e.1
    split <;> simp [le, val] <;> omega
  · rw [rlog, show s'.getD 9 [] = s.getD 9 [] from a, show s'.getD 10 [] = s.getD 10 [] from b]
    obtain ⟨t', x, y⟩ := (p _ _ h).2 s' (by rintro _ (rfl | rfl) <;> assumption)
    exact ⟨t', x, fun j => by split; exacts [y j ‹_›, ((p _ _ x).1 j).2 ‹_›]⟩
theorem prs (t f) : (Prs (· < 5) (form c t) ∧ Prs (· < 5) (mints t)) ∧ Prs (· < 8) (f.clear c) ∧ Prs (fun j => j < 9 ∨ j = 11) (ext c f) := by
  unfold form mints ext Form.clear
  dsimp only
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
  repeat' first | exact .pure _ | exact .num (by decide) _ | exact .leb (by decide) _ | exact .get (by decide) _ | refine .many ?_ _ | refine .mapM (fun _ => ?_) _ | refine .ite ?_ ?_ | refine .bind ?_ fun _ => ?_
theorem forms_len {t} : ∀ {n s l s'}, forms c t n s = some (l, s') → l.length ≤ (at' s 1).length
  | 0, _, _, _, h => by cases h; exact Nat.zero_le _
  | n + 1, s, _, _, h => by
    rw [forms] at h
    beta_reduce at h
    split_ifs at h
    · cases h; exact Nat.zero_le _
    obtain ⟨f, _, u, h⟩ := bind_inv h; obtain ⟨l, _, v, ⟨⟩⟩ := bind_inv h
    obtain ⟨_, _, a, b⟩ := bind_inv u; obtain ⟨⟨_, _⟩, a', ⟨⟩⟩ := Option.bind_eq_some_iff.1 a
    obtain ⟨rfl, x, y⟩ := get_inv a'
    refine Nat.succ_le_of_lt ((forms_len v).trans_lt (((Prs.all (A := fun _ => True) ?_ b).1 1).1.trans_lt (by rw [y]; simp at x ⊢; omega)))
    dsimp only
    repeat' first | exact .pure _ | exact .num trivial _ | exact .leb trivial _ | exact .get trivial _ | refine .many ?_ _ | refine .ite ?_ ?_ | refine .bind ?_ fun _ => ?_
theorem many_down {k w} : ∀ {n s l t}, many (get k w) n s = some (l, t) → w * l.length + (at' t k).length ≤ (at' s k).length
  | 0, _, _, _, h => by cases h; simp
  | n + 1, s, _, _, h => by
    obtain ⟨f, _, u, h⟩ := bind_inv h; obtain ⟨l, _, v, ⟨⟩⟩ := bind_inv h
    have := many_down v
    obtain ⟨rfl, y, z⟩ := get_inv u
    rw [z] at this; simp [Nat.mul_succ] at *; omega
structure Ho (p : Rd Form) : Prop where
  le : ∀ s a t, p s = some (a, t) → 32 * a.as.length + (at' t 2).length ≤ (at' s 2).length
theorem Ho.bind {p : Rd α} {f} (a : Prs (fun _ => True) p) (b : ∀ x, Ho (f x)) : Ho (p >>= f) := ⟨fun _ _ _ h => let ⟨_, _, u, v⟩ := bind_inv h; ((b _).1 _ _ _ v).trans ((a.all u).1 2).1⟩
theorem Ho.last {n m k} {e : List Str → List Str → List Str → Form} (h : ∀ a b d, (e a b d).as = a) : Ho (do let a ← many (get 2 32) n; let b ← many (get 3 62) m; let d ← many (get 4 32) k; pure (e a b d)) :=
  ⟨fun _ _ _ x => by
    obtain ⟨_, _, u, x⟩ := bind_inv x; obtain ⟨_, _, v, x⟩ := bind_inv x; obtain ⟨_, _, w, ⟨⟩⟩ := bind_inv x
    rw [h, (many_inv w).2.2, if_neg (by decide), (many_inv v).2.2]; exact many_down u⟩
theorem forms_as {t} : ∀ {n s l s'}, forms c t n s = some (l, s') → 32 * (l.map (·.as.length)).sum ≤ (at' s 2).length
  | 0, _, _, _, h => by cases h; exact Nat.zero_le _
  | n + 1, s, _, _, h => by
    rw [forms] at h
    beta_reduce at h
    split_ifs at h
    · cases h; exact Nat.zero_le _
    obtain ⟨f, _, u, h⟩ := bind_inv h; obtain ⟨l, _, v, ⟨⟩⟩ := bind_inv h
    have x : Ho (form c t) := by
      unfold form
      dsimp only
      refine .bind (.num trivial _) fun _ => ?_
      split <;> refine .bind (by first | exact .pure _ | exact .num trivial _) fun _ => .bind (.num trivial _) fun _ => .bind (.num trivial _) fun _ => ?_ <;> split <;>
        exact .bind (by first | exact .pure _ | exact .leb trivial _) fun _ => .bind (.many (.leb trivial _) _) fun _ => .last fun _ _ _ => rfl
    have := x.1 _ _ _ u; have := forms_as v
    simp only [List.map_cons, List.sum_cons]; omega
theorem cols_len : ∀ {n s l s'}, many (leb 0 5 >>= get 0) n s = some (l, s') → (l.map List.length).sum ≤ (at' s 0).length
  | 0, _, _, _, h => by cases h; exact Nat.zero_le _
  | n + 1, s, _, _, h => by
    obtain ⟨f, _, u, h⟩ := bind_inv h; obtain ⟨l, _, v, ⟨⟩⟩ := bind_inv h; obtain ⟨_, _, a, b⟩ := bind_inv u
    have := cols_len v; have := (((Prs.leb (A := fun _ => True) trivial _).all a).1 0).1
    obtain ⟨x, y, z⟩ := get_inv b
    have := congrArg List.length x
    rw [z] at *; simp at *; omega
instance : Inhabited Form := ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0, [], [], [], []⟩⟩
theorem nil_iff {s : List Str} : (∀ x ∈ s.take 11, x = []) ↔ ∀ j < 11, at' s j = [] := ⟨fun h j l => by
    rw [at', List.getD_eq_getElem?_getD]; cases q : s[j]?; exacts [rfl, h _ (List.mem_of_getElem? ((List.getElem?_take_of_lt l).trans q))],
  fun h x m => let ⟨j, l, e⟩ := List.mem_take_iff_getElem.1 m; e ▸ (List.getD_eq_getElem _ _ _).symm.trans (h j (lt_min_iff.1 l).1)⟩
variable {net : Net} {g : Log} {v : LS} {b : Str} {k : Blk}
/-- The statements of a form, as mine makes them. -/
def Even (y : Mined) : Prop := (y.st.map (·.g) = .range y.f.as.length ∧ y.st ≠ []) ∧ ∀ x ∈ y.st, ((x.n + 1) / 2 = y.f.as.length ∧ (¬ x.g < x.R → x.as = [])) ∧
  ∀ u ∈ y.st, (u.ty = x.ty ∧ u.step = x.step) ∧ (u.pre = x.pre ∧ u.recs = x.recs ∧ u.nx = x.nx ∧ u.nr = x.nr) ∧ (u.g / 8 = x.g / 8 → u.stub = x.stub)
theorem chunks_at {w} : ∀ n i (s : Str), (chunks w n s).getD i [] = if i < n then sl s (w * i) w else []
  | 0, _, _ => rfl
  | _ + 1, 0, _ => rfl
  | n + 1, i + 1, s => by rw [chunks, List.getD_cons_succ, chunks_at n i]; simp only [Nat.add_lt_add_iff_right, sl, List.drop_drop, Nat.mul_succ, Nat.add_comm]
theorem mines_st : ∀ {fs xs zs}, mines c net g v fs xs = some zs → ∀ y ∈ zs, Even y ∧ ∀ x ∈ y.st, x.br = c.no (c.br v.len).bd ∧ x.step < (net.steps.getD x.br []).length
  | [], _, _, h => by cases h; nofun
  | _ :: _, [], _, h => nomatch h
  | f :: fs, x :: xs, _, h => by
    obtain ⟨y, u, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨zs, b, rfl⟩ := Option.map_eq_some_iff.1 h
    simp only [mine, bind, pure, Option.bind_eq_some_iff, Option.some.injEq, test_eq, exists_const] at u
    obtain ⟨t, _, -, _, -, _, -, _, -, -, e, -, rfl⟩ := u
    have n := t.1.nums
    refine List.forall_mem_cons.2 ⟨⟨⟨⟨by rw [List.map_map, t.1.len.1]; exact List.map_id' _, by simp; omega⟩, List.forall_mem_map.2 fun i _ => ⟨⟨t.1.len.1.symm, fun o => (chunks_at ..).trans (if_neg o)⟩,
      List.forall_mem_map.2 fun j _ => ⟨⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, congrArg (List.getD _ · [])⟩⟩⟩, fun x m => ?_⟩, mines_st b⟩
    have l : x.ty.length = 32 := by have := (e x m).1.2.1; simp only [List.map_cons, List.cons.injEq] at this; exact this.2.2.2.2.2.2.1
    have q : ∀ (s : List (ℕ × Str)) i, (s.getD i (0, [])).2.length = 32 → i < s.length := fun s i l => by_contra fun n => by rw [List.getD_eq_default _ _ (not_lt.1 n)] at l; cases l
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 m
    exact ⟨t.2.1 ▸ rfl, q _ _ l⟩
theorem lax_facts (h : v.lax c net g b = some k) : (cols b = some k.cols ∧ k.br = c.no (c.br v.len).bd ∧ mines c net g v (k.ys.map (·.f)) k.xs = some k.ys) ∧
    ((ixOf k.cols).length = k.lists.length ∧ (k.lists.length < 256 ∧ val ((at' k.cols 9).take 1) = k.lists.length) ∧ (k.ys = [] → k.lists = [])) ∧
    32 * (k.ys.map (·.f.as.length)).sum ≤ (at' k.cols 2).length ∧ k.ys.length ≤ (k.cols.getD 1 []).length ∧ (k.cols.map List.length).sum + 196 < b.length + 1 := by
  have B := @Option.bind_eq_some_iff
  obtain ⟨cs, h1, h⟩ := B.1 h; obtain ⟨u, h2, h⟩ := B.1 h; obtain ⟨x, h3, h⟩ := B.1 h; obtain ⟨ys, hz, h⟩ := B.1 h; obtain ⟨w, h4, h⟩ := B.1 h
  obtain ⟨_, h5, h⟩ := B.1 h; obtain ⟨ls, h6, h⟩ := B.1 h; obtain ⟨l, -, h⟩ := B.1 h; obtain ⟨_, -, ⟨⟩⟩ := B.1 h
  obtain ⟨_, -, h6⟩ := B.1 h6; obtain ⟨_, -, ⟨⟩⟩ := B.1 h6
  obtain ⟨_, _, a1, a2⟩ := bind_inv h2; obtain ⟨_, _, a3, ⟨⟩⟩ := bind_inv a2
  have m := ((prs (c := c) _ default).1.2.all a1).1
  have e := ((Prs.mapM (fun f => (prs 0 f).2.2) _).all h3).1
  have y := fun j (l : j = 9 ∨ j = 10) => (((e j).2 (by omega)).trans ((Keeps.forms _ _ _ _ _ a3 j (by omega)).trans ((m j).2 (by omega)))).symm
  obtain ⟨⟨_, _⟩, a, rfl⟩ := Option.map_eq_some_iff.1 h1
  have mf := mines_f hz
  dsimp only at mf
  refine ⟨⟨h1, rfl, (mines_f hz).symm ▸ hz⟩, ?_, by have := (forms_as a3).trans (m 2).1; rwa [← mf, List.map_map] at this,
    (List.length_map _).symm.trans_le (mf ▸ (forms_len a3).trans (m 1).1), ?_⟩
  · simp only [ixOf, List.length_map]
    split_ifs at h4 with o
    · cases h4
      have := nil_iff.1 (test_eq.1 h5)
      rw [rlog_nil ((y 10 (.inr rfl)).trans (this _ (by decide))), (y 9 (.inl rfl)).trans (this _ (by decide))]
      exact ⟨rfl, ⟨Nat.succ_pos _, rfl⟩, fun _ => rfl⟩
    · obtain ⟨n, _, q, -⟩ := rlog_loc h4 (y 9 (.inl rfl)) (y 10 (.inr rfl))
      exact ⟨by rw [q]; rfl, y 9 (.inl rfl) ▸ n, fun e => absurd (e ▸ rfl) o⟩
  · have := cols_len a
    have : ¬ b.length < 196 := fun x => by rw [List.drop_of_length_le (by omega)] at a; cases a
    simp [at'] at *; omega
theorem rnds_any {hd stub no d d'} : ∀ {n u}, rnds g hd stub no d n = some u → ∃ u', rnds g hd stub no d' n = some u' ∧ u'.1.map (·.ans) = u.1.map (·.ans) ∧ u'.2.1 = u.2.1
  | 0, _, h => by cases h; exact ⟨_, rfl, rfl, rfl⟩
  | n + 1, _, h => by
    simp only [rnds, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h ⊢
    obtain ⟨_, a, z, b, y, e, t, rfl⟩ := h
    obtain ⟨u', a', x, w⟩ := rnds_any (d' := d') a
    exact ⟨_, ⟨u', a', z, w ▸ b, y, e, t, rfl⟩, by simp [x], rfl⟩
theorem of_f2 {f : α → Option β} {l r} (h : List.Forall₂ (f · = some ·) l r) : l.mapM f = some r := by
  induction h with
  | nil => rfl
  | cons a _ b => rw [List.mapM_cons, a, b]; rfl
theorem f2_in {R S : α → β → Prop} {l r} (h : List.Forall₂ R l r) (u : ∀ a ∈ l, ∀ b, R a b → S a b) : List.Forall₂ S l r :=
  ((List.forall₂_and_left _ _).2 ⟨u, h⟩).imp fun _ _ x => x.1 _ x.2
theorem chunks8 : ∀ m (l : List α), l.length ≤ 8 * m → (List.range m).flatMap (fun k => (l.drop (8 * k)).take 8) = l
  | 0, l, h => (List.length_eq_zero_iff.1 (by omega)).symm
  | m + 1, l, h => by
    have := chunks8 m (l.drop 8) (by simp; omega)
    simp only [List.drop_drop] at this
    rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, List.flatMap_congr fun k _ => by rw [Nat.succ_eq_add_one, Nat.mul_add, Nat.add_comm], this]
    exact List.take_append_drop 8 l
variable {fl : Files Lib} {ys : List Mined}
theorem item_at {y no o x} (t : Even y) (q : octet g y.st no = some o) (mx : x ∈ o.xs) : let s := (o.xs.headD default).step
    itemOf c fl g x = ((fl.at s).tb.coins 0 o.ans).bind (mkItem c fl g s · x) := by
  have sb := fun x (m : x ∈ o.xs) => List.mem_of_mem_drop (List.mem_of_mem_take ((octet_ok q).1 ▸ m))
  have ty := ((t.2 _ (sb _ (CallFormat.octet_is q).2.mem)).2 _ (sb x mx)).1
  obtain ⟨p, q0⟩ := Option.ite_none_right_eq_some.1 q
  obtain ⟨r, q1, rfl⟩ := Option.map_eq_some_iff.1 q0
  obtain ⟨j, lj, rfl⟩ := List.getElem_of_mem mx
  obtain ⟨⟨-, -, p1, p2⟩, p3, p4⟩ := p.2 (_, j) (List.mk_mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem lj))
  obtain ⟨r', q', w, -⟩ := rnds_any (d' := []) q1
  have : j < 8 := lj.trans_le (List.length_take_le _ _)
  dsimp only at p1 p2 p3 p4 ty ⊢
  rw [itemOf, ty.1, ty.2, p1, p2, p3, p4, show (8 * no + j) / 8 = no by omega, q', Option.bind_some, w]; rfl
theorem items_eq {os u n} (t : ∀ y ∈ ys, Even y) (h1 : ys.mapM (fun y => octets g y.st) = some os)
    (h2 : os.flatten.mapM (itemsOf c fl g n) = some u) : (ys.flatMap (·.st)).mapM (itemOf c fl g) = some (u.flatMap (·.2)) := by
  have e : ys.flatMap (·.st) = os.flatten.flatMap (·.xs) := by
    rw [← List.flatMap_id, List.flatMap_assoc]
    refine List.forall₂_eq_eq_eq ▸ List.rel_flatMap (mapO h1) fun y o h => List.forall₂_eq_eq_eq ▸ (chunks8 _ y.st (by omega : _ ≤ 8 * ((y.st.length + 7) / 8))).symm.trans ?_
    exact List.forall₂_eq_eq_eq ▸ List.rel_flatMap (mapO h) fun _ _ z => List.forall₂_eq_eq_eq ▸ (octet_ok z).1.symm
  refine e ▸ of_f2 (List.rel_flatMap (f2_in (mapO h2) fun o m w h => ?_) fun _ _ => id)
  obtain ⟨oy, m1, m2⟩ := List.mem_flatten.1 m
  obtain ⟨y, m3, z⟩ := f2r (mapO h1) _ m1
  obtain ⟨⟨no, q⟩, -⟩ := (octets_ok z).1 o m2
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨co, a, h⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨l, b, rfl⟩ := Option.map_eq_some_iff.1 h
  exact f2_in (mapO b) fun x mx i e => (item_at (t y m3) q mx).trans (Option.bind_eq_some_iff.2 ⟨co, a, e⟩)
theorem map_ex {f : α → Option β} : ∀ {l : List α}, (∀ a ∈ l, ∃ b, f a = some b) → ∃ r, l.mapM f = some r
  | [], _ => ⟨_, rfl⟩
  | a :: l, h => let ⟨_, x⟩ := h a (.head _); let ⟨_, y⟩ := map_ex fun b m => h b (.tail _ m); ⟨_, by rw [List.mapM_cons, x, y]; rfl⟩
theorem items_back {its n} (t : ∀ y ∈ ys, Even y ∧ ∀ x ∈ y.st, x.Fits ∧ x.br = n) (l : n < 2 ^ 16) (h : (ys.flatMap (·.st)).mapM (itemOf c fl g) = some its) :
    ∃ os u ap, ys.mapM (fun y => octets g y.st) = some os ∧ os.flatten.mapM (itemsOf c fl g n) = some u ∧ u.flatMap (·.2) = its ∧
      ((ys.flatMap (·.st)).filter fun x => x.g < x.R).mapM (apx g fl.aty) = some ap := by
  have B := @Option.bind_eq_some_iff
  have k := fun y (a : y ∈ ys) x (b : x ∈ y.st) => f2l (mapO h) x (List.mem_flatMap.2 ⟨y, a, b⟩)
  obtain ⟨os, h1⟩ := map_ex (f := fun y : Mined => octets g y.st) fun y m => map_ex fun no w => by
    obtain ⟨⟨⟨e, -⟩, E⟩, F⟩ := t y m
    have n : y.st.length = y.f.as.length := by simpa using congrArg List.length e
    have G : ∀ i (l : i < y.st.length), y.st[i].g = i := fun i l => by simpa [l, n ▸ l] using congrArg (·[i]?) e
    have w : 8 * no < y.st.length := by have := List.mem_range.1 w; omega
    have x := List.getElem_mem w
    obtain ⟨_, -, z⟩ := k y m _ x
    obtain ⟨_, z, -⟩ := B.1 z
    obtain ⟨_, z, -⟩ := rnds_any (d' := y.st[8 * no].deps) z
    rw [G, Nat.mul_div_cancel_left _ (by decide)] at z
    rw [octet, show ((y.st.drop (8 * no)).take 8).headD default = y.st[8 * no] by rw [List.drop_eq_getElem_cons w]; rfl, z]
    refine ⟨_, if_pos ⟨⟨(F _ x).1, by simp; omega, by simp [(E _ x).1.1, n]⟩, ?_⟩⟩
    rintro ⟨u, j⟩ a0
    obtain ⟨a, rfl⟩ := List.getElem?_eq_some_iff.1 (List.mk_mem_zipIdx_iff_getElem?.1 a0)
    have : j < 8 := a.trans_le (List.length_take_le _ _)
    simp only [List.getElem_take, List.getElem_drop]
    exact ((E _ x).2 _ (List.getElem_mem _)).2.imp_right fun s => ⟨s (by rw [G, G]; omega), G _ _⟩
  obtain ⟨u, h2⟩ := map_ex (f := itemsOf c fl g n) (l := os.flatten) fun o m => by
    obtain ⟨oy, m1, m2⟩ := List.mem_flatten.1 m
    obtain ⟨y, m3, z⟩ := f2r (mapO h1) _ m1
    obtain ⟨⟨no, q⟩, sb⟩ := (octets_ok z).1 o m2
    have x := (CallFormat.octet_is q).2.mem
    have a := fun x m => (k y m3 x (sb x m)).imp fun _ e => B.1 ((item_at (t y m3).1 q m).symm.trans e.2)
    obtain ⟨_, co, e, -⟩ := a _ x
    obtain ⟨r, d⟩ := map_ex (f := mkItem c fl g _ co) fun x m => (a x m).imp fun _ ⟨_, i, j⟩ => Option.some.inj (i.symm.trans e) ▸ j
    exact ⟨_, B.2 ⟨(), test_eq.2 ⟨((t y m3).2 _ (sb _ x)).2, l⟩, B.2 ⟨co, e, congrArg _ d⟩⟩⟩
  obtain ⟨ap, h3⟩ := map_ex (f := apx g fl.aty) (l := (ys.flatMap (·.st)).filter fun x => x.g < x.R) fun x m => by
    obtain ⟨_, -, z⟩ := f2l (mapO h) x (List.mem_filter.1 m).1
    obtain ⟨_, -, z⟩ := B.1 z; obtain ⟨_, -, z⟩ := B.1 z
    obtain ⟨_, z, -⟩ := Option.map_eq_some_iff.1 (Option.ite_none_right_eq_some.1 z).2
    rw [if_pos (of_decide_eq_true (List.mem_filter.1 m).2), ac_apx] at z
    exact (Option.map_eq_some_iff.1 z).imp fun _ => And.left
  exact ⟨os, u, ap, h1, h2, Option.some.inj ((items_eq (fun y m => (t y m).1) h1 h2).symm.trans h), h3⟩
theorem parse_len : ∀ {bs : List Str} {ch ch' : Chain}, bs.foldlM (Chain.add c) ch = some ch' → ch'.len = ch.len + bs.length
  | [], _, _, h => by cases h; rfl
  | _ :: _, _, _, h => by
    obtain ⟨_, a, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, -, a⟩ := Option.bind_eq_some_iff.1 a; obtain ⟨_, -, a⟩ := Option.bind_eq_some_iff.1 a; obtain ⟨_, -, ⟨⟩⟩ := Option.bind_eq_some_iff.1 a
    rw [parse_len h, List.length_cons]; dsimp only; omega
end ByteValidator.LaxLedger
