import PrivacyJoin.Proofs.CoreFormat
/-! Two readings of columns that differ in 3, 4, 8 only. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator.ColumnReadings
open ExecLedger LedgerBytes LaxLedger
attribute [local irreducible] H hc name fmd
variable {α β : Type} {c : Cfg}
abbrev Off (j : ℕ) := j ≠ 3 ∧ j ≠ 4 ∧ j ≠ 8
def R (s s' : List Str) : Prop := ∀ j, (at' s' j).length = (at' s j).length ∧ (Off j → at' s' j = at' s j)
structure Two (P : α → α → Prop) (p p' : Rd α) : Prop where
  ok : ∀ s a t s', p s = some (a, t) → R s s' → ∃ a' t', p' s' = some (a', t') ∧ R t t' ∧ P a a'
namespace Two
variable {P : α → α → Prop} {Q : β → β → Prop}
theorem same {p : Rd α} (x : Prs Off p) : Two Eq p p := ⟨fun _ a _ s' h r => let ⟨t', u, v⟩ := (x.all h).2 s' fun j => (r j).2
  ⟨a, t', u, fun j => ⟨if o : Off j then congrArg _ (v j o) else by rw [((x.all u).1 j).2 o, ((x.all h).1 j).2 o, (r j).1], v j⟩, rfl⟩⟩
theorem pure {a a'} (h : P a a') : Two P (pure a) (pure a') := ⟨fun _ _ _ _ e r => by cases e; exact ⟨_, _, rfl, r, h⟩⟩
theorem bind {p p' f f'} (x : Two P p p') (y : ∀ a a', P a a' → Two Q (f a) (f' a')) : Two Q (p >>= f) (p' >>= f') := ⟨fun _ _ _ _ h r =>
  let ⟨_, _, u, v⟩ := bind_inv h; let ⟨_, _, a, b, d⟩ := x.1 _ _ _ _ u r; let ⟨_, _, e, z⟩ := (y _ _ d).1 _ _ _ _ v b; ⟨_, _, (bind_eq a).trans e, z⟩⟩
theorem bind0 {p : Rd α} {f f'} (x : Prs Off p) (y : ∀ a, Two Q (f a) (f' a)) : Two Q (p >>= f) (p >>= f') := (same x).bind fun a _ e => e ▸ y a
theorem get (k n) : Two (fun a a' => a.length = n ∧ a'.length = n) (get k n) (get k n) := ⟨fun s _ _ s' h r => by
  obtain ⟨rfl, l, u⟩ := get_inv h
  have l' : ((at' s' k).take n).length = n := by rw [List.length_take, (r k).1, ← List.length_take, l]
  have x := get_app (s := s') _ _ (List.take_append_drop n _).symm l'
  refine ⟨_, _, x, fun j => ?_, l, l'⟩
  rw [u, (get_inv x).2.2]; split
  exacts [by subst j; exact ⟨by simp [(r k).1], fun o => by rw [(r k).2 o]⟩, r j]⟩
theorem many (k w) : ∀ n, Two (fun a a' => All w n a ∧ All w n a') (many (ByteValidator.get k w) n) (many (ByteValidator.get k w) n)
  | 0 => pure ⟨⟨rfl, nofun⟩, rfl, nofun⟩
  | n + 1 => (get k w).bind fun _ _ a => (many k w n).bind fun _ _ b => pure ⟨⟨congrArg (· + 1) b.1.1, List.forall_mem_cons.2 ⟨a.1, b.1.2⟩⟩, congrArg (· + 1) b.2.1, List.forall_mem_cons.2 ⟨a.2, b.2.2⟩⟩
theorem mapM {f : α → Rd β} (h : ∀ a a', P a a' → Two Q (f a) (f a')) {l l'} (x : List.Forall₂ P l l') : Two (List.Forall₂ Q) (l.mapM f) (l'.mapM f) := by
  induction x with
  | nil => exact pure .nil
  | cons a _ b => rw [List.mapM_cons, List.mapM_cons]; exact (h _ _ a).bind fun _ _ u => b.bind fun _ _ v => pure (.cons u v)
end Two
def FR (f f' : Form) : Prop := ∃ cm nf m, f' = {f with cms := cm, nf := nf} ∧ (All 62 f.n f.cms ∧ All 62 f.n cm) ∧ All 32 m f.nf ∧ All 32 m nf
def XR (x x' : Ext) : Prop := ∃ s, x' = {x with stubs := s} ∧ s.length = x.stubs.length
local macro "offs" : tactic => `(tactic| repeat' first | exact .pure _ | exact .num (by decide) _ | exact .leb (by decide) _ | exact .get (by decide) _ | refine .many ?_ _ | refine .mapM (fun _ => ?_) _ | refine .ite ?_ ?_ | refine .bind ?_ fun _ => ?_)
theorem two_form (t) : Two FR (form c t) (form c t) := by
  unfold form
  dsimp only
  refine .bind0 (by offs) fun _ => ?_
  split <;> refine .bind0 (by offs) fun _ => .bind0 (by offs) fun _ => .bind0 (by offs) fun _ => ?_ <;> split <;>
    exact .bind0 (by offs) fun _ => .bind0 (by offs) fun _ => .bind0 (by offs) fun _ => (Two.many ..).bind fun _ _ a => (Two.many ..).bind fun _ _ b => .pure ⟨_, _, _, rfl, a, b⟩
theorem two_forms (t) : ∀ n, Two (List.Forall₂ FR) (forms c t n) (forms c t n)
  | 0 => .pure .nil
  | n + 1 => ⟨fun s _ _ s' h r => by
    rw [forms] at h ⊢
    beta_reduce at h ⊢
    rw [show s'.getD 1 [] = s.getD 1 [] from (r 1).2 (by decide)]
    split_ifs at h ⊢
    exacts [(Two.pure .nil).1 _ _ _ _ h r, ((two_form t).bind fun _ _ a => (two_forms t n).bind fun _ _ b => .pure (.cons a b)).1 _ _ _ _ h r]⟩
theorem two_ext (f f') : FR f f' → Two XR (ext c f) (ext c f') := by
  rintro ⟨_, _, _, rfl, -⟩
  unfold ext
  dsimp only
  split_ifs <;> repeat first | exact (Two.get ..).bind fun _ _ a => .pure ⟨_, rfl, a.2.trans a.1.symm⟩ | refine .bind0 (by offs) fun _ => ?_
theorem two_clear (p : Prop) (f f') : FR f f' ∧ (p → f'.cms.tail = f.cms.tail) → Two (fun a a' => p → a = a') (f.clear c) (f'.clear c) := by
  rintro ⟨⟨_, _, _, rfl, -⟩, e⟩
  unfold Form.clear
  dsimp only at e ⊢
  iterate 5 refine .bind0 (by offs) fun _ => ?_
  exact .pure fun h => by rw [e h]
theorem two_rd (t n) : Two (fun a a' => a.1 = a'.1 ∧ List.Forall₂ FR a.2 a'.2) (rdBlk c t n) (rdBlk c t n) :=
  .bind0 (by unfold mints; offs) fun _ => (two_forms t n).bind fun _ _ a => .pure ⟨rfl, a⟩
/-! One reading -/
structure Pre (t : ℕ) (p : Rd Form) : Prop where
  ok : ∀ s f u, p s = some (f, u) → f.t = t ∧ at' s 3 = f.cms.flatten ++ at' u 3 ∧ at' s 4 = f.nf.flatten ++ at' u 4
theorem Pre.bind {t} {p : Rd α} {f} (a : Prs Off p) (b : ∀ x, Pre t (f x)) : Pre t (p >>= f) := ⟨fun _ _ _ h => let ⟨_, _, u, v⟩ := bind_inv h
  ((a.all u).1 3).2 (by decide) ▸ ((a.all u).1 4).2 (by decide) ▸ (b _).1 _ _ _ v⟩
theorem Pre.last {t m k} {e : List Str → List Str → Form} (h : ∀ a b, (e a b).t = t ∧ (e a b).cms = a ∧ (e a b).nf = b) : Pre t (do let b ← many (get 3 62) m; let d ← many (get 4 32) k; pure (e b d)) :=
  ⟨fun _ _ _ x => by
    obtain ⟨_, _, v, x⟩ := bind_inv x; obtain ⟨_, _, w, ⟨⟩⟩ := bind_inv x
    simp [h, (many_inv w).2, (many_inv v).2]⟩
theorem form_ok {t s f u} (h : form c t s = some (f, u)) : (f.t = t ∧ at' s 3 = f.cms.flatten ++ at' u 3 ∧ at' s 4 = f.nf.flatten ++ at' u 4) ∧ (at' u 1).length < (at' s 1).length := by
  refine ⟨Pre.ok ?_ _ _ _ h, ?_⟩
  · unfold form
    dsimp only
    refine .bind (by offs) fun _ => ?_
    split <;> refine .bind (by offs) fun _ => .bind (by offs) fun _ => .bind (by offs) fun _ => ?_ <;> split <;>
      exact .bind (by offs) fun _ => .bind (by offs) fun _ => .bind (by offs) fun _ => .last fun _ _ => ⟨rfl, rfl, rfl⟩
  obtain ⟨_, _, a, b⟩ := bind_inv h; obtain ⟨⟨_, _⟩, a', ⟨⟩⟩ := Option.bind_eq_some_iff.1 a
  obtain ⟨rfl, x, y⟩ := get_inv a'
  refine ((Prs.all (A := (· < 5)) ?_ b).1 1).1.trans_lt (by rw [y]; simp at x ⊢; omega)
  dsimp only
  offs
theorem forms_ok {t} : ∀ {n s l u}, forms c t n s = some (l, u) → (∀ f ∈ l, f.t = t) ∧ (l.flatMap (·.cms.flatten) <+: at' s 3 ∧ l.flatMap (·.nf.flatten) <+: at' s 4) ∧
    ∀ s', (∀ j, 0 < j → at' s' j = at' s j) → ∃ u', forms c t n s' = some (l, u')
  | 0, _, _, _, h => by cases h; exact ⟨nofun, ⟨List.nil_prefix, List.nil_prefix⟩, fun _ _ => ⟨_, rfl⟩⟩
  | n + 1, s, _, _, h => by
    rw [forms] at h
    beta_reduce at h
    split_ifs at h with e
    · cases h; exact ⟨nofun, ⟨List.nil_prefix, List.nil_prefix⟩, fun _ r => ⟨_, forms_nil _ _ _ ((r 1 (by decide)).trans e)⟩⟩
    obtain ⟨f, _, u, h⟩ := bind_inv h; obtain ⟨l, _, v, ⟨⟩⟩ := bind_inv h
    obtain ⟨⟨a1, a2, a3⟩, -⟩ := form_ok u; obtain ⟨b1, b2, b3⟩ := forms_ok v
    refine ⟨List.forall_mem_cons.2 ⟨a1, b1⟩, by simpa only [a2, a3, List.flatMap_cons, List.prefix_append_right_inj] using b2, fun s' r => ?_⟩
    obtain ⟨_, x, y⟩ := (Prs.all (A := (0 < ·)) (by unfold form; dsimp only; offs) u).2 s' r
    exact (b3 _ y).imp fun _ z => (if_neg (mt (r 1 (by decide)).symm.trans e)).trans ((bind_eq x).trans (bind_eq z))
theorem bind_cong {p : Rd α} {f f' : α → Rd β} {s} (h : ∀ a t, p s = some (a, t) → f a t = f' a t) : (p >>= f) s = (p >>= f') s := Option.bind_congr fun _ => h _ _
theorem bind_left {p p' : Rd α} {f : α → Rd β} {s} (h : p s = p' s) : (p >>= f) s = (p' >>= f) s := congrArg (Option.bind · _) h
theorem fuel {t} : ∀ n n' s, (at' s 1).length ≤ n → (at' s 1).length ≤ n' → forms c t n s = forms c t n' s
  | 0, _, _, a, _ | _ + 1, 0, _, _, a => have e := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 a); (forms_nil _ _ _ e).trans (forms_nil _ _ _ e).symm
  | n + 1, n' + 1, s, a, b => ite_congr rfl (fun _ => rfl) fun _ => bind_cong fun _ _ h => bind_left (have := (form_ok h).2; fuel n n' _ (by omega) (by omega))
theorem col_le {b u} (h : cols b = some u) : (at' u 1).length ≤ b.length ∧ u.length = 12 := by
  obtain ⟨⟨_, _⟩, a, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨(at_le _ 1).trans ((cols_len a).trans (by simp [at'])), LaxLedger.many_len a⟩
theorem head {b b' : Str} {u} (x : (at' u 1).length ≤ b.length) (y : (at' u 1).length ≤ b'.length) (e : b'.take 4 = b.take 4) (t) :
    rdBlk c t b'.length u = rdBlk c t b.length u ∧ (moves c b' t).run' u = (moves c b t).run' u := by
  refine ⟨bind_cong fun _ _ h => bind_left (have := (((prs (c := c) _ default).1.2.all h).1 1).1; fuel _ _ _ (by omega) (by omega)), congrArg (Option.map Prod.fst) ?_⟩
  rw [moves, moves, e]
  exact bind_cong fun _ _ h => bind_left (have := ((Prs.all (A := (· < 5)) (by offs) h).1 1).1; fuel _ _ _ (by omega) (by omega))
theorem step_head {net g b b' u} {s : LS} (x : cols b = some u) (y : cols b' = some u) (e : b'.take 4 = b.take 4) : s.step c net g b' = s.step c net g b := by
  have := head (c := c) (col_le x).1 (col_le y).1 e s.len
  simp (maxSteps := 999999) only [LS.step, x, y, bind, Option.bind_some, this]
theorem add_inv {ch x : Chain} {b u} (h : ch.add c b = some x) (e : cols b = some u) : ∃ y l, rdBlk c ch.len b.length u = some y ∧ (moves c b ch.len).run' u = some l := by
  obtain ⟨_, a, h⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨_, d, h⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨_, f, -⟩ := Option.bind_eq_some_iff.1 h
  cases a.symm.trans e
  obtain ⟨_, d, -⟩ := Option.map_eq_some_iff.1 d
  rw [e] at f
  exact ⟨_, _, d, f⟩
/-- The two readings of V, on u and on u'. -/
theorem reads {t b u u' ms fs r0 l} (h : rdBlk c t b.length u = some ((ms, fs), r0)) (m : (moves c b t).run' u = some l) (r : R u u') : ∃ fs' r0' sg sg' mv',
    (rdBlk c t b.length u' = some ((ms, fs'), r0') ∧ R r0 r0' ∧ List.Forall₂ FR fs fs') ∧ (fs'.flatMap (·.cms.flatten) <+: at' u' 3 ∧ fs'.flatMap (·.nf.flatten) <+: at' u' 4) ∧
    (l.1 = fs.zip sg ∧ sg.length = fs.length) ∧ (moves c b t).run' u' = some (fs'.zip sg', mv') ∧ (fs'.map (·.cms.tail) = fs.map (·.cms.tail) → sg' = sg ∧ mv' = l.2) := by
  obtain ⟨⟨_, fs'⟩, r0', a, a1, rfl, a2⟩ := (two_rd t b.length).1 _ _ _ _ h r
  obtain ⟨⟨_, _⟩, m', rfl⟩ := Option.map_eq_some_iff.1 m
  obtain ⟨_, _, b1, m'⟩ := bind_inv m'; obtain ⟨f, _, b2, m'⟩ := bind_inv m'; obtain ⟨L, _, b3, ⟨⟩⟩ := bind_inv m'
  have k : ∀ {u ms fs r0 cb v f w}, rdBlk c t b.length u = some ((ms, fs), r0) → (leb 0 5 >>= many (get 0 52)) u = some (cb, v) → forms c t b.length v = some (f, w) →
      f = fs ∧ fs.flatMap (·.cms.flatten) <+: at' u 3 ∧ fs.flatMap (·.nf.flatten) <+: at' u 4 := fun x y z => by
    obtain ⟨_, _, p, x⟩ := bind_inv x; obtain ⟨_, _, q, ⟨⟩⟩ := bind_inv x
    have p := fun j (o : 0 < j) => ((Prs.all (A := (· = 0)) (by unfold mints; offs) p).1 j).2 o.ne'
    obtain ⟨_, w⟩ := (forms_ok q).2.2 _ fun j o => (((Prs.all (A := (· = 0)) (by offs) y).1 j).2 o.ne').trans (p j o).symm
    cases z.symm.trans w
    exact ⟨rfl, p 3 (by decide) ▸ p 4 (by decide) ▸ (forms_ok q).2.1⟩
  obtain ⟨_, _, c1, q, rfl⟩ := (Two.same (by offs)).1 _ _ _ _ b1 r
  obtain ⟨_, _, c2, q, -⟩ := (two_forms ..).1 _ _ _ _ b2 q
  obtain ⟨rfl, -⟩ := k h b1 b2; obtain ⟨rfl, d⟩ := k a c1 c2
  rename_i f' _
  obtain ⟨L', _, c3, -, e⟩ := (Two.mapM (two_clear (c := c) (f'.map (·.cms.tail) = f.map (·.cms.tail))) (List.forall₂_iff_get.2 ⟨a2.length_eq, fun i x y =>
    ⟨(List.forall₂_iff_get.1 a2).2 i x y, fun e => by simpa [x, y] using congrArg (·[i]?) e⟩⟩)).1 _ _ _ _ b3 q
  refine ⟨_, _, _, _, _, ⟨a, a1, a2⟩, d, ⟨rfl, (List.length_map _).trans (len_map b3)⟩, by rw [StateT.run', moves, bind_eq c1, bind_eq c2, bind_eq c3]; rfl, fun p => ?_⟩
  rw [show L = L' from List.forall₂_eq_eq_eq ▸ e.imp fun _ _ x => x p]; exact ⟨rfl, rfl⟩
end ByteValidator.ColumnReadings
