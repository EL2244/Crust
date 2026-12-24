import Validator.ValidatorParts.SealItems
import Validator.ValidatorProofs.Trans
/-! sid binds the list. -/
namespace ByteValidator
open SealLevels
namespace Tm
variable (g : Pt → Lab → Prop)
inductive Ev : Tm → Lab → Prop
  | raw (s) : Ev (.raw s) (w32 s)
  | call {k h j i a b c x y z d} : Ev a x → Ev b y → Ev c z → g (gp k h j 0 i x.1 (y.1 ++ z.1)) d → Ev (.call k h j i a b c) d
def Eqv (t t' : Tm) : Prop := ∃ v, Ev g t v ∧ Ev g t' v
variable {g}
theorem flds_gp {k h j i} (x y z : Lab) : flds (gp k h j 0 i x.1 (y.1 ++ z.1)) = [x, y, z] := by
  have e : (gp k h j 0 i x.1 (y.1 ++ z.1)).drop 72 = z.1 ++ zero 24 := by
    rw [show 72 = 40 + 32 from rfl, ← List.drop_drop, gp_40, fit_eq (by simp [y.2, z.2]), List.append_assoc, List.drop_left' y.2]; simp [y.2, z.2]
  rw [flds, ← (gp_C x).eq, ← At.eq (k := y) (by rw [At, gp_40, fit_take y.2 (by decide)]),
    ← At.eq (k := z) (by rw [At, e, List.take_left' z.2])]
theorem ev_of {G : Log} : ∀ {t : Tm} {s}, t.eval G = some s → ∃ k : Lab, k.1 = s ∧ Ev (gr G) t k
  | .raw s, _, e => ⟨w32 s, Option.some.inj e, .raw s⟩
  | .call .., _, e => by
    simp only [eval, Option.bind_eq_some_iff] at e
    obtain ⟨_, a, _, b, _, c, e⟩ := e
    obtain ⟨x, rfl, a'⟩ := ev_of a
    obtain ⟨y, rfl, b'⟩ := ev_of b
    obtain ⟨z, rfl, c'⟩ := ev_of c
    exact (gr_of e).imp fun _ h => ⟨h.1, .call a' b' c' h.2⟩
theorem Ev.reach {g'} {t : Lab → Prop} (c : ∀ w k, g w k → t k → g' w k ∧ ∀ k' ∈ flds w, t k') {x k} (h : Ev g x k) : t k → Ev g' x k := by
  induction h with
  | raw s => exact fun _ => .raw s
  | call _ _ _ e i j k =>
    intro u
    obtain ⟨a, b⟩ := c _ _ e u
    rw [flds_gp] at b
    exact .call (i (b _ (by simp))) (j (b _ (by simp))) (k (b _ (by simp))) a
variable (b : Bij g)
include b
theorem Eqv.call {k h j i a c d k' h' j' i' a' c' d'} : Eqv g (.call k h j i a c d) (.call k' h' j' i' a' c' d') → Eqv g a a' ∧ Eqv g c c' ∧ Eqv g d d' := by
  rintro ⟨_, _ | ⟨x, y, z, e⟩, _ | ⟨x', y', z', e'⟩⟩
  have := congrArg flds (b.2 _ _ _ e e')
  rw [flds_gp, flds_gp] at this
  cases this
  exact ⟨⟨_, x, x'⟩, ⟨_, y, y'⟩, _, z, z'⟩
theorem leaves_inj {k} : ∀ {i l l'}, l.length = l'.length → List.Forall₂ (Eqv g) (leaves k i l) (leaves k i l') → List.Forall₂ (Eqv g) l l'
  | _, [], [], _, _ => .nil
  | _, [_], [_], _, .cons h _ => .cons (h.call b).1 .nil
  | _, [_, _], [_, _], _, .cons h _ => .cons (h.call b).1 (.cons (h.call b).2.1 .nil)
  | _, _ :: _ :: _ :: _, _ :: _ :: _ :: _, e, .cons h t =>
    .cons (h.call b).1 (.cons (h.call b).2.1 (.cons (h.call b).2.2 (leaves_inj (by simpa using e) t)))
theorem up_inj {k ht} : ∀ {i l l'}, l.length = l'.length → List.Forall₂ (Eqv g) (up k ht i l) (up k ht i l') → List.Forall₂ (Eqv g) l l'
  | _, [], [], _, _ => .nil
  | _, [_], [_], _, .cons h _ => .cons (h.call b).2.1 .nil
  | _, _ :: _ :: _, _ :: _ :: _, e, .cons h t => .cons (h.call b).2.1 (.cons (h.call b).2.2 (up_inj (by simpa using e) t))
omit b in
theorem up_len {k ht} : ∀ i l, (up k ht i l).length = (l.length + 1) / 2
  | _, [] => rfl
  | _, [_] => by simp [up]
  | i, _ :: _ :: l => by simp only [up, List.length_cons, up_len (i + 1) l]; omega
omit b in
theorem leaves_len {k} : ∀ i l, (leaves k i l).length = (l.length + 2) / 3
  | _, [] => rfl
  | _, [_] => by simp [leaves]
  | _, [_, _] => by simp [leaves]
  | i, _ :: _ :: _ :: l => by simp only [leaves, List.length_cons, leaves_len (i + 1) l]; omega
theorem top_inj {k} : ∀ {f ht l l'}, l.length = l'.length → l.length ≤ f → Eqv g (top k f ht l) (top k f ht l') → List.Forall₂ (Eqv g) l l'
  | _, _, [], [], _, _, _ => .nil
  | _, _, [_], [_], _, _, h => .cons (by simpa only [top] using h) .nil
  | f + 1, _, _ :: _ :: _, _ :: _ :: _, e, u, h => up_inj b e (top_inj (f := f) (by rw [up_len, up_len, e])
      (by rw [up_len]; simp only [List.length_cons] at u ⊢; omega) (by simpa only [top] using h))
theorem tree_inj {k l l'} (e : l.length = l'.length) (h : Eqv g (tree k l) (tree k l')) : List.Forall₂ (Eqv g) l l' := by
  have n : (leaves k 0 l).length = (leaves k 0 l').length := by rw [leaves_len, leaves_len, e]
  exact leaves_inj b e (top_inj b n le_rfl (by rwa [tree, tree, ← n] at h))
omit b in
theorem raw_inj {s s' : Str} (e : s.length = s'.length) (l : s.length ≤ 32) : Eqv g (.raw s) (.raw s') → s = s' := by
  rintro ⟨v, x, y⟩
  have k : ∀ {s}, Ev g (.raw s) v → v.1 = fit 32 s := by rintro _ ⟨⟩; rfl
  have := (k x).symm.trans (k y)
  rw [fit_eq l, fit_eq (e ▸ l)] at this
  exact (List.append_inj this e).1
omit b in
theorem chunks_len : ∀ n s, (chunks n s).length = n
  | 0, _ => rfl
  | n + 1, _ => congrArg (· + 1) (chunks_len n _)
omit b in
theorem chunks_inj : ∀ {n} {s s' : Str}, s.length = s'.length → s.length ≤ 32 * n → List.Forall₂ (Eqv g) (chunks n s) (chunks n s') → s = s'
  | 0, s, s', e, l, _ => by rw [List.eq_nil_of_length_eq_zero (by omega : s.length = 0), List.eq_nil_of_length_eq_zero (by omega : s'.length = 0)]
  | n + 1, s, s', e, l, .cons h t => by
    rw [← List.take_append_drop 32 s, raw_inj (by simp [e]) (by simp) h, chunks_inj (by simp [e]) (by simp; omega) t, List.take_append_drop]
theorem bytes_inj {k} {s s' : Str} (e : s.length = s'.length) (h : Eqv g (bytes k s) (bytes k s')) : s = s' :=
  chunks_inj (n := (s.length + 31) / 32) e (by omega) (tree_inj b (k := k) (by rw [chunks_len, chunks_len]) (by rwa [bytes, bytes, ← e] at h))
end Tm
theorem zf_len {n} {s : Str} (h : s.length ≤ n) : (zf n s).length = n := by simp [zf]; omega
theorem zf_inj {n} {s t : Str} (e : s.length = t.length) (h : zf n s = zf n t) : s = t := (List.append_inj h e).1
theorem Stmt.head_len {x : Stmt} (h : x.Fits) : x.head.length = 784 := by
  have := h.2
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at this
  simp [Stmt.head, zf, this]
/-- The head fixes all fields that it holds. -/
theorem Stmt.head_inj {x y : Stmt} (h : x.Fits) (h' : y.Fits) (e : x.head = y.head) :
    x = {y with step := x.step, br := x.br, recs := x.recs, stub := x.stub, as := x.as, pre := x.pre, deps := x.deps} := by
  obtain ⟨a, l⟩ := h
  obtain ⟨a', l'⟩ := h'
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at l l'
  have := List.eq_iff_flatten_eq.2 ⟨e, by simp [zf, l, l']⟩
  simp only [List.cons.injEq] at this
  obtain ⟨-, e1, e2, e3, e4, e5, e6, e7, e8, e9, f1, f2, f3, f4, f5, f6, f7, f8, f9, g1, g2, g3, g4, g5, g6, g7, g8, -⟩ := this
  have e1 := le_inj (by omega) (by omega) e1
  have e2 := le_inj (by omega) (by omega) e2
  have e3 := le_inj (by omega) (by omega) e3
  have e4 := le_inj (by omega) (by omega) e4
  have e5 := le_inj (by omega) (by omega) e5
  have e6 := le_inj (by omega) (by omega) e6
  have e7 := le_inj (by omega) (by omega) e7
  have e8 := le_inj (by omega) (by omega) e8
  have g8 := le_inj (by omega) (by omega) g8
  have e9 := zf_inj (by omega) e9
  have g4 := zf_inj (by omega) g4
  have g5 := zf_inj (by omega) g5
  have n : x.n = y.n := by omega
  have n' : x.g = y.g := by omega
  cases x; cases y; simp_all only
theorem recs_inj : ∀ {r r' : List Str}, (∀ x ∈ r, x.length = 136 + 64 * ntops x) → (∀ x ∈ r', x.length = 136 + 64 * ntops x) → r.flatten = r'.flatten → r = r'
  | [], [], _, _, _ => rfl
  | [], x :: _, _, h, e => by have := h x (.head _); have := congrArg List.length e; simp at this; omega
  | x :: _, [], h, _, e => by have := h x (.head _); have := congrArg List.length e.symm; simp at this; omega
  | x :: r, y :: r', h, h', e => by
    have a := h x (.head _)
    have a' := h' y (.head _)
    have k : ∀ (x s : Str), 8 ≤ x.length → ntops (x ++ s) = ntops x := fun x s l => by
      rw [ntops, List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega), ntops]
    have n : ntops x = ntops y := (k x _ (by omega)).symm.trans ((congrArg ntops e).trans (k y _ (by omega)))
    obtain ⟨rfl, e'⟩ := List.append_inj e (by omega)
    rw [recs_inj (fun z m => h z (.tail _ m)) (fun z m => h' z (.tail _ m)) e']
namespace Tm
variable {g : Pt → Lab → Prop} (b : Bij g) {nco : ℕ} {aty : Str}
include b
theorem item_inj {t} {i i' : Item} (h : i.Ok nco) (h' : i'.Ok nco) (st : i.st.step = i'.st.step) (m : i.st.recs ∈ t) (m' : i'.st.recs ∈ t) (l : t.length ≤ 8)
    (e : Eqv g (item aty t i) (item aty t i')) : i = i' := by
  obtain ⟨x, y, z⟩ := e.call b
  obtain ⟨f, ⟨-, c2, c3, c4⟩, l1, l2, l3⟩ := h
  obtain ⟨f', ⟨-, d2, d3, d4⟩, l1', l2', l3'⟩ := h'
  have s := f.2; have s' := f'.2
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at s s'
  obtain ⟨x, e2⟩ := List.append_inj' (bytes_inj b (by simp [Stmt.head_len f, Stmt.head_len f', s, s', l1, l1']) x) (l1.trans l1'.symm)
  obtain ⟨x, e1⟩ := List.append_inj x ((Stmt.head_len f).trans (Stmt.head_len f').symm)
  have e0 := Stmt.head_inj f f' x
  have p : i.pair = i'.pair := by rw [Item.pair, e0]; rfl
  have a := List.idxOf_lt_length_of_mem m
  have a' := List.idxOf_lt_length_of_mem m'
  have e3 := (List.idxOf_inj m).1 (le_inj (by omega) (by omega) (raw_inj (by simp) (by simp) z))
  have e4 : i.st.as = i'.st.as ∧ i.ac = i'.ac := by
    rw [← p] at y l2' l3'
    cases u : i.pair <;> simp only [u, ite_true, Bool.false_eq_true, ite_false] at y l2 l3 l2' l3'
    · exact ⟨by rw [List.eq_nil_of_length_eq_zero l2, List.eq_nil_of_length_eq_zero l2'], by
        rw [List.eq_nil_of_length_eq_zero l3, List.eq_nil_of_length_eq_zero l3']⟩
    · obtain ⟨y, v⟩ := List.append_inj' (bytes_inj b (by simp [s, s', l2, l2', l3, l3']) y) (l3.trans l3'.symm)
      exact ⟨(List.append_inj' y (l2.trans l2'.symm)).2, v⟩
  rw [st, c2.trans d2.symm, c3.trans d3.symm, c4.trans d4.symm, e1, e3, e4.1] at e0
  cases i; cases i'; exact Item.mk.injEq .. ▸ ⟨e0, e2, e4.2⟩
omit b in
theorem lens_len (t : List (List Str)) : (t.flatMap fun rs => le 4 rs.flatten.length).length = 4 * t.length := by
  induction t with
  | nil => rfl
  | cons _ _ ih => rw [List.flatMap_cons, List.length_append, ih, le_len, List.length_cons]; omega
theorem tabs_inj : ∀ {t t' : List (List Str)}, (∀ rs ∈ t, rs.flatten.length < 2 ^ 32 ∧ ∀ r ∈ rs, r.length = 136 + 64 * ntops r) →
    (∀ rs ∈ t', rs.flatten.length < 2 ^ 32 ∧ ∀ r ∈ rs, r.length = 136 + 64 * ntops r) →
    (t.flatMap fun rs => le 4 rs.flatten.length) = (t'.flatMap fun rs => le 4 rs.flatten.length) →
    List.Forall₂ (Eqv g) (t.map fun rs => bytes 86 (zero 32 ++ rs.flatten)) (t'.map fun rs => bytes 86 (zero 32 ++ rs.flatten)) → t = t'
  | [], [], _, _, _, _ => rfl
  | r :: t, r' :: t', h, h', e, .cons x y => by
    obtain ⟨a, c⟩ := h r (.head _)
    obtain ⟨a', c'⟩ := h' r' (.head _)
    obtain ⟨e1, e2⟩ := List.append_inj e (by simp)
    rw [recs_inj c c' (List.append_cancel_left (bytes_inj b (by rw [List.length_append, List.length_append, le_inj a a' e1]) x)),
      tabs_inj (fun z m => h z (.tail _ m)) (fun z m => h' z (.tail _ m)) e2 y]
theorem sid_inj {nco : ℕ → ℕ} {fd e e' l l'} (h : ListOk nco l) (h' : ListOk nco l') (x : Eqv g (sid fd aty e l) (sid fd aty e' l')) : l = l' := by
  obtain ⟨o, ⟨n, w⟩, t, u⟩ := h
  obtain ⟨o', ⟨n', w'⟩, t', u'⟩ := h'
  obtain ⟨x, y, -⟩ := x.call b
  obtain ⟨-, s, x⟩ := x.call b
  have z := fun t : List (List Str) => fun h : t.length ≤ 8 => zf_len (n := 32) ((lens_len t).trans_le (by omega))
  obtain ⟨s1, s⟩ := List.append_inj (bytes_inj b (by simp only [List.length_append, le_len, z _ t, z _ t']) s) (by simp)
  obtain ⟨s2, s⟩ := List.append_inj s (by simp)
  obtain ⟨s4, s⟩ := List.append_inj (List.append_inj s (by simp)).2 (by simp)
  obtain ⟨s5, s⟩ := List.append_inj s (by simp)
  obtain ⟨s3, s⟩ := List.append_inj (List.append_inj s (by simp)).2 (by simp)
  have k : ∀ l : List Item, n0 l ≤ l.length ∧ (l.take (n0 l)).countP (·.pair) ≤ n0 l ∧ (l.drop (n0 l)).countP (·.pair) ≤ l.length - n0 l := fun l =>
    ⟨List.countP_le_length, List.countP_le_length.trans (List.length_take_le _ _), List.countP_le_length.trans_eq List.length_drop⟩
  have p := k l
  have p' := k l'
  have s4 := le_inj (by omega) (by omega) s4
  have s5 := le_inj (by omega) (by omega) s5
  have s1 := le_inj (by omega) (by omega) s1
  have s2 := le_inj (by omega) (by omega) s2
  have s3 := le_inj (by omega) (by omega) s3
  have q : tabsOf l = tabsOf l' := tabs_inj b u u' (zf_inj (by rw [lens_len, lens_len, s3]) s) (by
    have := List.forall₂_take (tabsOf l).length (tree_inj b (by simp [s3]) x)
    rwa [List.take_left' (by simp), List.take_left' (by simp [s3])] at this)
  have y := tree_inj b (by simp; omega) y
  rw [← q, List.forall₂_map_left_iff, List.forall₂_map_right_iff] at y
  have m : ∀ {l : List Item}, ∀ i ∈ l, i.st.recs ∈ tabsOf l := fun i m => List.mem_eraseDups.2 (List.mem_map_of_mem m)
  rw [show n0 l = n0 l' by omega, y.length_eq, ← w'] at w
  refine List.ext_getElem y.length_eq fun i a a' => ?_
  have st : l[i].st.step = l'[i].st.step := by simpa [a, a'] using congrArg (·[i]?) w
  exact item_inj b (o _ (List.getElem_mem a)) (st ▸ o' _ (List.getElem_mem a')) st (m _ (List.getElem_mem a))
    (q ▸ m _ (List.getElem_mem a')) t (y.get a a')
end Tm
/-- **step0**, as a Sid. -/
def step0 (nco : ℕ → ℕ) (fd aty : Str) : Sid {l // ListOk nco l} where
  Ev g x k := ∃ e, Tm.Ev g (Tm.sid fd aty e x.1) k
  kind := by rintro g x k ⟨_, _ | ⟨_, _, _, h⟩⟩; exact ⟨_, h, gp_kd⟩
  inj b := fun ⟨_, x⟩ ⟨_, y⟩ => Subtype.ext (Tm.sid_inj b (Subtype.prop _) (Subtype.prop _) ⟨_, x, y⟩)
  reach c _ _ u := fun ⟨e, x⟩ => ⟨e, x.reach c u⟩
theorem step0_of {nco fd aty e G s} (x : {l // ListOk nco l}) (h : (Tm.sid fd aty e x.1).eval G = some s) :
    ∃ k : Lab, k.1 = s ∧ (step0 nco fd aty).Ev (gr G) x k := (Tm.ev_of h).imp fun _ y => ⟨y.1, e, y.2⟩
end ByteValidator
#print axioms ByteValidator.step0
