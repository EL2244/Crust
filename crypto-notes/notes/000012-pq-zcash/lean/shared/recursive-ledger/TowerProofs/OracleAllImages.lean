import TowerProofs.SealTopOracle
/-! G for all images at once: FD is read from the log (tree of kind 7 over the image, call of kind 8), so it is no constant, and images may be written at any time. The bound is the same as for a constant FD. -/
open Finset Classical
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum
namespace TowerProofs.GSeal.AllImagesLog
open TowerField Rows FStmt
attribute [-instance] instDecidableEqD instDecidableEqIn instDecidableEqOut
inductive L7 (B : In × Out → Prop) : ℕ → ℕ → List K → D → Prop
  | leaf {z y} : kind z = 7 → tree z = 0 → ht z = 0 → B (z, y) → L7 B 0 (ix z) (z.cv.l ++ w8 z) y.lo
  | one {h z y w} : kind z = 7 → tree z = 0 → ht z = h + 1 → B (z, y) → w.length ≤ 12 * 2 ^ h → L7 B h (2 * ix z) w z.m0 → L7 B (h + 1) (ix z) w y.lo
  | two {h z y w u} : kind z = 7 → tree z = 0 → ht z = h + 1 → B (z, y) → w.length = 12 * 2 ^ h → u ≠ [] → L7 B h (2 * ix z) w z.m0 → L7 B h (2 * ix z + 1) u z.m1 → L7 B (h + 1) (ix z) (w ++ u) y.lo
/-- ι = admissible images: formats N, lanes img, height ih, the call fi on the root that gives FD -/
structure FM where
  ι : Type
  N : ι → FStmt
  img : ι → List K
  ih : ι → ℕ
  fi : ι → D → In
  fi0 : ∀ i r, (fi i r).ct.a = 8 ∧ (fi i r).cv = r
  inj : ∀ i j r, fi i r = fi j r → ih i = ih j ∧ (img i).length = (img j).length ∧ (img i = img j → i = j)
  cv : ∀ i x y d, ((N i).sid x d).cv = ((N i).sid y d).cv
noncomputable def off (z : In) (c : C4) : Option D :=
  if St z ∧ (c.1 = 0 ∨ c.1 = 1 ∧ c.2.2.2 + 1 = ix z) ∨ kind z = 4 ∧ c.2.2.1 = ht z + 1 ∨ kind z = 0 ∧ c.1 = 8 ∨ kind z = 8 ∧ c.1 = 7 then some z.cv else if (kind z = 9 ∨ kind z = 0) ∧ 5 ≤ c.1 then some z.m0
  else if (kind z = 5 ∨ kind z = 6 ∨ kind z = 7) ∧ c.2.2.1 + 1 = ht z then some (if c.2.2.2 % 2 = 1 then z.m1 else z.m0) else none
@[reducible] noncomputable def sig : Sig In Cell := ⟨C4, D, cl, fun e => e.2.1.lo, fun z c => (off z c).elim ∅ ({·})⟩
theorem W_of {z c d} (h : off z c = some d) : sig.W z c d := by simp [Sig.W, h]
theorem off_own (z) : off z (cl z) = none := by
  unfold off cl St; split <;> simp only [] <;> rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
theorem wt : sig.Wt (1 / 2 ^ 256) 1 0 where
  p0 := by positivity
  hp x d := by
    have : ({c : Cell | c.1.lo = d} : Finset _) = ({y : Out | y.lo ∈ ({d} : Finset D)} : Finset _) ×ˢ univ := by ext; simp
    refine le_trans (le_of_eq (by congr)) (show (#({c : Cell | c.1.lo = d} : Finset _) : ℝ) ≤ _ from ?_)
    rw [this, card_product, card_univ, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by simpa using BlakeCipher.low_density {d}) (by positivity)
  hw c e := by
    unfold Sig.forb; split
    · next h => subst h; simp [off_own]
    · cases h : off e.1 c <;> simp [h]
  h0 x := by simp [off_own]
theorem L7.mono {B B' : In × Out → Prop} (s : ∀ z y, kind z ≠ 2 → B (z, y) → B' (z, y)) {h i w d} (t : L7 B h i w d) : L7 B' h i w d := by
  induction t with
  | leaf a b c m => exact .leaf a b c (s _ _ (by omega) m)
  | one a b c m l _ ih => exact .one a b c (s _ _ (by omega) m) l ih
  | two a b c m l n _ _ i j => exact .two a b c (s _ _ (by omega) m) l n i j
variable {C C' : Log In Cell} {P : C4 → D → Prop}
theorem rch {z y} (m : fst C (z, y)) (n : sig.Named C P (cl z) y.lo) : fst (sig.Reach C P) (z, y) ∧ ∀ c d, off z c = some d → sig.Named C P c d := by
  obtain ⟨c, m, rfl⟩ := m; have r := Sig.Named.reach (e := (z, c)) n m; exact ⟨⟨c, r, rfl⟩, fun _ _ o => .inr ⟨_, r, W_of o⟩⟩
theorem ltc {h i w d} (t : Lt (fst C) h i w d) (n : sig.Named C P (6, 0, h, i) d) : Lt (fst (sig.Reach C P)) h i w d := by
  induction t with
  | leaf a b c m => exact .leaf a b c (rch m (by rwa [cl_k a, b, c])).1
  | one a b c m l _ ih => have r := rch m (by rwa [cl_k a, b, c]); exact .one a b c r.1 l (ih (r.2 _ _ (by simp [off, St, a, c])))
  | two a b c m l u _ _ i j => have r := rch m (by rwa [cl_k a, b, c]); exact .two a b c r.1 l u (i (r.2 _ _ (by simp [off, St, a, c]))) (j (r.2 _ _ (by simp [off, St, a, c, Nat.add_mod])))
theorem L7.cl {h i w d} (t : L7 (fst C) h i w d) (n : sig.Named C P (7, 0, h, i) d) : L7 (fst (sig.Reach C P)) h i w d := by
  induction t with
  | leaf a b c m => exact .leaf a b c (rch m (by rwa [cl_k a, b, c])).1
  | one a b c m l _ ih => have r := rch m (by rwa [cl_k a, b, c]); exact .one a b c r.1 l (ih (r.2 _ _ (by simp [off, St, a, c])))
  | two a b c m l u _ _ i j => have r := rch m (by rwa [cl_k a, b, c]); exact .two a b c r.1 l u (i (r.2 _ _ (by simp [off, St, a, c]))) (j (r.2 _ _ (by simp [off, St, a, c, Nat.add_mod])))
theorem L7.uniq (hc : ¬ GSeal.sig.Col C) {h i w d} (t : L7 (fst C) h i w d) : ∀ {h' i' w' d'}, L7 (fst C) h' i' w' d' → h = h' → i = i' → d = d' → w.length = w'.length → w = w' := by
  induction t with
  | leaf a b c m => intro _ _ _ _ t e f g l; cases t with
    | leaf a' b' c' m' => rw [same hc m m' (by rw [cl_k a, cl_k a', b, b', c, c', f]) g]
    | _ => cases e
  | one a b c m l _ ih => intro _ _ _ _ t e f g k; cases t with
    | leaf => cases e
    | one a' b' c' m' l' t => cases e; cases same hc m m' (by rw [cl_k a, cl_k a', b, b', c, c', f]) g; exact ih t rfl rfl rfl k
    | two _ _ _ _ l' u => cases e; have := List.length_pos_iff.mpr u; rw [List.length_append] at k; omega
  | two a b c m l u _ _ i j => intro _ _ _ _ t e f g k; cases t with
    | leaf => cases e
    | one _ _ _ _ l' => cases e; have := List.length_pos_iff.mpr u; rw [List.length_append] at k; omega
    | two a' b' c' m' l' _ t t' =>
      cases e; cases same hc m m' (by rw [cl_k a, cl_k a', b, b', c, c', f]) g
      rw [i t rfl rfl rfl (l.trans l'.symm), j t' rfl rfl rfl (by simp only [List.length_append] at k; omega)]
theorem cnc {l i h w d} (t : Cn (fst C) l i h w d) (n : sig.Named C P (4, l, h, i) d) : Cn (fst (sig.Reach C P)) l i h w d := by
  induction t with
  | first a b c e m => exact .first a b c e (rch m (by rwa [cl_k a, b, c])).1
  | next a b c e m _ ih => have r := rch m (by rwa [cl_k a, b, c]); exact .next a b c e r.1 (ih (r.2 _ _ (by simp [off, a])))
theorem pc {l i w h d} (t : Path (fst C) l i w h d) (n : sig.Named C P (if h = 0 then 4 else 5, l, h, i / 2 ^ h) d) : Path (fst (sig.Reach C P)) l i w h d := by
  induction t with
  | col t => exact .col (cnc t (by simpa using n))
  | node a b c e m _ ih => have r := rch m (by rwa [cl_k a, b, c, e]); exact .node a b c e r.1 (ih (r.2 _ _ (by simp [off, St, a, c, Nat.testBit_eq_decide_div_mod_eq])))
namespace FM
variable (M : FM)
abbrev X := Σ i, (M.N i).X
def sd (x : M.X) (d c : D) : In := { (M.N x.1).sid x.2 d with cv := c }
inductive Tx (C : Log In Cell) (x : M.X) : List (In × Cell) → In → Prop
  | start {r y0 d y z} : L7 (fst C) (M.ih x.1) 0 (M.img x.1) r → fst C (M.fi x.1 r, y0) → Lt (fst C) ((M.N x.1).lh x.2) 0 ((M.N x.1).lst x.2) d → fst C (M.sd x d y0.lo, y) → St z → ix z = 0 → z.cv = y.lo → Tx C x [] z
  | more {L e z} : Tx C x L e.1 → C e → St z → ix z = ix e.1 + 1 → z.cv = e.2.1.lo → Tx C x (L ++ [e]) z
variable {M}
theorem sid_k (x d c) : cl (M.sd x d c) = (0, 0, 0, 0) := FStmt.sid_k x.2 d
theorem fi_k (i r) : cl (M.fi i r) = (8, 0, 0, 0) := by simp [cl, St, kind, tree, ht, ix, M.fi0]
theorem Tx.st {x L z} (h : M.Tx C x L z) : St z := by cases h <;> assumption
theorem Tx.all {x L z} (h : M.Tx C x L z) : ∀ e ∈ L, C e := by
  induction h with
  | start => simp
  | more _ m _ _ _ ih => exact List.forall_mem_append.mpr ⟨ih, List.forall_mem_singleton.mpr m⟩
theorem Tx.mono (s : ∀ e, C e → C' e) {x L z} (h : M.Tx C x L z) : M.Tx C' x L z := by
  induction h with
  | start e0 a0 e a g h i => exact .start (e0.mono (fst_mono s)) (a0.imp fun _ u => ⟨s _ u.1, u.2⟩) (e.mono (fst_mono s)) (a.imp fun _ u => ⟨s _ u.1, u.2⟩) g h i
  | more _ m a b c ih => exact .more ih (s _ m) a b c
theorem Tx.uniq (hc : ¬ sig.Col C) {x x' L L' z} (h : M.Tx C x L z) (h' : M.Tx C x' L' z) : x = x' ∧ L = L' := by
  induction h generalizing L' with
  | start e0 a0 e a _ g i => cases h' with
    | start e0' a0' e' a' _ _ i' =>
      obtain ⟨j, x⟩ := x; obtain ⟨j', x'⟩ := x'
      have u := same hc a a' (by rw [sid_k, sid_k]) (i.symm.trans i')
      have v := same hc a0 a0' (by rw [fi_k, fi_k]) (congrArg In.cv u)
      cases (M.fi0 _ _).2.symm.trans ((congrArg In.cv v).trans (M.fi0 _ _).2)
      have w := M.inj _ _ _ v
      cases w.2.2 (e0.uniq hc e0' w.1 rfl rfl w.2.1)
      cases ((M.N j).sid0 _ _).2.symm.trans ((congrArg In.m0 u).trans ((M.N j).sid0 _ _).2)
      have := (M.N j).inj x x' _ (congrArg₂ (fun (z : In) c => ({ z with cv := c } : In)) u (M.cv j x x' _) :)
      exact ⟨congrArg _ (this.2.2 (e.uniq hc e' this.1 rfl rfl this.2.1)), rfl⟩
    | more t => omega
  | more t m _ a b ih => cases h' with
    | start => omega
    | more t' m' _ a' b' =>
      cases Sig.uniq hc m m' ((cl_st t.st).trans (by rw [Nat.succ.inj (a.symm.trans a')]; exact (cl_st t'.st).symm)) (b.symm.trans b')
      exact ⟨(ih t').1, by rw [(ih t').2]⟩
theorem Tx.cl {x L z} (h : M.Tx C x L z) (w : ∀ c d, off z c = some d → sig.Named C P c d) : M.Tx (sig.Reach C P) x L z := by
  induction h with
  | start e0 a0 e a g h i =>
    have r := rch a (w _ _ (by rw [sid_k, ← i]; simp [off, g]))
    have r0 := rch a0 (r.2 _ _ (by rw [fi_k]; simp [off, sd, kind, (M.N _).sid0]))
    exact .start (e0.cl (r0.2 _ _ (by simp [off, kind, M.fi0]))) r0.1 (ltc e (r.2 _ _ (by simp [off, sd, kind, (M.N _).sid0]))) r.1 g h i
  | @more L e z t m a b c ih =>
    have r : sig.Reach C P e := Sig.Named.reach (w _ _ (by show off z (GSeal.cl e.1) = some e.2.1.lo; rw [cl_st t.st, ← c]; simp [off, a, b])) m
    exact .more (ih fun _ _ o => .inr ⟨e, r, W_of o⟩) r a b c
variable (M)
@[reducible] noncomputable def fmt : Fmt sig M.X (List K) (List K) where
  R := In
  ptr _ _ r := sig.W r
  Chain C x tr z := ∃ L, M.Tx C x L z ∧ tr = items [] L z
  Opens C x l r i s := kind r = 9 ∧ 0 < (M.N x.1).dp x.2 l ∧ ∃ w, Path (fst C) l i w ((M.N x.1).dp x.2 l) r.m0 ∧ s = w.take ((M.N x.1).nw x.2 l)
  chain_mono s := fun ⟨L, t, e⟩ => ⟨L, t.mono s, e⟩
  opens_mono s := fun ⟨a, b, w, t, e⟩ => ⟨a, b, w, t.mono (fst_mono s), e⟩
  chain_cl := fun ⟨L, t, e⟩ => ⟨L, t.cl fun _ _ w => .inl (W_of w), e⟩
  chain_ptr := by
    rintro C x _ z l r ⟨L, t, rfl⟩ m c d w
    obtain ⟨e, me, rfl⟩ := items_roots _ _ (List.mem_of_getElem? m)
    exact .inr ⟨e, (t.cl fun _ _ w => .inl (W_of w)).all e me, w⟩
  chain_uniq hc := by rintro ⟨L, t, rfl⟩ ⟨L', t', rfl⟩; obtain ⟨a, rfl⟩ := t.uniq hc t'; exact ⟨a, rfl⟩
  opens_cl := fun ⟨a, b, w, t, e⟩ => ⟨a, b, w, pc t (.inl (W_of (by simp [off, a, b.ne']))), e⟩
  opens_uniq hc := by rintro ⟨-, -, w, t, rfl⟩ ⟨-, -, w', t', rfl⟩; rw [t.uniq hc t' rfl]
variable {M} {x : M.X} {α : Type}
def Inv (C : Log In Cell) (x : M.X) (L : List (In × Cell)) (st : D) (ci : ℕ) (pre : M.fmt.Tr) (u : List K) : Prop :=
  (∀ z, St z → z.cv = st → ix z = ci → M.Tx C x L z) ∧ ∀ L' z, FStmt.items [] (L ++ L') z = pre ++ FStmt.items u L' z
theorem flinv {st ci ws z pre} (h : Fl (prim C) st ci ws z) : ∀ {L u}, Inv C x L st ci pre u → ∃ L', Inv C x L' z.cv (ix z) pre (u ++ ws) := by
  induction h with
  | nil => exact fun i => ⟨_, by rwa [List.append_nil]⟩
  | @cons v y ws z a m _ ih =>
    intro L u i
    obtain ⟨c, m, rfl⟩ := ent _ _ (.inl (by omega)) m
    exact List.append_assoc .. ▸ ih (L := L ++ [(v, c)]) ⟨fun z s e f => .more (i.1 v (.inl a) rfl rfl) m s f e, fun L' z' => by rw [List.append_assoc, i.2]; simp [FStmt.items, a]⟩
theorem exacc (fn : ∀ z c c', C (z, c) → C (z, c') → c = c') {p : IOP (List K) Cell (List K) α} {st ci pe rts nr a} (h : Ex (prim C) (M.N x.1) x.2 p st ci pe rts nr a) :
    ∀ L pre, Inv C x L st ci pre [] → rts = roots pre → ∃ rest suf, M.fmt.Acc C x ((M.N x.1).norm x.2 p nr rest) (pre ++ [.msg (pe ++ rest)]) suf a := by
  induction h with
  | ret n => exact fun _ _ _ _ => ⟨[], [], by rw [FStmt.norm, if_pos n]; exact .ret⟩
  | send m l _ ih => exact fun L pre i t => have ⟨rest, suf, c⟩ := ih L pre i t; ⟨m ++ rest, suf, by subst l; simpa only [FStmt.norm, List.take_left, List.drop_left, List.append_assoc] using c⟩
  | stm m l _ ih => exact fun L pre i t => have ⟨rest, suf, c⟩ := ih L pre i t; ⟨m ++ rest, suf, by simpa only [FStmt.norm, ← l, if_true, List.drop_left, List.append_assoc] using c⟩
  | @commit n k st ci pe rts nr a pad z y u f g m _ ih =>
    intro L pre i t
    obtain ⟨L, i⟩ := flinv f i; obtain ⟨c, m, rfl⟩ := ent _ _ (.inl (by omega)) m
    obtain ⟨rest, suf, e⟩ := ih (L ++ [(z, c)]) (pre ++ [.msg (pe ++ pad)] ++ [.root z]) ⟨fun v s e f => .more (i.1 z (.inr (.inr g)) rfl rfl) m s f e, fun L' z' => by rw [List.append_assoc, i.2]; simp [FStmt.items, g]⟩ (by simp [t, roots_append, roots])
    exact ⟨pad, _, by rw [FStmt.norm, if_neg u]; exact .commit (.send e)⟩
  | @coin n k st ci pe rts nr a ws pad z y f w g j m _ ih =>
    intro L pre i t
    obtain ⟨L, i⟩ := flinv f i; obtain ⟨c, m, rfl⟩ := ent _ _ (.inr j) m
    have tx := i.1 z (.inr (.inl g)) rfl rfl
    obtain ⟨rest, suf, e⟩ := ih c ⟨rfl, fun q y' l ⟨c', m', e⟩ => by
        have s := setJ_spec z (j := q + 1) (by omega)
        simp only [own, val, s, g, if_true, setJ_setJ z (j := q + 1) (by omega), ne_eq, Nat.succ_ne_zero, not_false_eq_true, and_self, Nat.add_sub_cancel] at m' e
        rw [← j, setJ_self] at m'; exact fn _ _ _ m' m ▸ e⟩
      (L ++ [(z, c)]) (pre ++ [.msg (pe ++ pad)] ++ [.coin c]) ⟨fun v s e f => .more tx m s f e, fun L' z' => by rw [List.append_assoc, i.2]; simp [FStmt.items, g, w]⟩ (by simp [t, roots_append, roots])
    exact ⟨pad, _, .coin ⟨L, tx, by simpa [FStmt.items, w] using (i.2 [] z).symm⟩ m (.send e)⟩
  | rds n _ ih => exact fun L pre i t => (ih L pre i t).imp fun _ u => u.imp fun _ c => by rwa [FStmt.norm, if_pos n, if_pos rfl]
  | read l n m r d _ q _ ih => exact fun L pre i t => (ih L pre i t).imp fun _ u => u.imp fun _ c => by rw [FStmt.norm, if_pos n, if_neg l]; exact .read (by simpa [t, roots_append, roots] using m) ⟨r.1, d, _, q.mono fun z y k => ent z y (.inl k), rfl⟩ c
variable (M) (p : M.X → IOP (List K) Cell (List K) α) (Φ : M.X → List (Tab (List K)) → α → Prop)
/-- the whole check, with the calls that give FD -/
def Top (B : In × Out → Prop) (x : M.X) (p : IOP (List K) Cell (List K) α) (a : α) : Prop := ∃ r y0 d y, L7 B (M.ih x.1) 0 (M.img x.1) r ∧ B (M.fi x.1 r, y0) ∧
  Lt B ((M.N x.1).lh x.2) 0 ((M.N x.1).lst x.2) d ∧ B (M.sd x d y0.lo, y) ∧ Ex B (M.N x.1) x.2 p y.lo 0 [] [] 0 a
def ver (x : M.X) : IOP (List K) Cell (List K) α := .send 0 ((M.N x.1).norm x.2 (p x) 0)
def Know (D : Finset (In × Cell)) : Prop := ∀ x a, M.Top (prim (· ∈ D)) x (p x) a → ∃ tr, M.fmt.Acc (· ∈ D) x (M.ver p x) [] tr a ∧ Φ x ((M.N x.1).ins x.2 (M.fmt.tabs (· ∈ D) x tr)) a
variable {M p Φ}
theorem knowM {ε : ℝ} (s : ∀ x, (p x).Safe ε (Φ x) []) (e0 : 0 ≤ ε) {β : Type} {Q : ℕ} (A : OP In (In × Cell) β) (hQ : ∀ ω, (A.calls (ideal.ans ω)).length ≤ Q) :
    ideal.Pr (fun ω => ¬ M.Know p Φ (ideal.log ω A ∅)) ≤ Q * ε + Q ^ 2 / 2 ^ 257 := by
  have st := rf_Step (R := sig.Rb (M.fmt.Bad ε (M.ver p) fun x T a => Φ x ((M.N x.1).ins x.2 T) a)) (u := ε) (v := 1 / 2 ^ 256) e0 (by positivity)
    (fun D x n => by simpa only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul] using wt.fwd (fun B x => M.fmt.bad_density _ _ e0 B x) D x n) Q
  refine (ideal.bound0 e0 (by positivity) (fun D q => st D (own q)) Sig.not_rb_empty le_rfl A hQ fun ω c => by_contra fun n => c fun x a ⟨r, y0, d, y, a1, a2, a3, a4, e⟩ => ?_).trans (le_of_eq (by rw [show (257 : ℕ) = 256 + 1 from rfl, pow_succ _ 256]; ring))
  have g := ideal.log_gr ω A ∅ fun _ m => (notMem_empty _ m).elim
  obtain ⟨rest, suf, k⟩ := exacc (fun _ _ _ m m' => (g _ m).symm.trans (g _ m')) e [] [] ⟨fun z s e f => .start (a1.mono fun z y k => ent z y (.inl k)) (ent _ _ (.inr (by simp [jj, M.fi0])) a2) (a3.mono fun z y k => ent z y (.inl k))
    (ent _ _ (.inr (by simp [jj, sd, (M.N _).sid0])) a4) s f e, fun _ _ => rfl⟩ rfl
  exact ⟨_, .send k, M.fmt.readout (fun _ _ => id) n (fun m => FStmt.norm_safe m (s x) (.inl ⟨by omega, rfl, rfl⟩)) (.send k)⟩
#print axioms knowM
end FM
end TowerProofs.GSeal.AllImagesLog
