import TowerProofs.SealTopDefinitions
import TowerProofs.PlainOracleStep
/-! The layout of G: every call names its place, so an old entry forbids one digest to a new call. One plain oracle step with weight 1/2. -/
open Finset Classical
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum
namespace TowerProofs.GSeal
open TowerField Rows
attribute [-instance] instDecidableEqD instDecidableEqIn instDecidableEqOut
abbrev C4 := ℕ × ℕ × ℕ × ℕ
def St (z : In) : Prop := kind z = 1 ∨ kind z = 2 ∨ kind z = 9
noncomputable def cl (z : In) : C4 := if St z then (1, 0, 0, ix z) else (kind z, tree z, ht z, ix z)
noncomputable def off (z : In) (c : C4) : Option D :=
  if St z ∧ (c.1 = 0 ∨ c.1 = 1 ∧ c.2.2.2 + 1 = ix z) ∨ kind z = 4 ∧ c.2.2.1 = ht z + 1 then some z.cv else if (kind z = 9 ∨ kind z = 0) ∧ 5 ≤ c.1 then some z.m0
  else if (kind z = 5 ∨ kind z = 6) ∧ c.2.2.1 + 1 = ht z then some (if c.2.2.2 % 2 = 1 then z.m1 else z.m0) else none
@[reducible] noncomputable def sig : Sig In Cell := ⟨C4, D, cl, fun e => e.2.1.lo, fun z c => (off z c).elim ∅ ({·})⟩
theorem W_of {z c d} (h : off z c = some d) : sig.W z c d := by simp [Sig.W, h]
theorem cl_st {z} (h : St z) : cl z = (1, 0, 0, ix z) := if_pos h
theorem cl_k {z k} (h : kind z = k) (n : k ≠ 1 ∧ k ≠ 2 ∧ k ≠ 9 := by decide) : cl z = (k, tree z, ht z, ix z) := h ▸ if_neg (by unfold St; omega)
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
def fst (C : Log In Cell) (g : In × Out) : Prop := ∃ c, C (g.1, c) ∧ c.1 = g.2
section
variable {B B' : In × Out → Prop} (s : ∀ z y, kind z ≠ 2 → B (z, y) → B' (z, y))
include s
theorem Lt.mono {h i w d} (t : Lt B h i w d) : Lt B' h i w d := by
  induction t with
  | leaf a b c m => exact .leaf a b c (s _ _ (by omega) m)
  | one a b c m l _ ih => exact .one a b c (s _ _ (by omega) m) l ih
  | two a b c m l n _ _ i j => exact .two a b c (s _ _ (by omega) m) l n i j
theorem Path.mono {l i w h d} (t : Path B l i w h d) : Path B' l i w h d := by
  induction t with
  | col t =>
    refine .col ?_
    generalize 0 = h at t
    induction t with
    | first a b c e m => exact .first a b c e (s _ _ (by omega) m)
    | next a b c e m _ ih => exact .next a b c e (s _ _ (by omega) m) ih
  | node a b c e m _ ih => exact .node a b c e (s _ _ (by omega) m) ih
end
variable {C C' : Log In Cell} {P : C4 → D → Prop}
theorem fst_mono (s : ∀ e, C e → C' e) (z y) (_ : kind z ≠ 2) : fst C (z, y) → fst C' (z, y) := fun ⟨c, m, e⟩ => ⟨c, s _ m, e⟩
theorem same (hc : ¬ sig.Col C) {z y z' y'} (m : fst C (z, y)) (m' : fst C (z', y')) (a : cl z = cl z') (b : y.lo = y'.lo) : z = z' := by
  obtain ⟨c, m, rfl⟩ := m; obtain ⟨c', m', rfl⟩ := m'; exact congrArg Prod.fst (Sig.uniq hc m m' a b)
theorem rch {z y} (m : fst C (z, y)) (n : sig.Named C P (cl z) y.lo) : fst (sig.Reach C P) (z, y) ∧ ∀ c d, off z c = some d → sig.Named C P c d := by
  obtain ⟨c, m, rfl⟩ := m; have r := Sig.Named.reach (e := (z, c)) n m; exact ⟨⟨c, r, rfl⟩, fun _ _ o => .inr ⟨_, r, W_of o⟩⟩
theorem Lt.cl {h i w d} (t : Lt (fst C) h i w d) (n : sig.Named C P (6, 0, h, i) d) : Lt (fst (sig.Reach C P)) h i w d := by
  induction t with
  | leaf a b c m => exact .leaf a b c (rch m (by rwa [cl_k a, b, c])).1
  | one a b c m l _ ih => have r := rch m (by rwa [cl_k a, b, c]); exact .one a b c r.1 l (ih (r.2 _ _ (by simp [off, St, a, c])))
  | two a b c m l u _ _ i j => have r := rch m (by rwa [cl_k a, b, c]); exact .two a b c r.1 l u (i (r.2 _ _ (by simp [off, St, a, c]))) (j (r.2 _ _ (by simp [off, St, a, c, Nat.add_mod])))
theorem Lt.uniq (hc : ¬ sig.Col C) {h i w d} (t : Lt (fst C) h i w d) : ∀ {h' i' w' d'}, Lt (fst C) h' i' w' d' → h = h' → i = i' → d = d' → w.length = w'.length → w = w' := by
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
theorem Cn.cl {l i h w d} (t : Cn (fst C) l i h w d) (n : sig.Named C P (4, l, h, i) d) : Cn (fst (sig.Reach C P)) l i h w d := by
  induction t with
  | first a b c e m => exact .first a b c e (rch m (by rwa [cl_k a, b, c])).1
  | next a b c e m _ ih => have r := rch m (by rwa [cl_k a, b, c]); exact .next a b c e r.1 (ih (r.2 _ _ (by simp [off, a])))
theorem Cn.uniq (hc : ¬ sig.Col C) {l i h w d} (t : Cn (fst C) l i h w d) : ∀ {h' w' d'}, Cn (fst C) l i h' w' d' → h = h' → d = d' → w = w' := by
  induction t with
  | first a b c e m => intro _ _ _ t f g; cases t with
    | first a' b' c' _ m' => rw [same hc m m' (by rw [cl_k a, cl_k a', b, b', c, c', f]) g]
    | next a' b' c' e' m' => cases same hc m m' (by rw [cl_k a, cl_k a', b, b', c, c', f]) g; exact (e e').elim
  | next a b c e m _ ih => intro _ _ _ t f g; cases t with
    | first a' b' c' e' m' => cases same hc m m' (by rw [cl_k a, cl_k a', b, b', c, c', f]) g; exact (e' e).elim
    | next a' b' c' _ m' t => cases same hc m m' (by rw [cl_k a, cl_k a', b, b', c, c', f]) g; rw [ih t rfl rfl]
theorem Path.cl {l i w h d} (t : Path (fst C) l i w h d) (n : sig.Named C P (if h = 0 then 4 else 5, l, h, i / 2 ^ h) d) : Path (fst (sig.Reach C P)) l i w h d := by
  induction t with
  | col t => exact .col (t.cl (by simpa using n))
  | node a b c e m _ ih => have r := rch m (by rwa [cl_k a, b, c, e]); exact .node a b c e r.1 (ih (r.2 _ _ (by simp [off, St, a, c, Nat.testBit_eq_decide_div_mod_eq])))
theorem Path.uniq (hc : ¬ sig.Col C) {l i w w' h d} (t : Path (fst C) l i w h d) : ∀ {d'}, Path (fst C) l i w' h d' → d = d' → w = w' := by
  induction t with
  | col t => intro _ u g; cases u with | col u => exact t.uniq hc u rfl g
  | node a b c e m _ ih => intro _ u g; cases u with | node a' b' c' e' m' u => cases same hc m m' (by rw [cl_k a, cl_k a', b, b', c, c', e, e']) g; exact ih u rfl
namespace FStmt
variable (N : FStmt)
inductive Tx (C : Log In Cell) (x : N.X) : List (In × Cell) → In → Prop
  | start {d y z} : Lt (fst C) (N.lh x) 0 (N.lst x) d → fst C (N.sid x d, y) → St z → ix z = 0 → z.cv = y.lo → Tx C x [] z
  | more {L e z} : Tx C x L e.1 → C e → St z → ix z = ix e.1 + 1 → z.cv = e.2.1.lo → Tx C x (L ++ [e]) z
def items : List K → List (In × Cell) → In → List (Itm (List K) In Cell)
  | u, [], z => [.msg (u ++ w8 z)]
  | u, e :: L, z => if kind e.1 = 2 then .msg (u ++ w8 e.1) :: .coin e.2 :: items [] L z else if kind e.1 = 9 then .msg u :: .root e.1 :: items [] L z else items (u ++ w8 e.1) L z
theorem items_roots {r z} : ∀ L u, r ∈ roots (items u L z) → ∃ e ∈ L, e.1 = r
  | [], _, h => by cases h
  | e :: L, _, h => by
    have t : ∀ u, r ∈ roots (items u L z) → ∃ v ∈ e :: L, v.1 = r := fun u h => (items_roots L u h).imp fun _ x => ⟨.tail e x.1, x.2⟩
    unfold items at h; split_ifs at h
    exacts [t _ h, (List.mem_cons.mp h).elim (fun x => ⟨e, .head _, x.symm⟩) (t _), t _ h]
variable {N}
theorem sid_k (x d) : cl (N.sid x d) = (0, 0, 0, 0) := by simp [cl, St, kind, tree, ht, ix, N.sid0 x d]
theorem Tx.st {x L z} (h : N.Tx C x L z) : St z := by cases h <;> assumption
theorem Tx.all {x L z} (h : N.Tx C x L z) : ∀ e ∈ L, C e := by
  induction h with
  | start => simp
  | more _ m _ _ _ ih => exact List.forall_mem_append.mpr ⟨ih, List.forall_mem_singleton.mpr m⟩
theorem Tx.mono (s : ∀ e, C e → C' e) {x L z} (h : N.Tx C x L z) : N.Tx C' x L z := by
  induction h with
  | start e a g h i => exact .start (e.mono (fst_mono s)) (a.imp fun _ u => ⟨s _ u.1, u.2⟩) g h i
  | more _ m a b c ih => exact .more ih (s _ m) a b c
theorem Tx.uniq (hc : ¬ sig.Col C) {x x' L L' z} (h : N.Tx C x L z) (h' : N.Tx C x' L' z) : x = x' ∧ L = L' := by
  induction h generalizing L' with
  | start e a _ g i => cases h' with
    | start e' a' _ _ i' =>
      have u := same hc a a' (by rw [sid_k, sid_k]) (i.symm.trans i')
      cases (N.sid0 _ _).2.symm.trans ((congrArg In.m0 u).trans (N.sid0 _ _).2)
      have := N.inj _ _ _ u
      exact ⟨this.2.2 (e.uniq hc e' this.1 rfl rfl this.2.1), rfl⟩
    | more t => omega
  | more t m _ a b ih => cases h' with
    | start => omega
    | more t' m' _ a' b' =>
      cases Sig.uniq hc m m' ((cl_st t.st).trans (by rw [Nat.succ.inj (a.symm.trans a')]; exact (cl_st t'.st).symm)) (b.symm.trans b')
      exact ⟨(ih t').1, by rw [(ih t').2]⟩
theorem Tx.cl {x L z} (h : N.Tx C x L z) (w : ∀ c d, off z c = some d → sig.Named C P c d) : N.Tx (sig.Reach C P) x L z := by
  induction h with
  | start e a g h i =>
    have r := rch a (w _ _ (by rw [sid_k, ← i]; simp [off, g]))
    exact .start (e.cl (r.2 _ _ (by simp [off, kind, N.sid0]))) r.1 g h i
  | @more L e z t m a b c ih =>
    have r : sig.Reach C P e := Sig.Named.reach (w _ _ (by show off z (GSeal.cl e.1) = some e.2.1.lo; rw [cl_st t.st, ← c]; simp [off, a, b])) m
    exact .more (ih fun _ _ o => .inr ⟨e, r, W_of o⟩) r a b c
variable (N)
@[reducible] noncomputable def fmt : Fmt sig N.X (List K) (List K) where
  R := In
  ptr _ _ r := sig.W r
  Chain C x tr z := ∃ L, N.Tx C x L z ∧ tr = items [] L z
  Opens C x l r i s := kind r = 9 ∧ 0 < N.dp x l ∧ ∃ w, Path (fst C) l i w (N.dp x l) r.m0 ∧ s = w.take (N.nw x l)
  chain_mono s := fun ⟨L, t, e⟩ => ⟨L, t.mono s, e⟩
  opens_mono s := fun ⟨a, b, w, t, e⟩ => ⟨a, b, w, t.mono (fst_mono s), e⟩
  chain_cl := fun ⟨L, t, e⟩ => ⟨L, t.cl fun _ _ w => .inl (W_of w), e⟩
  chain_ptr := by
    rintro C x _ z l r ⟨L, t, rfl⟩ m c d w
    obtain ⟨e, me, rfl⟩ := items_roots _ _ (List.mem_of_getElem? m)
    exact .inr ⟨e, (t.cl fun _ _ w => .inl (W_of w)).all e me, w⟩
  chain_uniq hc := by rintro ⟨L, t, rfl⟩ ⟨L', t', rfl⟩; obtain ⟨a, rfl⟩ := t.uniq hc t'; exact ⟨a, rfl⟩
  opens_cl := fun ⟨a, b, w, t, e⟩ => ⟨a, b, w, t.cl (.inl (W_of (by simp [off, a, b.ne']))), e⟩
  opens_uniq hc := by rintro ⟨-, -, w, t, rfl⟩ ⟨-, -, w', t', rfl⟩; rw [t.uniq hc t' rfl]
variable {α : Type} (x : N.X)
def norm : IOP (List K) Cell (List K) α → ℕ → List K → IOP (List K) Cell (List K) α
  | .ret a, nr, _ => if 2 ≤ nr then .ret a else .rej
  | .rej, _, _ => .rej
  | .send n k, nr, b => norm (k (b.take n)) nr (b.drop n)
  | .commit n k, nr, b => if nr = 1 then norm k 2 (b.drop (N.skip x)) else .commit n (.send 0 (norm k (nr + 1)))
  | .coin n k, nr, _ => .coin n fun c => .send 0 (norm (k c) nr)
  | .read l i k, nr, b => if 2 ≤ nr then (if l = 1 then norm (k (N.stm x)) nr b else .read (l - 1) i fun s => norm (k s) nr b) else .rej
def ver (p : N.X → IOP (List K) Cell (List K) α) (x : N.X) : IOP (List K) Cell (List K) α := .send 0 (N.norm x (p x) 0)
/-- the tables of the transcript with the statement as table 1 -/
def ins (T : List (Tab (List K))) : List (Tab (List K)) := T.take 1 ++ (fun _ => some (N.stm x)) :: T.drop 1
variable {N x}
theorem norm_safe {ε Φ} {p : IOP (List K) Cell (List K) α} {T T' nr} (b) (h : p.Safe ε Φ T) (r : nr ≤ 1 ∧ T = T' ∧ T'.length = nr ∨ 2 ≤ nr ∧ T = N.ins x T' ∧ T' ≠ []) :
    (N.norm x p nr b).Safe ε (fun T a => Φ (N.ins x T) a) T' := by
  induction p generalizing T T' nr b with
  | ret => unfold norm; split; swap; trivial; cases (r.resolve_left (by omega)).2.1; exact h
  | rej => trivial
  | send n k ih => exact ih _ _ (h _) r
  | commit n k ih =>
    unfold norm; split
    · obtain ⟨-, rfl, l⟩ := r.resolve_right (by omega)
      obtain ⟨u, rfl⟩ := List.length_eq_one_iff.mp (l.trans ‹_›)
      exact ih _ (h _) (.inr ⟨le_rfl, rfl, nofun⟩)
    · refine fun u m => ih _ (h u) (r.imp (fun a => ⟨by omega, by rw [a.2.1], by simp [a.2.2]⟩) fun a => ⟨by omega, ?_, by simp⟩)
      obtain ⟨_, _, rfl⟩ := List.exists_cons_of_ne_nil a.2.2; rw [a.2.1]; rfl
  | coin n k ih => exact le_trans (Fmt.card_mono fun c y s => y fun m => ih c m s r) h
  | read l i k ih =>
    unfold norm; split; swap; trivial
    obtain ⟨-, rfl, n⟩ := r.resolve_left (by omega)
    obtain ⟨_, _, rfl⟩ := List.exists_cons_of_ne_nil n
    split
    · subst l; exact ih _ _ (h _ rfl) (.inr ⟨‹_›, rfl, n⟩)
    · exact fun s e => ih _ _ (h s (match l, ‹¬ l = 1›, e with | 0, _, e | _ + 2, _, e => e)) (.inr ⟨‹_›, rfl, n⟩)
end FStmt
/-! cells: the calls j = 0, 1, .. of one draw are shown together -/
def own (z : In) : In := if kind z = 2 then setJ z 0 else z
def val (z : In) (c : Cell) : Out := if kind z = 2 ∧ jj z ≠ 0 then c.2 ⟨jj z - 1, by unfold jj; omega⟩ else c.1
def prim (C : Log In Cell) (g : In × Out) : Prop := ∃ c, C (own g.1, c) ∧ val g.1 c = g.2
theorem setJ_tag (z) {j} (h : j < 256) : (setJ z j).ct.a.toNat = z.ct.a.toNat - 65536 * jj z + 65536 * j := by
  have := z.ct.a.isLt; rw [setJ, BitVec.toNat_ofNat]; unfold jj; omega
theorem setJ_spec (z) {j} (h : j < 256) : kind (setJ z j) = kind z ∧ jj (setJ z j) = j := by have := setJ_tag z h; unfold kind jj at *; omega
theorem setJ_setJ (z) {j} (h : j < 256) (k) : setJ (setJ z j) k = setJ z k := by rw [setJ, setJ_tag z h, (setJ_spec z h).2, Nat.add_sub_cancel]; rfl
theorem setJ_self (z) : setJ z (jj z) = z := by rw [setJ, Nat.sub_add_cancel (by unfold jj; omega), BitVec.ofNat_toNat, BitVec.setWidth_eq]
theorem ent (z y) (h : kind z ≠ 2 ∨ jj z = 0) : prim C (z, y) → fst C (z, y) := fun ⟨c, m, e⟩ =>
  ⟨c, by have : own z = z := by unfold own; split; exacts [h.resolve_left (not_not.mpr ‹_›) ▸ setJ_self z, rfl]
         exact this ▸ m, (if_neg (by show ¬ (kind z = 2 ∧ jj z ≠ 0); omega)).symm.trans e⟩
variable {N : FStmt} {x : N.X} {α : Type}
def Inv (C : Log In Cell) (x : N.X) (L : List (In × Cell)) (st : D) (ci : ℕ) (pre : N.fmt.Tr) (u : List K) : Prop :=
  (∀ z, St z → z.cv = st → ix z = ci → N.Tx C x L z) ∧ ∀ L' z, FStmt.items [] (L ++ L') z = pre ++ FStmt.items u L' z
theorem Fl.inv {st ci ws z pre} (h : Fl (prim C) st ci ws z) : ∀ {L u}, Inv C x L st ci pre u → ∃ L', Inv C x L' z.cv (ix z) pre (u ++ ws) := by
  induction h with
  | nil => exact fun i => ⟨_, by rwa [List.append_nil]⟩
  | @cons v y ws z a m _ ih =>
    intro L u i
    obtain ⟨c, m, rfl⟩ := ent _ _ (.inl (by omega)) m
    exact List.append_assoc .. ▸ ih (L := L ++ [(v, c)]) ⟨fun z s e f => .more (i.1 v (.inl a) rfl rfl) m s f e, fun L' z' => by rw [List.append_assoc, i.2]; simp [FStmt.items, a]⟩
theorem Ex.acc (fn : ∀ z c c', C (z, c) → C (z, c') → c = c') {p : IOP (List K) Cell (List K) α} {st ci pe rts nr a} (h : Ex (prim C) N x p st ci pe rts nr a) :
    ∀ L pre, Inv C x L st ci pre [] → rts = roots pre → ∃ rest suf, N.fmt.Acc C x (N.norm x p nr rest) (pre ++ [.msg (pe ++ rest)]) suf a := by
  induction h with
  | ret n => exact fun _ _ _ _ => ⟨[], [], by rw [FStmt.norm, if_pos n]; exact .ret⟩
  | send m l _ ih => exact fun L pre i t => have ⟨rest, suf, c⟩ := ih L pre i t; ⟨m ++ rest, suf, by subst l; simpa only [FStmt.norm, List.take_left, List.drop_left, List.append_assoc] using c⟩
  | stm m l _ ih => exact fun L pre i t => have ⟨rest, suf, c⟩ := ih L pre i t; ⟨m ++ rest, suf, by simpa only [FStmt.norm, ← l, if_true, List.drop_left, List.append_assoc] using c⟩
  | @commit n k st ci pe rts nr a pad z y u f g m _ ih =>
    intro L pre i t
    obtain ⟨L, i⟩ := f.inv i; obtain ⟨c, m, rfl⟩ := ent _ _ (.inl (by omega)) m
    obtain ⟨rest, suf, e⟩ := ih (L ++ [(z, c)]) (pre ++ [.msg (pe ++ pad)] ++ [.root z]) ⟨fun v s e f => .more (i.1 z (.inr (.inr g)) rfl rfl) m s f e, fun L' z' => by rw [List.append_assoc, i.2]; simp [FStmt.items, g]⟩ (by simp [t, roots_append, roots])
    exact ⟨pad, _, by rw [FStmt.norm, if_neg u]; exact .commit (.send e)⟩
  | @coin n k st ci pe rts nr a ws pad z y f w g j m _ ih =>
    intro L pre i t
    obtain ⟨L, i⟩ := f.inv i; obtain ⟨c, m, rfl⟩ := ent _ _ (.inr j) m
    have tx := i.1 z (.inr (.inl g)) rfl rfl
    obtain ⟨rest, suf, e⟩ := ih c ⟨rfl, fun q y' l ⟨c', m', e⟩ => by
        have s := setJ_spec z (j := q + 1) (by omega)
        simp only [own, val, s, g, if_true, setJ_setJ z (j := q + 1) (by omega), ne_eq, Nat.succ_ne_zero, not_false_eq_true, and_self, Nat.add_sub_cancel] at m' e
        rw [← j, setJ_self] at m'; exact fn _ _ _ m' m ▸ e⟩
      (L ++ [(z, c)]) (pre ++ [.msg (pe ++ pad)] ++ [.coin c]) ⟨fun v s e f => .more tx m s f e, fun L' z' => by rw [List.append_assoc, i.2]; simp [FStmt.items, g, w]⟩ (by simp [t, roots_append, roots])
    exact ⟨pad, _, .coin ⟨L, tx, by simpa [FStmt.items, w] using (i.2 [] z).symm⟩ m (.send e)⟩
  | rds n _ ih => exact fun L pre i t => (ih L pre i t).imp fun _ u => u.imp fun _ c => by rwa [FStmt.norm, if_pos n, if_pos rfl]
  | read l n m r d _ q _ ih => exact fun L pre i t => (ih L pre i t).imp fun _ u => u.imp fun _ c => by rw [FStmt.norm, if_pos n, if_neg l]; exact .read (by simpa [t, roots_append, roots] using m) ⟨r.1, d, _, q.mono fun z y k => ent z y (.inl k), rfl⟩ c
theorem Top.acc (fn : ∀ z c c', C (z, c) → C (z, c') → c = c') {p : N.X → IOP (List K) Cell (List K) α} {a} (h : Top (prim C) N x (p x) a) : ∃ tr, N.fmt.Acc C x (N.ver p x) [] tr a := by
  obtain ⟨d, y, a5, a1, e⟩ := h
  obtain ⟨rest, suf, c⟩ := e.acc fn [] [] ⟨fun z s e f => .start (a5.mono fun z y k => ent z y (.inl k)) (ent _ _ (.inr (by simp [jj, N.sid0 x])) a1) s f e, fun _ _ => rfl⟩ rfl
  exact ⟨_, .send c⟩
/-- The model of G: a random function -/
@[reducible] noncomputable def ideal : Ideal In (In × Cell) := { rf In Cell with ans := fun ω q => (own q, ω (own q)), gr_ans := fun _ _ => rfl, ans_gr := fun _ _ _ h => Prod.ext rfl h }
/-- G(z), a uniform function of z -/
def gv (ω : ideal.Ω) (z : In) : Out := val z (ω (own z))
theorem gv_unif : IOP.Bal 1 gv := by
  have := (bal_restrict (V := Out) (fun z : In => (own z, if kind z = 2 ∧ jj z ≠ 0 then some (⟨jj z - 1, by unfold jj; omega⟩ : Fin 1024) else none))
    (Function.LeftInverse.injective (g := fun p => p.2.elim p.1 fun j => setJ p.1 (j + 1)) fun z => by
      unfold own; split_ifs with a b b
      · show setJ (setJ z 0) (jj z - 1 + 1) = z; rw [setJ_setJ z (by omega), Nat.sub_add_cancel (by omega), setJ_self]
      · show setJ z 0 = z; rw [← show jj z = 0 by omega, setJ_self]
      · omega
      · rfl)).equiv ((Equiv.piCongrRight fun _ => Equiv.piOptionEquivProd.symm).trans (Equiv.curry _ _ _).symm) (.refl _)
  convert this with ω; funext z; unfold gv val; dsimp; split <;> rfl
theorem prim_gv {ω z y} (h : ∀ e, C e → ideal.Gr ω e) (m : prim C (z, y)) : y = gv ω z := have ⟨_, m, e⟩ := m; e.symm.trans (congrArg (val z) (h _ m).symm)
variable (N) (p : N.X → IOP (List K) Cell (List K) α) (Φ : N.X → List (Tab (List K)) → α → Prop)
def FStmt.Know (D : Finset (In × Cell)) : Prop := ∀ x a, Top (prim (· ∈ D)) N x (p x) a → ∃ tr, N.fmt.Acc (· ∈ D) x (N.ver p x) [] tr a ∧ Φ x (N.ins x (N.fmt.tabs (· ∈ D) x tr)) a
variable {N p Φ}
/-- One step under G: Q e + Q^2 / 2^257, any number of formats, statements and proofs -/
theorem knowStep {ε : ℝ} (s : ∀ x, (p x).Safe ε (Φ x) []) (e0 : 0 ≤ ε) {β : Type} {Q : ℕ} (A : OP In (In × Cell) β) (hQ : ∀ ω, (A.calls (ideal.ans ω)).length ≤ Q) :
    ideal.Pr (fun ω => ¬ N.Know p Φ (ideal.log ω A ∅)) ≤ Q * ε + Q ^ 2 / 2 ^ 257 := by
  have st := rf_Step (R := sig.Rb (N.fmt.Bad ε (N.ver p) fun x T a => Φ x (N.ins x T) a)) (u := ε) (v := 1 / 2 ^ 256) e0 (by positivity)
    (fun D x n => by simpa only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul] using wt.fwd (fun B x => N.fmt.bad_density _ _ e0 B x) D x n) Q
  refine (ideal.bound0 e0 (by positivity) (fun D q => st D (own q)) Sig.not_rb_empty le_rfl A hQ fun ω c => by_contra fun n => c fun x a t => ?_).trans (le_of_eq (by rw [show (257 : ℕ) = 256 + 1 from rfl, pow_succ _ 256]; ring))
  have g := ideal.log_gr ω A ∅ fun _ m => (notMem_empty _ m).elim
  exact (t.acc fun _ _ _ m m' => (g _ m).symm.trans (g _ m')).imp fun _ k => ⟨k, N.fmt.readout (fun _ _ => id) n (fun m => FStmt.norm_safe m (s x) (.inl ⟨by omega, rfl, rfl⟩)) k⟩
/-- at 2^-132: below 1 at 1.35 x 2^128 calls (128.43 bits) -/
theorem bits_short : (27 * 2 ^ 128 / 20 : ℝ) * (1 / 2 ^ 132) + (27 * 2 ^ 128 / 20) ^ 2 / 2 ^ 257 < 1 := by rw [show (257 : ℕ) = 256 + 1 from rfl, pow_succ _ 256]; norm_num
#print axioms knowStep
#print axioms gv_unif
end TowerProofs.GSeal
