import LedgerRules.SafeOpen
import LedgerRules.SafeCell
import LedgerRules.SafeLedger
/-! A body with witnesses for all its facts: actions, balance, roots. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) {Hs : Hist} (Au : Auth)

/-- body b in (or offered for) block t, with witnesses by cell -/
structure WB (W : Type) where
  b : Body W
  t : Nat
  vw : Nat → VWit W U Bool
  sw : Nat → SWit W U Bool
  id : Nat := 0   -- a free label
/-- an action in use: its pair, the rho of its cell, its position -/
structure AP (W : Type) where
  g : W × W
  rho : W
  p : Po W
/-- a made note, sealed, with its birth epoch -/
structure Mk (W : Type) where
  (k psi : W)
  v : U
  b : Nat
def AP.cm (a : AP W) : W := a.p.cm (val o) P a.rho
def AP.mkk (a : AP W) : W := a.p.mkk (val o) P
def AP.note (a : AP W) : Note W := ⟨a.p.y (val o) P a.rho, a.p.f, a.p.t, a.p.v⟩
def AP.isV (a : AP W) : Bool := a.p.isV (val o) P
def AP.out (a : AP W) : Bool := !a.p.sp && !a.isV o P
def AP.nk (a : AP W) (e : U) : Bool × W × U := a.p.key (val o) P e
def Mk.cm (n : Mk W) : W := cmOf (val o) n.k n.psi n.v
namespace WB
variable (z : WB W)
def c : Nat := z.b.As.length
def x (k : Nat) : VPub W U Bool := z.b.vpub o P (zero o) k
def A (k : Nat) : W := z.b.As.getD k (zero o)
def lk (k : Nat) : Lk W := (z.vw k).link (val o) P (z.x o P k)
def cell (k : Nat) : List (AP W) :=
  ((z.x o P k).g.zip (z.vw k).pos).filterMap fun q => if q.1.1 then some ⟨q.1.2, (z.vw k).rho, q.2⟩ else none
def aps : List (AP W) := (range z.c).flatMap (z.cell o P)
def sps : List (AP W) := (z.aps o P).filter (·.p.sp)
def outs : List (AP W) := (z.aps o P).filter (·.out o P)
def omk (a : AP W) : Mk W := ⟨a.p.k (val o) P a.rho, a.p.psi (val o) P a.rho, a.p.v, z.t / P.E⟩
def chg : Mk W := ⟨(z.vw (z.c - 1)).kF, z.A o (z.c - 1), (z.vw (z.c - 1)).w - z.b.fee, z.t / P.E⟩
def mks : List (Mk W) := (z.outs o P).map (z.omk o P) ++ [z.chg o P]
def us : List W := if z.b.coin = 0 then [] else [z.b.u o]
/-- what the games' moves read from these witnesses -/
def mv : Moves (Note W) W := ⟨(z.sps o P).map (·.note o P), (z.outs o P).map fun a => (a.g.1, a.p.v.toNat),
  [(z.b.cmF, (z.chg o P).v.toNat)]⟩
/-- the bare key of the last cell; a ground if that cell says so -/
def dk : W := (z.vw (z.c - 1)).dk (val o) P
def ds : List W := if (z.vw (z.c - 1)).bd then [z.dk o P] else []
def ug : List W := z.us o ++ z.ds o P
def isB (g : W × W) : Prop := z.b.n.toNat < z.b.pairs.length ∧ g = z.b.dp o
def roots : List W := (z.sps o P).map (·.cm o P) ++ z.ug o P
end WB
def sig : Sig (WB W) (AP W) (Mk W) W :=
  ⟨(·.sps o P), (·.mks o P), (·.ug o P), (·.cm o P), fun a => (a.p.b (val o) P).toNat, (·.p.v.toNat), (·.cm o), (·.b), (·.v.toNat)⟩

def trC (t : Nat) (l : List W) : List (Call W) := treeC o (zero o) t (2 * l.length - 1).log2 l
/-- native calls of the signed part: m with its trees and memo chunks (u is added by hdC) -/
def mC (b : Hd W) : List (Call W) := let ch := chunks 8 ((b.memo.length + 7) / 8) b.memo
  (DomainTagNumber.m, [(val o).pk b.n b.vbal b.branch b.till, (val o).n2 (.ofNat b.As.length) (.ofNat b.memo.length), o.num b.coin, b.lane,
    memoRoot o b.memo, tree o DomainTagNumber.ta b.As]) :: (trC o DomainTagNumber.ta b.As ++ trC o DomainTagNumber.tm (ch.map (o.H DomainTagNumber.mm)) ++ ch.map (DomainTagNumber.mm, ·))
def hdC (b : Hd W) : List (Call W) := mC o b ++ if b.coin = 0 then [] else [(DomainTagNumber.u, [o.num b.coin])]
variable {o P}
/-- what holds of a witnessed body on any chain; Sg = the signatures that the box lets pass -/
structure BOk (N : Slot o P Hs) (Sg : W × W → Prop) (D : List (Call W)) (z : WB W) : Prop where
  count : 0 ≤ z.b.n.toNat ∧ z.b.n.toNat ≤ P.maxN ∧ z.b.pairs.length = z.b.n.toNat + z.b.ex P ∧ z.c = P.cells z.b.n.toNat
  nodup : (z.b.cmF :: z.b.pairs.flatMap fun g => [g.1, g.2]).Nodup
  vbal : z.b.vbal ≤ P.MAX ∨ 0 - z.b.vbal ≤ P.MAX
  short : z.b.short = true
  hd : hdC o z.b.toHd ⊆ D
  v : ∀ k < z.c, VOk o P Hs (z.x o P k) (z.vw k) ∧ (z.vw k).shape P Hs = true ∧ callsV N.sc (z.x o P k) (z.vw k) ⊆ D ∧
    (z.vw k).e = z.b.x
  s : ∀ k < z.c, SOk o P Au (z.b.spub o P k) (z.sw k) ∧ callsS o P (z.b.spub o P k) (z.sw k) ⊆ D ∧
    Sg ((z.sw k).au, (z.sw k).msg (val o) P (z.b.spub o P k))
/-- its cells are anchored in the chain with leaves lv and views vs, below block t -/
def Anch (o : Ops W) (P : Par) (Hs : Hist) (lv : List (List W)) (vs : List (View W)) (z : WB W) : Prop :=
  ∀ k < z.c, ∃ n ≤ z.t, n ≤ vs.length ∧ P.x n = z.b.x.toNat ∧
    (z.vw k).rt = AppendTrees.root2 (nd o DomainTagNumber.nd) (zero o) P.dH P.dI (lv.take n) ∧
    ∃ sn, Run o P Hs (vs.take n) sn ∧ (z.vw k).hr = Hs.root o sn
/-- an accepted chain (leaves lv, views vs) whose bodies, oldest first, are Z -/
structure COk (N : Slot o P Hs) (Sg : W × W → Prop) (D : List (Call W)) (lv : List (List W)) (vs : List (View W))
    (Z : List (WB W)) : Prop where
  body : ∀ z ∈ Z, BOk Au N Sg D z ∧ Anch o P Hs lv vs z
  run : ∃ s, Run o P Hs vs s
  actsT : actsT vs = Z.flatMap fun z => z.b.pairs.map (z.t, z.b.x.toNat, ·)
  leaf : ∀ h l, lv[h]? = some l → ∀ y, y ∈ l ↔ ∃ z ∈ Z, z.t = h ∧ y ∈ z.b.leaves
  high : ∀ z ∈ Z, z.t < lv.length
  age : ∀ z ∈ Z, z.t / P.E ≤ z.b.x.toNat + 1
  sorted : Z.Pairwise fun y z => y.t ≤ z.t
  coins : Z.Pairwise fun y z => y.b.coin ≠ 0 → y.b.coin ≠ z.b.coin
  tree : ∀ n, tree2C o (zero o) DomainTagNumber.nd P.dH P.dI (lv.take n) ⊆ D
  file : N.fileC vs ⊆ D

/-- what is known of one action in use -/
structure APk (N : Slot o P Hs) (D : List (Call W)) (z : WB W) (k : Nat) (a : AP W) : Prop where
  lt : k < z.c
  rho : a.rho = (z.vw k).rho
  ok : PosOk o P Hs (z.vw k) a.g a.p
  pos : posC o P a.rho a.p ⊆ D
  e : (z.vw k).e = z.b.x
  nf : N.nfC (a.nk o P z.b.x).2.1 z.b.x ⊆ D ∧ N.nfC (a.nk o P z.b.x).2.1 (z.b.x + 1) ⊆ D
  climb : climbC o DomainTagNumber.nd (a.p.leaf (val o) P a.rho z.b.x).2 a.p.path ⊆ D
  virt : a.isV o P = true → N.aC a.p.o a.p.row ⊆ D ∧ N.gC a.p.o z.b.x a.p.row ⊆ D
  len : a.p.path.length = P.dI + P.dH
  row : a.p.row.shape = P.vt.shape
  mem : (true, a.p) ∈ (z.x o P k).on.zip (z.vw k).pos

variable {Au} {N : Slot o P Hs} {Sg : W × W → Prop} {D : List (Call W)} {z z' : WB W}
theorem BOk.weak {Sg'} (g : ∀ x, Sg x → Sg' x) (h : BOk Au N Sg D z) : BOk Au N Sg' D z :=
  { h with s := fun k l => let ⟨a, b, c⟩ := h.s k l; ⟨a, b, g _ c⟩ }
theorem COk.weak {Sg' lv vs Z} (g : ∀ x, Sg x → Sg' x) (h : COk Au N Sg D lv vs Z) : COk Au N Sg' D lv vs Z :=
  { h with body := fun z m => (h.body z m).imp_left (·.weak g) }
theorem acts_of {vs : List (View W)} {Z : List (WB W)} (h : actsT vs = Z.flatMap fun z => z.b.pairs.map (z.t, z.b.x.toNat, ·)) :
    acts vs = Z.flatMap fun z => z.b.pairs.map (z.b.x.toNat, ·) := by
  have := congrArg (map Prod.snd) h
  simp only [actsT, map_flatMap, map_map, Function.comp_def, map_id'] at this
  rw [← this, acts, ← flatMap_map Prod.fst fun v : View W => v.pairs, zipIdx_map_fst]
theorem COk.acts {lv vs Z} (h : COk Au N Sg D lv vs Z) : acts vs = Z.flatMap fun z => z.b.pairs.map (z.b.x.toNat, ·) := acts_of h.actsT
theorem chunks_flat {α} (C n : Nat) (l : List α) : (chunks C n l).flatten = l.take (n * C) := by
  induction n generalizing l with
  | zero => simp [chunks]
  | succ n ih => rw [chunks, flatten_cons, ih, Nat.succ_mul, Nat.add_comm, take_add]
theorem chunks_len {α} (C n : Nat) (l : List α) : (chunks C n l).length = n := by
  induction n generalizing l <;> simp_all [chunks]
theorem Cx.tree (c : Cx o P D) {t l m} (a : trC o t l ⊆ D) (b : trC o t m ⊆ D) (n : l.length = m.length)
    (e : tree o t l = tree o t m) : l = m := by
  simp only [ChainCircuits.tree, root_eq, trC, ← n] at a b e
  exact c.nc.root a b n (by have := @Nat.lt_log2_self (2 * l.length - 1); omega) e
theorem mC_sub {b : Hd W} (h : hdC o b ⊆ D) : mC o b ⊆ D := (append_subset.1 h).1
/-- m fixes the signed part -/
theorem Cx.hd (c : Cx o P D) {b b' : Hd W} (x : mC o b ⊆ D) (y : mC o b' ⊆ D) (s : b.short = true) (s' : b'.short = true)
    (e : b.m o P = b'.m o P) : b = b' := by
  simp only [mC, cons_subset, append_subset] at x y
  simp only [Hd.m, uN_on c.ok.on, u_on c.ok.on] at e
  simp only [Hd.short, Bool.and_eq_true, decide_eq_true_eq] at s s'
  have := (c.nc.args x.1 y.1 e).2
  simp only [cons.injEq, and_true] at this
  obtain ⟨e1, e2, e5, e6, e3, e4⟩ := this
  have e1 := c.num.pk e1; have e5 := c.num _ _ s.2 s'.2 e5
  obtain ⟨l1, l2⟩ := c.num.n2 e2
  have l1 := congrArg UInt64.toNat l1; have l2 := congrArg UInt64.toNat l2
  rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at l1 l2
  have e4 := c.tree x.2.1.1 y.2.1.1 l1 e4
  have e3 := congrArg flatten (c.nc.map (f := id) (fun _ _ => id) x.2.2 y.2.2 (c.tree x.2.1.2 y.2.1.2 (by simp [chunks_len, l2]) e3))
  rw [chunks_flat, chunks_flat, take_of_length_le (by omega), take_of_length_le (by omega)] at e3
  cases b; cases b'; simp_all
theorem on_zip (x : VPub W U Bool) (l : List (Po W)) : x.on.zip l = (x.g.zip l).map fun q => (q.1.1, q.2) := by
  simp [VPub.on, zip_map_left]
theorem BOk.cell (h : BOk Au N Sg D z) {k} (hk : k < z.c) {a} (m : a ∈ z.cell o P k) : APk N D z k a := by
  obtain ⟨q, hq, e⟩ := mem_filterMap.1 m
  obtain ⟨v, sh, cs, ex⟩ := h.v k hk
  split at e
  · next on =>
    cases e
    have mp := (of_mem_zip hq).2
    simp only [callsV, append_subset] at cs
    have c : _ ⊆ D := fun y hy => cs.1.2 (mem_flatMap.2 ⟨q.2, mp, hy⟩)
    simp only [append_subset, ex] at c
    simp only [VWit.shape, Bool.and_eq_true, all_eq_true, beq_iff_eq] at sh
    exact ⟨hk, rfl, v.pos q hq on, c.1.1.1.1, ex, ⟨c.1.1.1.2, c.1.1.2⟩, c.1.2,
      fun e => by have := c.2; rw [show q.2.isV (val o) P = true from e] at this; exact append_subset.1 this, (sh.1.2 _ mp).1, (sh.1.2 _ mp).2, by rw [on_zip]; exact mem_map.2 ⟨q, hq, by simp [on]⟩⟩
  · cases e
theorem BOk.ap (h : BOk Au N Sg D z) {a} (m : a ∈ z.aps o P) : ∃ k, a ∈ z.cell o P k ∧ APk N D z k a :=
  let ⟨k, hk, m⟩ := mem_flatMap.1 m; ⟨k, m, h.cell (mem_range.1 hk) m⟩
theorem WB.mem_aps {k a} (hk : k < z.c) (m : a ∈ z.cell o P k) : a ∈ z.aps o P := mem_flatMap.2 ⟨k, mem_range.2 hk, m⟩

theorem slice {α} (l : List α) (a C : Nat) : (range C).filterMap (fun i => l[a + i]?) = (l.drop a).take C := by
  induction C with
  | zero => rfl
  | succ C ih => rw [range_succ, filterMap_append, ih, take_add_one, getElem?_drop]; cases h : l[a + C]? <;> simp [h]
theorem slices {α} (l : List α) (C c : Nat) : (range c).flatMap (fun k => (l.drop (k * C)).take C) = l.take (c * C) := by
  induction c with
  | zero => simp
  | succ c ih => rw [range_succ, flatMap_append, ih, Nat.succ_mul, take_add]; simp
theorem BOk.plen (h : BOk Au N Sg D z) {k} (hk : k < z.c) : (z.vw k).pos.length = P.C := by
  have := (h.v k hk).2.1; simp only [VWit.shape, Bool.and_eq_true, beq_iff_eq] at this; exact this.1.1
theorem WB.glen (k) : (z.x o P k).g.length = P.C := by simp [WB.x, Body.vpub]
theorem BOk.cell_g (h : BOk Au N Sg D z) {k} (hk : k < z.c) :
    (z.cell o P k).map (·.g) = ((z.b.pairs.take z.b.n.toNat).drop (k * P.C)).take P.C := by
  have e : (z.cell o P k).map (·.g) = (((z.x o P k).g.zip (z.vw k).pos).map Prod.fst).filterMap
      fun g => if g.1 then some g.2 else none := by
    rw [WB.cell, map_filterMap, filterMap_map]; congr 1; funext q; cases h : q.1.1 <;> simp [h]
  rw [e, map_fst_zip (by rw [WB.glen, h.plen hk]; exact Nat.le_refl _), ← slice, WB.x, Body.vpub, filterMap_map]
  congr 1; funext i; cases h : (z.b.pairs.take z.b.n.toNat)[k * P.C + i]? <;> simp only [Function.comp, h] <;> rfl
variable (c : Cx o P D) (h : BOk Au N Sg D z)
include c h
theorem BOk.cells : 0 < z.c ∧ z.b.n.toNat ≤ z.c * P.C ∧ z.c ≤ max 1 z.b.n.toNat := by
  obtain ⟨-, _, _, e⟩ := h.count
  rcases Nat.eq_zero_or_pos z.b.n.toNat with a | a
  · have := c.ok.C.1; rw [e, a, Par.cells, Nat.div_eq_of_lt (by omega)]; simp
  have C := c.ok.C.1
  have := Nat.div_add_mod (z.b.n.toNat + P.C - 1) P.C
  have := Nat.mod_lt (z.b.n.toNat + P.C - 1) C
  have p : 0 < (z.b.n.toNat + P.C - 1) / P.C := Nat.div_pos (by omega) C
  rw [e, Par.cells, Nat.max_eq_right p, Nat.max_eq_right a, Nat.mul_comm]
  refine ⟨p, by omega, Nat.div_le_of_le_mul ?_⟩
  obtain ⟨n, en⟩ : ∃ n, z.b.n.toNat = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos a).symm⟩
  have := Nat.le_mul_of_pos_left n C
  rw [en, Nat.mul_add]; omega
theorem BOk.aps_pairs : (z.aps o P).map (·.g) = z.b.pairs.take z.b.n.toNat := by
  rw [WB.aps, map_flatMap, flatMap_congr fun k hk => h.cell_g (mem_range.1 hk), slices,
    take_of_length_le (by have := (h.cells c).2.1; rw [length_take]; omega)]
theorem BOk.aps_sub : (z.aps o P).map (·.g) <+ z.b.pairs := h.aps_pairs c ▸ take_sublist ..
theorem BOk.memP {a} (m : a ∈ z.aps o P) : a.g ∈ z.b.pairs := (h.aps_sub c).subset (mem_map_of_mem m)
theorem BOk.aps_len : (z.aps o P).length = z.b.n.toNat := by
  have := congrArg length (h.aps_pairs c); rw [length_map, length_take] at this; have := h.count; omega
omit c in
theorem BOk.lkC {k} (hk : k < z.c) : linkC o P (z.vw k).prev ⊆ D ∧ linkC o P (z.lk o P k) ⊆ D ∧
    z.A o k = (z.lk o P k).cell (val o) P := by
  obtain ⟨v, _, cs, _⟩ := h.v k hk
  simp only [callsV, append_subset] at cs
  exact ⟨cs.1.1.1.2, cs.1.1.2, v.cell⟩
theorem BOk.prev {k} (hk : k < z.c) : (z.vw k).prev = z.lk o P ((if k = 0 then z.c else k) - 1) :=
  have l : (if k = 0 then z.c else k) - 1 < z.c := by split <;> omega
  c.link (h.lkC hk).1 (h.lkC l).2.1 ((h.v k hk).1.link.symm.trans (h.lkC l).2.2)
theorem BOk.last : (z.x o P (z.c - 1)).last = true ∧ (z.x o P (z.c - 1)).fee = z.b.fee ∧ (z.x o P (z.c - 1)).cmF = z.b.cmF := by
  have := (h.cells c).1
  have e : z.c - 1 + 1 = z.b.As.length := by unfold WB.c at *; omega
  simp [WB.x, Body.vpub, e]
theorem BOk.chg : z.b.cmF = (z.chg o P).cm o ∧ cmC o (z.chg o P).k (z.chg o P).psi (z.chg o P).v ∈ D ∧
    z.b.fee ≤ (z.vw (z.c - 1)).cap ∧ (z.vw (z.c - 1)).cap ≤ (z.vw (z.c - 1)).w ∧ (z.vw (z.c - 1)).w ≤ P.MAX := by
  obtain ⟨v, _, cs, _⟩ := h.v (z.c - 1) (by have := (h.cells c).1; omega)
  obtain ⟨l, f, m⟩ := h.last c
  have a := v.cmF l; have b := v.fee
  have d := cs (show cmC o (z.vw (z.c - 1)).kF (z.x o P (z.c - 1)).A ((z.vw (z.c - 1)).w - (z.x o P (z.c - 1)).fee) ∈ _ by simp [callsV])
  rw [f] at a b d; rw [m] at a
  exact ⟨a, d, b⟩

omit c h in
def AP.net (a : AP W) : Int := if a.p.sp then a.p.v.toNat else -(a.p.v.toNat : Int)
omit c h in
theorem fold_net (r : W) (l : List ((Bool × W × W) × Po W)) (s : U) :
    ((((l.map fun q => (q.1.1, q.2)).foldl (fun s q => (val o).selN q.1 ((val o).selN q.2.sp ((val o).add s q.2.v)
      ((val o).sub s q.2.v)) s) s).toNat : Int) - s.toNat -
      ((l.filterMap fun q => if q.1.1 then some (⟨q.1.2, r, q.2⟩ : AP W) else none).map AP.net).sum) % 2 ^ 64 = 0 := by
  induction l generalizing s with
  | nil => simp
  | cons q l ih =>
    rw [map_cons, foldl_cons, filterMap_cons]
    have := ih ((val o).selN q.1.1 ((val o).selN q.2.sp ((val o).add s q.2.v) ((val o).sub s q.2.v)) s)
    have := s.toNat_lt; have := q.2.v.toNat_lt
    cases a : q.1.1 <;> cases b : q.2.sp <;>
      simp only [a, b, vselN, vadd, vsub, AP.net, map_cons, sum_cons, UInt64.toNat_add, UInt64.toNat_sub, Bool.false_eq_true,
        ite_true, ite_false] at * <;> omega
omit c h in
theorem net_split (M : Nat) (l : List (AP W)) (b : ∀ a ∈ l, a.p.v.toNat ≤ M ∧ (a.isV o P = true → a.p.v.toNat = 0)) :
    (l.map AP.net).sum = (((l.filter (·.p.sp)).map (·.p.v.toNat)).sum : Nat) - (((l.filter (·.out o P)).map (·.p.v.toNat)).sum : Nat) ∧
    ((l.filter (·.p.sp)).map (·.p.v.toNat)).sum + ((l.filter (·.out o P)).map (·.p.v.toNat)).sum ≤ l.length * M := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have := ih fun x hx => b x (.tail _ hx); have := b a (.head _)
    have q : a.out o P = (!a.p.sp && !a.isV o P) := rfl
    cases e : a.p.sp <;> cases v : a.isV o P <;> simp only [e, v, q, filter_cons, map_cons, sum_cons, AP.net, length_cons, Nat.succ_mul,
      Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false, Bool.and_true, Bool.and_false, true_imp_iff] at this ⊢ <;> omega
omit c h in
theorem sum_flat {α} (f : α → List Int) (l : List α) : (l.flatMap f).sum = (l.map fun x => (f x).sum).sum := by
  induction l <;> simp_all
/-- Balance in the integers. -/
theorem BOk.bal : ((((z.sps o P).map (·.p.v.toNat)).sum : Nat) : Int) =
    (((z.outs o P).map (·.p.v.toNat)).sum : Nat) + (z.chg o P).v.toNat + toInt z.b.vbal + z.b.fee.toNat := by
  obtain ⟨n, en⟩ : ∃ n, z.c = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (h.cells c).1).symm⟩
  have en' : z.b.As.length = n + 1 := en
  have r := sum_chain (fun j => (z.vw j).prev.s.toNat - (z.x o P j).vbal.toNat)
    (fun j => (z.lk o P j).s.toNat + (if (z.x o P j).last then (z.vw j).w else 0).toNat)
    (fun j => ((z.cell o P j).map AP.net).sum) n (fun j _ => by
      obtain ⟨F, e1, e2⟩ : ∃ F : U, (z.lk o P j).s = F - (if (z.x o P j).last then (z.vw j).w else 0) ∧
          ((F.toNat : Int) - ((z.vw j).prev.s - (z.x o P j).vbal).toNat - ((z.cell o P j).map AP.net).sum) % 2 ^ 64 = 0 :=
        ⟨_, by simp only [WB.lk, VWit.link, on_zip]; rfl, fold_net (o := o) ..⟩
      rw [e1]; generalize (if (z.x o P j).last then (z.vw j).w else 0) = w
      have := (z.x o P j).vbal.toNat_lt; have := w.toNat_lt
      simp only [UInt64.toNat_sub] at *; omega)
    fun j hj => by
      have : ¬ j = n := by omega
      simp [h.prev c (show j + 1 < z.c by omega), WB.x, Body.vpub, en', this]
  rw [← sum_flat, ← map_flatMap, ← en, h.prev c (show 0 < z.c by omega)] at r
  obtain ⟨e, b⟩ := net_split P.MAX.toNat (z.aps o P) fun a m => let ⟨_, _, k⟩ := h.ap m; ⟨k.ok.rng, fun v => congrArg UInt64.toNat (k.ok.kind v).2.1⟩
  have l : (z.aps o P).length ≤ P.maxN := by
    have := h.aps_len c; have := h.count; omega
  have := Nat.mul_le_mul_right P.MAX.toNat l
  have := c.ok.sum.1; rw [Nat.add_mul] at this
  obtain ⟨_, _, f1, f2, f3⟩ := h.chg c
  have vb := h.vbal; have := z.b.vbal.toNat_lt; have := z.b.fee.toNat_lt
  have l1 := (h.last c).1
  simp only [en, Nat.add_sub_cancel] at f1 f2 f3 l1
  simp only [WB.aps, en, l1, ite_true, Nat.add_sub_cancel, show (z.x o P 0).vbal = z.b.vbal from rfl] at r e
  simp only [WB.sps, WB.outs, WB.chg, WB.aps, en, Nat.add_sub_cancel, toInt, UInt64.le_iff_toNat_le, UInt64.toNat_sub,
    UInt64.toNat_zero] at *
  split <;> omega

omit c h in
theorem fold_or (l : List (Bool × Po W)) (b : Bool) (e : l.foldl (fun c q => (val o).or c (q.2.clr (val o) q.1)) b = true) :
    b = true ∨ ∃ q ∈ l, q.1 = true ∧ q.2.sp = true ∧ q.2.r = true := by
  induction l generalizing b with
  | nil => exact .inl e
  | cons q l ih =>
    rcases ih _ e with e | ⟨x, m, e⟩
    · simp only [vor, Pos.clr, vand, Bool.or_eq_true, Bool.and_eq_true] at e; exact e.imp_right fun e => ⟨q, .head _, e⟩
    · exact .inr ⟨x, .tail _ m, e⟩
/-- every rho of the bundle is a called hash of one of its roots -/
theorem BOk.rho {k} (hk : k < z.c) : ∃ t g, (DomainTagNumber.r, [t, g]) ∈ D ∧ (z.vw k).rho = o.H DomainTagNumber.r [t, g] ∧ g ∈ z.roots o P := by
  obtain ⟨n, en⟩ : ∃ n, z.c = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (h.cells c).1).symm⟩
  have pv : ∀ j < n, (z.vw (j + 1)).prev = z.lk o P j := fun j hj => by simpa using h.prev c (show j + 1 < z.c by omega)
  refine roots_good (fun r => ∃ t g, (DomainTagNumber.r, [t, g]) ∈ D ∧ r = o.H DomainTagNumber.r [t, g] ∧ g ∈ z.roots o P) (fun j => (z.vw j).rho)
    (fun j => (z.lk o P j).owed) n (fun j hj e => ?_) (fun j hj e => ?_) ?_ k (by omega)
  · have lt : j < z.c := by omega
    obtain ⟨v, _, cs, _⟩ := h.v j lt
    cases cl : (z.vw j).clr (val o) (z.x o P j) with
    | true =>
      refine .inl ⟨_, _, cs (by simp [callsV]), v.rho cl, ?_⟩
      rcases fold_or _ _ cl with q | ⟨q, m, q1, q2, q3⟩
      · rcases Bool.or_eq_true_iff.1 q with q | q
        · obtain ⟨g, hu⟩ := v.clrU q
          simp only [WB.x, Body.vpub, bne_iff_ne] at g hu
          simp [WB.roots, WB.ug, WB.us, g, hu]
        · obtain ⟨d, _, g, _⟩ := v.bd q
          simp only [WB.x, Body.vpub, Bool.and_eq_true, beq_iff_eq] at d
          obtain rfl : j = z.c - 1 := by have := d.1; unfold WB.c; omega
          simp [WB.roots, WB.ug, WB.ds, WB.dk, q, g]
      · rw [on_zip] at m; obtain ⟨y, my, rfl⟩ := mem_map.1 m
        refine mem_append_left _ (mem_map.2 ⟨⟨y.1.2, (z.vw j).rho, y.2⟩, mem_filter.2 ⟨WB.mem_aps lt ?_, q2⟩, ((v.pos y my q1).clr q2 q3).symm⟩)
        exact mem_filterMap.2 ⟨y, my, by simp only at q1; simp [q1]⟩
    | false =>
      simp only [WB.lk, VWit.link, cl, vand, vor, vnot, Bool.not_false, Bool.and_true, Bool.or_eq_false_iff] at e
      cases j with
      | zero => have := v.new1 rfl; simp [e.1] at this
      | succ i => exact .inr ⟨i, rfl, pv i (by omega) ▸ e.2, by rw [v.keep e.1, pv i (by omega)]; rfl⟩
  · have v := (h.v (j + 1) (by omega)).1
    cases nw : (z.vw (j + 1)).nw with
    | true => have := v.newOk nw; rw [pv j hj] at this; simp [this] at e
    | false => rw [v.keep nw, pv j hj]; rfl
  · have v := (h.v 0 (by omega)).1
    have := v.newOk (v.new1 rfl)
    rw [h.prev c (by omega)] at this; simpa [en] using this
end LedgerRules.Safe
