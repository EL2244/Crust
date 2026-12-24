import LedgerRules.SafeChain
import LedgerRules.LiveNode
/-! From the node (Chain) and a table of witnesses for each block to COk. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) {Hs : Hist} (Au : Auth)
abbrev Look (W : Type) := Fact W → Option (Wit W)
/-- a block, the witnesses of its facts, a label -/
abbrev WBlk (W : Type) := Blk W × Look W × Nat

variable {o P} in
/-- the calls of one witness -/
def witC (N : SC o P Hs) : Fact W × Wit W → List (Call W)
  | (.v x, .v ls w) => liftC o ls ++ callsV N x w
  | (.s x, .s w) => callsS o P x w
  | _ => []
/-- block subtrees, and the right edge of the upper tree after each block -/
def treesC (lv : List (List W)) : List (Call W) := lv.flatMap (treeC o (zero o) DomainTagNumber.nd P.dI) ++
  (range (lv.length + 1)).flatMap fun n => ndC DomainTagNumber.nd (edge (nd o DomainTagNumber.nd) (zero o) P.dH ((lv.map (AppendTrees.root (nd o DomainTagNumber.nd) (zero o) P.dI)).take n))
variable {o P} in
/-- the clear calls of a chain: anchors, note trees, history files, ids -/
def chainC (N : SC o P Hs) (ch : List (Blk W)) : List (Call W) := ancsC o P (arch o P Hs ch).ancs ++
  treesC o P (leaves o P ch) ++ N.fileC (views o P ch) ++ ch.flatMap (·.flatten.flatMap fun y => hdC o y.1.toHd)
variable {o P} in
/-- fact f has a witness in the table, with its calls listed and its signature passed -/
def Wd (N : Slot o P Hs) (Sg : W × W → Prop) (D : List (Call W)) (look : Look W) (f : Fact W) : Prop :=
  ∃ w, look f = some w ∧ (R o P Hs Au f w).isSome ∧ witC N.sc (f, w) ⊆ D ∧
    ∀ x s, f = .s x → w = .s s → Sg (s.au, s.msg (val o) P x)

def vwOf (look : Look W) (x : VPub W U Bool) : VWit W U Bool := match look (.v x) with
  | some (.v _ w) => w
  | _ => let z := zero o; ⟨0, z, z, z, z, z, z, z, false, false, 0, [], ⟨z, z, z, 0, 0, false⟩, z, 0, 0, [], false, 0⟩
def swOf (look : Look W) (x : SPub W U) : SWit W U Bool := match look (.s x) with
  | some (.s w) => w
  | _ => let z := zero o; ⟨z, z, z, [], 0, 0, []⟩
def wbOf (look : Look W) (b : Body W) (anc : W) (t id : Nat) : WB W :=
  ⟨b, t, fun k => vwOf o look (b.vpub o P anc k), fun k => swOf o look (b.spub o P k), id⟩
def ancIn (b : Blk W) (t : Body W) : W := ((b.flatten.find? (·.1 == t)).map (·.2.2)).getD (zero o)
def blkZ (l : WBlk W) (t : Nat) : List (WB W) := l.1.flatten.map fun y => wbOf o P l.2.1 y.1 (ancIn o l.1 y.1) t l.2.2
/-- the witnessed bodies of a chain (blocks newest first), oldest first -/
def mkZ : List (WBlk W) → List (WB W)
  | [] => []
  | l :: r => mkZ r ++ blkZ o P l r.length

variable {o P Au} {N : Slot o P Hs} {Sg : W × W → Prop} {D : List (Call W)} {look : Look W}
theorem Wd.v {x} (h : Wd Au N Sg D look (.v x)) : ∃ ls a, look (.v x) = some (.v ls (vwOf o look x)) ∧
    unlift o P x.anc ls = some a ∧ (vwOf o look x).shape P Hs = true ∧
    P.ok (V (val o) P Hs { x with anc := a } (vwOf o look x)) = true ∧ liftC o ls ⊆ D ∧ callsV N.sc x (vwOf o look x) ⊆ D := by
  obtain ⟨w, e, r, cs, _⟩ := h
  cases w with
  | s => cases r
  | d => cases r
  | v ls w =>
    simp only [R, Option.isSome_iff_exists, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Bool.and_eq_true] at r
    obtain ⟨_, a, u, ⟨⟨_, sh⟩, ok⟩, _⟩ := r
    simp only [vwOf, e]
    exact ⟨ls, a, rfl, u, sh, ok, (append_subset.1 cs).1, (append_subset.1 cs).2⟩
theorem Wd.s {x} (h : Wd Au N Sg D look (.s x)) : P.ok (S (val o) P Au x (swOf o look x)) = true ∧
    callsS o P x (swOf o look x) ⊆ D ∧ Sg ((swOf o look x).au, (swOf o look x).msg (val o) P x) := by
  obtain ⟨w, e, r, cs, sg⟩ := h
  cases w with
  | v => cases r
  | d => cases r
  | s w =>
    simp only [R, Option.isSome_iff_exists, Option.ite_none_right_eq_some, Bool.and_eq_true] at r
    simp only [swOf, e]
    exact ⟨r.choose_spec.1.2, cs, sg _ _ rfl rfl⟩
theorem mem_facts (hP : P.Ok) {b : Body W} {a k} (l : k < b.As.length) :
    .v (b.vpub o P a k) ∈ b.facts o P a ∧ .s (b.spub o P k) ∈ b.facts o P a := by
  constructor <;> exact mem_flatMap.2 ⟨k, mem_range.2 l, by simp [hP.on]⟩

theorem wb_body (hP : P.Ok) {b : Body W} {a t id} (count : 0 ≤ b.n.toNat ∧ b.n.toNat ≤ P.maxN ∧ b.pairs.length = b.n.toNat + b.ex P ∧ b.As.length = P.cells b.n.toNat)
    (nodup : (b.cmF :: b.pairs.flatMap fun g => [g.1, g.2]).Nodup) (vbal : b.vbal ≤ P.MAX ∨ 0 - b.vbal ≤ P.MAX) (short : b.short = true)
    (hd : hdC o b.toHd ⊆ D) (w : ∀ f ∈ b.facts o P a, Wd Au N Sg D look f) : BOk Au N Sg D (wbOf o P look b a t id) :=
  ⟨count, nodup, vbal, short, hd, fun _ l => let ⟨_, _, _, _, sh, ok, _, c2⟩ := (w _ (mem_facts hP l).1).v
      let vo := (V_ok hP.on ok).2; ⟨vo.anc (zero o), sh, c2, vo.xe⟩,
    fun _ l => let s := (w _ (mem_facts hP l).2).s; ⟨S_ok hP.on s.1, s.2⟩⟩
/-- A body that passes the native checks at an anchor of the chain, with witnesses for its facts (lifts included). -/
theorem wb_ok (c : Cx o P D) {lv vs as t id y} (A : Ancs o P Hs vs as) (rm : vs.length < 2 ^ P.dH) (aD : ancsC o P as ⊆ D)
    (rt : vs.map (·.root) = lv.map (root o DomainTagNumber.nd P.dI)) (b : BodyOk o P Hs as t y) (le : y.2.1 ≤ t)
    (hd : hdC o y.1.toHd ⊆ D) (w : ∀ f ∈ y.1.facts o P y.2.2, Wd Au N Sg D look f) :
    BOk Au N Sg D (wbOf o P look y.1 y.2.2 t id) ∧ Anch o P Hs lv vs (wbOf o P look y.1 y.2.2 t id) := by
  have key : ∀ k < y.1.As.length, ∀ v, v = vwOf o look (y.1.vpub o P y.2.2 k) → (VOk o P Hs (y.1.vpub o P (zero o) k) v ∧
      v.shape P Hs = true ∧ callsV N.sc (y.1.vpub o P (zero o) k) v ⊆ D ∧ v.e = y.1.x) ∧ ∃ n ≤ t, n ≤ vs.length ∧
      P.x n = y.1.x.toNat ∧ v.rt = AppendTrees.root2 (nd o DomainTagNumber.nd) (zero o) P.dH P.dI (lv.take n) ∧
      ∃ sn, Run o P Hs (vs.take n) sn ∧ v.hr = Hs.root o sn := by
    intro k l v ev
    obtain ⟨ls, a, _, u, sh, ok, c1, c2⟩ := (w _ (mem_facts c.ok l).1).v
    rw [← ev] at sh ok c2
    obtain ⟨ea, vo⟩ := V_ok c.ok.on ok
    obtain ⟨an, e, q⟩ := b.known
    have m : ancC o v.e v.rt v.hr v.sp ∈ D := c2 (by simp [callsV])
    obtain ⟨n, ln, an', e', q'⟩ := unlift_sound c.ok c.nc A aD (c.nz ⟨_, m, ea.trans (ancOf_eq c.ok ..)⟩) c1 e (q ▸ u)
    obtain ⟨e1, e2, e3, _⟩ := c.anc m (aD (mem_flatMap.2 ⟨an', mem_of_getElem? e', .head _⟩)) (ea.symm.trans q')
    obtain ⟨o1, o2, ⟨sn, o3, o4⟩, _⟩ := A.opn n an' e'
    have x' : P.x n = y.1.x.toNat := by
      have := A.le e'; have : P.x n ≤ n - 1 - P.lag := Nat.div_le_self ..
      have : 2 ^ P.dH ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by have := c.ok.d; omega)
      rw [← show v.e = y.1.x from vo.xe, e1, o1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    refine ⟨⟨vo.anc (zero o), sh, c2, vo.xe⟩, n, by omega, A.le e', x', ?_, sn, o3, e3.trans o4⟩
    rw [e2, o2, map_take, rt, root_eq, AppendTrees.root2, map_take, funext (root_eq o DomainTagNumber.nd P.dI)]; rfl
  exact ⟨⟨b.count, b.nodup, b.vbal, b.short, hd, fun k l => (key k l _ rfl).1,
    fun k l => let s := (w _ (mem_facts c.ok l).2).s; ⟨S_ok c.ok.on s.1, s.2⟩⟩, fun k l => (key k l _ rfl).2⟩

variable {ls : List (WBlk W)} {z : WB W}
theorem mem_blkZ {l t} (m : z ∈ blkZ o P l t) : ∃ y ∈ l.1.flatten, y.2.2 = ancIn o l.1 y.1 ∧ z = wbOf o P l.2.1 y.1 y.2.2 t l.2.2 := by
  obtain ⟨y, my, rfl⟩ := mem_map.1 m
  cases e : l.1.flatten.find? (·.1 == y.1) with
  | none => simpa using find?_eq_none.1 e y my
  | some y' =>
    have q : y'.1 = y.1 := by simpa using find?_some e
    exact ⟨y', mem_of_find?_eq_some e, by simp only [ancIn, q, e]; rfl, by simp only [ancIn, q, e]; rfl⟩
theorem blkZ_t {l t} (m : z ∈ blkZ o P l t) : z.t = t := by obtain ⟨_, _, rfl⟩ := mem_map.1 m; rfl
theorem mem_mkZ (m : z ∈ mkZ o P ls) : ∃ pre l r, ls = pre ++ l :: r ∧ z ∈ blkZ o P l r.length := by
  induction ls with
  | nil => cases m
  | cons l r ih =>
    rcases mem_append.1 m with m | m
    · obtain ⟨p, l', r', e, q⟩ := ih m; exact ⟨l :: p, l', r', by rw [e]; rfl, q⟩
    · exact ⟨[], l, r, rfl, m⟩
theorem mkZ_t (m : z ∈ mkZ o P ls) : z.t < ls.length := by
  obtain ⟨p, l, r, rfl, q⟩ := mem_mkZ m; simp [blkZ_t q]; omega
theorem actsT_snoc (vs : List (View W)) (v) : actsT (vs ++ [v]) = actsT vs ++ v.pairs.map (vs.length, ·) := by
  simp [actsT, zipIdx_append]
theorem blkZ_acts (Q : Par) (l : WBlk W) (t) (ms : List W := []) : ((blkZ o P l t).flatMap fun z => z.b.pairs.map (z.t, z.b.x.toNat, ·)) =
    (l.1.view o Q ms).pairs.map (t, ·) := by
  rw [blkZ, flatMap_map, Blk.view, map_flatMap]; simp only [map_map]; rfl
theorem trees_sub (lv : List (List W)) (n : Nat) : tree2C o (zero o) DomainTagNumber.nd P.dH P.dI (lv.take n) ⊆ treesC o P lv := by
  intro x m
  rcases mem_append.1 m with m | m
  · obtain ⟨l, a, b⟩ := mem_flatMap.1 m; exact mem_append_left _ (mem_flatMap.2 ⟨l, mem_of_mem_take a, b⟩)
  · rw [take_eq_take_min, map_take] at m
    obtain ⟨y, my, rfl⟩ := mem_map.1 m
    obtain ⟨i, mi, q⟩ := mem_flatMap.1 (tcalls_take _ _ _ _ _ my)
    exact mem_append_right _ (mem_flatMap.2 ⟨i, mem_range.2 (by have := mem_range.1 mi; omega), mem_map_of_mem q⟩)

/-- The bare ledger: the node accepts the chain, every fact has a witness, coins are single-use. -/
theorem link (c : Cx o P D) {s} (ch : Chain o P Hs (ls.map (·.1)) s) (cD : chainC N.sc (ls.map (·.1)) ⊆ D)
    (w : ∀ l ∈ ls, ∀ y ∈ l.1.flatten, ∀ f ∈ y.1.facts o P y.2.2, Wd Au N Sg D l.2.1 f)
    (co : (mkZ o P ls).Pairwise fun y z => y.b.coin ≠ 0 → y.b.coin ≠ z.b.coin) :
    COk Au N Sg D (leaves o P (ls.map (·.1))) (views o P (ls.map (·.1))) (mkZ o P ls) := by
  have sp := ch.spec c.ok N.toSound
  simp only [chainC, append_subset] at cD
  have key : ∀ z ∈ mkZ o P ls, (BOk Au N Sg D z ∧ Anch o P Hs (leaves o P (ls.map (·.1))) (views o P (ls.map (·.1))) z) ∧
      z.t / P.E ≤ z.b.x.toNat + 1 := by
    intro z m
    obtain ⟨p, l, r, e, q⟩ := mem_mkZ m
    obtain ⟨y, my, _, rfl⟩ := mem_blkZ q
    have ml : l ∈ ls := by simp [e]
    have e1 : ls.map (·.1) = p.map (·.1) ++ l.1 :: r.map (·.1) := by simp [e]
    have e2 : ls.map (·.1) = (p.map (·.1) ++ [l.1]) ++ r.map (·.1) := by simp [e]
    obtain ⟨_, c1, _⟩ := Chain.suffix (e1 ▸ ch)
    obtain ⟨_, _, pf⟩ := Chain.suffix (e2 ▸ ch)
    cases c1 with
    | cons c0 a =>
      have s0 := c0.spec c.ok N.toSound
      have b := (s0.apply_inv c.ok N.toSound a).1 y my
      obtain ⟨an, k1, k2⟩ := b.known
      have le := s0.anc.le k1
      simp only [views_length, length_map] at b le
      rw [← e2] at pf
      refine ⟨wb_ok c sp.anc (sp.n ▸ sp.room) cD.1.1.1 views_root { b with known := ⟨an, ?_, k2⟩ } le (fun x hx => cD.2 (mem_flatMap.2
        ⟨l.1, mem_map_of_mem ml, mem_flatMap.2 ⟨y, my, hx⟩⟩)) (w l ml y my), ?_⟩
      · obtain ⟨t, pf⟩ := pf
        rw [← pf, getElem?_append_left (List.getElem?_eq_some_iff.1 k1).1, k1]
      · have := N.exp.2 y.1.x.toNat; have := b.age
        exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul P.E_pos).2 (by show r.length < (y.1.x.toNat + 2) * P.E; omega))
  refine ⟨fun z m => (key z m).1, ⟨_, sp.run⟩, ?_, ?_, fun z m => by simpa using mkZ_t m, fun z m => (key z m).2, ?_, co,
    fun n => (trees_sub _ n).trans cD.1.1.2, cD.1.2⟩ <;> clear key sp w co cD ch
  · induction ls with
    | nil => rfl
    | cons l r ih => rw [map_cons, views_cons, mkZ, flatMap_append, actsT_snoc, ih, blkZ_acts P]; simp
  · induction ls with
    | nil => simp [leaves]
    | cons l r ih =>
      intro h x e y
      simp only [map_cons, leaves_cons, mkZ, mem_append, getElem?_append, leaves_len, length_map] at e ⊢
      split at e
      · rw [ih h x e y]
        exact ⟨fun ⟨z, a, b⟩ => ⟨z, .inl a, b⟩, fun ⟨z, a, b⟩ => ⟨z, a.resolve_right fun q => by have := blkZ_t q; omega, b⟩⟩
      · have : h = r.length := by have := (List.getElem?_eq_some_iff.1 e).1; simp at this; omega
        subst this; simp only [Nat.sub_self, getElem?_cons_zero, Option.some.injEq] at e; subst e
        constructor
        · intro m; obtain ⟨v, a, b⟩ := mem_flatMap.1 m; exact ⟨_, .inr (mem_map_of_mem a), rfl, b⟩
        · rintro ⟨z, a | a, b, d⟩
          · have := mkZ_t a; omega
          · obtain ⟨v, mv, rfl⟩ := mem_map.1 a; exact mem_flatMap.2 ⟨v, mv, d⟩
  · induction ls with
    | nil => exact .nil
    | cons l r ih =>
      exact pairwise_append.2 ⟨ih, pairwise_of_forall_mem_list fun a p b q => by rw [blkZ_t p, blkZ_t q]; exact Nat.le_refl _,
        fun a p b q => by rw [blkZ_t q]; exact Nat.le_of_lt (mkZ_t p)⟩
end LedgerRules.Safe
