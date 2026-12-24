import WalletProgram.Ground
import WalletProgram.NetSignatures
/-! The pool half of LawL.node on the net: chain > AcceptedN > WitClean with the signatures of each block > spend. -/
namespace LedgerRules.HushGames.OnceLinks
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.TransparentLane LedgerRules.Safe LedgerRules.Safe.Fam List LedgerRules.Safe.StandaloneCircuits
set_option linter.deprecated false
theorem mapM_mem {α β} {f : α → Option β} : ∀ {l : List α} {m}, l.mapM f = some m → ∀ a ∈ l, ∃ b ∈ m, f a = some b
  | [], _, _ => nofun
  | _ :: _, _, h => by
    simp only [mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h; obtain ⟨b, e, _, g, rfl⟩ := h
    exact forall_mem_cons.2 ⟨⟨b, .head _, e⟩, fun a u => (mapM_mem g a u).imp fun _ x => ⟨.tail _ x.1, x.2⟩⟩
theorem wit2_of {o : Ops W4} {P Hs} {F : Fam o P Hs} {Ln ch s Sg D D2} (c : Cx o P D) (nc2 : NC o.H (zero o) D2) (h : NodeO o P Hs F.sch Ln ch s) (fr : Fresh ch) (a : clear1 F ch ⊆ D) (b : clear2 F ch ⊆ D2)
    (k : Cover2 F Sg ch D D2) : WitClean F Sg ch D D2 := by
  refine ⟨nc2, witO (F := F.split _ nc2) c h fr (clear_sub a fun t m _ a => ?_) fun l r e y my f mf => ?_⟩
  · cases file_split (N := F.N t) (nc2 := nc2) (fun _ q => b (mem_eraseDups.2 (mem_flatMap.2 ⟨t, m, q⟩))) ▸ a
  · obtain ⟨w, a, b, d⟩ := k l r e y my f mf
    exact ⟨w, a, fun _ q => b (by rwa [← witC_split (N := F.N r.length) (nc2 := nc2) d])⟩
/-- SPEND, from the authority fact of any end (SafeT.., or wit below): no leaf is asked -/
theorem spend_of {o : Ops W4} {P Hs} {F : Fam o P Hs} {ch D D2 d J} {V : Nat → W4 × W4 → Prop} (w : WitClean F (SgT o P ch D fun t => SgQ o d 1 (V t) D) ch D D2) :
    ((Safe.bodies (ch.map (·.1))).map (·.m o P)).Nodup ∧ ∀ (x : HN W4) (p : Quo W4), x.2.pk = x.1.pk o P → p.au o d = x.1.au → x.calls (F.N 0).sc J ++ polQ o d 1 p ⊆ D →
    ∀ l r, l :: r <:+ ch → ∀ y ∈ l.1.flatten, ∀ g ∈ y.1.pairs, x.hit o P Hs J g = true → ∃ lo hi, let m := msgOf (val o) P (y.1.m o P) lo hi
      (Safe.Met p fun k => V r.length (k, m)) ∧ (∃ z ∈ D, z.1 = DomainTagNumber.msg ∧ o.H z.1 z.2 = m) ∧ ∀ au q, Ran o P D (au, q) → q.tau = none → q.msg o P = m → au = x.1.au ∧ q.hd = y.1.toHd := by
  have nd := (Hon.words (a := d) (h := ⟨[], []⟩) (Ver := fun _ => True) ⟨nofun, nofun⟩ (nil_subset _) (Nat.lt_succ_self _) (wit_imp (fun _ ⟨_, _, _, _, _, _, _, _, _, s⟩ p a b => (s p a b).imp fun _ _ => trivial) w)).replay
  refine ⟨nd, fun x p pk au k l r sf y my g mg e => ?_⟩
  obtain ⟨nc, c, Z, eb, H, _⟩ := w; have k := append_subset.1 k
  obtain ⟨z, mz, ez⟩ := mem_map.1 (eb ▸ inb sf my); have h := (H.body z mz).1
  obtain ⟨a, ma, rfl⟩ := h.pair (cx c _) (ez ▸ mg)
  have h' : (F.split _ nc).B (fun y => (∃ z ∈ D, z.1 = DomainTagNumber.msg ∧ o.H z.1 z.2 = y.2) ∧ AtTx o P ch (z.b.m o P) fun t => SgQ o d 1 (V t) D y) D z := { h with
    s := fun k l => by
      obtain ⟨a, b, m, lo, hi, p, q, r⟩ := h.s k l
      refine ⟨a, b, ⟨_, p, rfl, by rw [q]; simp only [msgOf, LedgerRules.ChainCircuits.u, c.ok.on]; rfl⟩, ?_⟩
      simp only [SWit.msg, msgOf, LedgerRules.ChainCircuits.u, c.ok.on, (cx c z.t).ok.on] at q
      exact (show m = z.b.m o P from (cons.inj (c.nc.args (b (.tail _ (.tail _ (.head _)))) p q).2).1.symm) ▸ r }
  obtain ⟨s, _, n⟩ := Fam.hit c h' pk k.1 ma e
  obtain ⟨_, _, lo, hi, _, s, g⟩ := Fam.authority (K := x.1) c h' s (fun _ t => k.1 (mem_append_left _ (mem_append_right _ t))) (n ▸ pk)
  rw [ez] at s g; exact ⟨lo, hi, pin nd sf my s.2 p k.2 au, s.1, fun _ _ v t e => have ⟨_, v⟩ := v.1; have u := g _ _ _ v t e; ⟨by simpa only [t, Option.getD_none] using u.1, u.2.1⟩⟩
variable (S : Setup) (F : Fam S.o S.b0.par S.Hs) (sp : Nat → Bool)
/-- the number of rows a witness brings (its auth length less one, mod 2^64; 0 for other witnesses); relC below is the ideal relation of the recursive design's authority: the quorum rule on as many rows as the witness brings (any t) -/
def rowsC : Wit W4 → Nat | .s w => (w.auth.length - 1) % 2 ^ 64 | _ => 0
def relC (o : Ops W4) (b : Branch W4) (H : Hist) (f : Fact W4) (v : Wit W4) := R o b.par H (quorum (rowsC v) b.d) f v
def AuOk (b : Branch W4) (s : Bool) : Prop := if s then b.au = .spread else b.au = .sc ∨ b.au = .recSig ∧ b.cc = false ∧ S.RX b = relC S.o b
/-- the family of the setup; sp n: the row of height n has the spread file -/
structure Tie : Prop where
  (ok : S.b0.par.Ok) (num : Safe.NumInj S.o)
  par : ∀ n, (br S n).par = F.at' n
  ev : ∀ n, hs S n = upH S.Hs (F.h n)
  rel : ∀ n, (br S n).r < 2 ^ 32 ∧ ∃ rr : Wit W4 → Nat, (∀ v, rr v < 2 ^ 64) ∧ rel S n = if sp n then RS S.o (F.at' n) (upH S.Hs (F.h n)) (br S n).r S.b0.d 1 else fun f v => R S.o (F.at' n) (upH S.Hs (F.h n)) (quorum (rr v) S.b0.d) f v
  tg : ∀ n, (F.N n).sc.core.Tg
  f2 : ∀ ch s, NodeO S.o S.b0.par S.Hs F.sch lane_ ch s → ∀ x ∈ clear2 F ch, WfQuad x.1 x.2
  r2 : ∀ n hr x ps rs, (F.at' n).ok ((upH S.Hs (F.h n)).chk (val S.o) hr x ps rs) = true → ∀ c ∈ (F.N n).sc.chkC hr x ps rs, WfQuad c.1 c.2
@[reducible] def mix (_ : Nat → Bool) : Fam S.o S.b0.par S.Hs := { F with Au := fun _ => box }
variable (w : Nat → Tb) (sg : Nat → Sigs W4)
/-- w n, sg n: the table and the signatures of the block of height n -/
def Gd : List Blk → Prop | [] => True | b :: c => ok S c b (w c.length) = some (sg c.length) ∧ Gd c
def used (n : Nat) (t : Tb) : Tb := t.filter fun y => (rel S n y.1 y.2).isSome
def wfb (x : Safe.Call W4) : Bool := x.1 != DomainTagNumber.nf && (Call.pool x.1 x.2).form S []
/-- The lists of a mined block b on c with table t: the node's calls and those of the true rows; the history's; the lane's -/
def blkD (c : List Blk) (b : Blk) (t : Tb) : List (Safe.Call W4) := let n := c.length; clear1 F (chOf S c) ++ clear1 F (chOf S (b :: c)) ++ (used S n t).flatMap fun y =>
  witC (F.N n).sc.core y ++ if sp n then spU S.o (F.at' n) (br S n).r S.b0.d y else authC S.b0.d S.o y
def blkH (c : List Blk) (b : Blk) (t : Tb) : List (Safe.Call W4) := (clear2 F (chOf S (b :: c)) ++ (used S c.length t).flatMap (slotC (F.N c.length).sc)).filter (wfb S)
def blkL (c : List Blk) : List (_root_.Lane.Cl Nat) := laneB S.o S.c [] [] (lblks S.o S.b0.par (lzOf c) (chOf S c))
def Lis (D D2 : List (Safe.Call W4)) (c : List Blk) : Prop := ∀ a r, a :: r <:+ c → blkD S F sp r a (w r.length) ⊆ D ∧ blkH S F r a (w r.length) ⊆ D2
/-- the authority fact: signatures of the block that holds the txid -/
abbrev SgB (D : List (Safe.Call W4)) (c : List Blk) := SgT S.o S.b0.par (chOf S c) D fun t => SgQ S.o S.b0.d 1 (· ∈ sg t) D
variable {S F sp w sg}
theorem rel_of {n} (a : (br S n).par = F.at' n) (e : hs S n = upH S.Hs (F.h n)) (d : (br S n).d = S.b0.d) (rl : (br S n).r < 2 ^ 32) (u : AuOk S (br S n) (sp n)) :
    ∃ rr : Wit W4 → Nat, (∀ v, rr v < 2 ^ 64) ∧ rel S n = if sp n then RS S.o (F.at' n) (upH S.Hs (F.h n)) (br S n).r S.b0.d 1 else fun f v => R S.o (F.at' n) (upH S.Hs (F.h n)) (quorum (rr v) S.b0.d) f v := by
  unfold rel AuOk at *; dsimp only; split at u <;> rename_i z <;> simp only [z, Bool.false_eq_true, ite_true, ite_false]
  · exact ⟨fun _ => 0, fun _ => Nat.two_pow_pos _, by rw [u, a, e, d]⟩
  rcases u with u | ⟨u, -, x⟩; exact ⟨fun _ => (br S n).r, fun _ => Nat.lt_trans rl (by decide), by rw [u, a, e, d]⟩
  exact ⟨rowsC, fun v => by unfold rowsC; split; exact Nat.mod_lt _ (Nat.two_pow_pos _); exact Nat.two_pow_pos _, by rw [u, x, e]; unfold relC; rw [a, d]⟩
theorem chOf_len : ∀ c, (chOf S c).length = c.length | [] => rfl | _ :: c => congrArg (· + 1) (chOf_len c)
theorem gd_of {P : Prog (net S)} {U : Univ P} : ∀ {c b t s}, U.ch c → U.blk c b t → ok S c b t = some s →
    ∃ w sg, Gd S w sg (b :: c) ∧ w c.length = t ∧ sg c.length = s ∧ ∀ a r, a :: r <:+ b :: c → U.blk r a (w r.length)
  | [], _, t, s, _, u, k => ⟨fun _ => t, fun _ => s, ⟨k, trivial⟩, rfl, rfl, fun _ _ e => (suffix_cons_iff.1 e).elim (by rintro ⟨⟩; exact u) fun e => nomatch eq_nil_of_suffix_nil e⟩
  | a :: c, b, t, s, ⟨⟨_, _, u', k'⟩, h⟩, u, k => by
    obtain ⟨w, sg, g, -, -, v⟩ := gd_of h u' k'
    have f : ∀ r : List Blk, r.length ≤ c.length + 1 → Gd S w sg r → Gd S (fun n => if n = c.length + 1 then t else w n) (fun n => if n = c.length + 1 then s else sg n) r := fun r => by
      induction r with
      | nil => exact fun _ _ => trivial
      | cons _ r ih => exact fun l g => ⟨by have : r.length ≠ c.length + 1 := Nat.ne_of_lt l; simp only [if_neg this]; exact g.1, ih (Nat.le_of_lt l) g.2⟩
    refine ⟨_, _, ⟨by simpa using k, f _ (Nat.le_refl _) g⟩, if_pos rfl, if_pos rfl, fun x r e => (suffix_cons_iff.1 e).elim (by rintro ⟨⟩; simpa using u) fun e => ?_⟩
    have : r.length ≠ c.length + 1 := Nat.ne_of_lt e.length_le
    simp only [if_neg this]; exact v x r e
theorem ok_inv {c b t s} (k : ok S c b t = some s) : b.1.ht = c.length ∧ ∃ r, next S (state S c) b = some r ∧ ∀ y ∈ r.2.1.flatten, ∀ f ∈ y.1.facts S.o (br S c.length).par y.2.2,
    ∃ v l, (f, v) ∈ t ∧ rel S c.length f v = some l ∧ l ⊆ s := by
  simp only [ok, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at k
  obtain ⟨_, g, r, e, _, -, ls, m, rfl⟩ := k
  refine ⟨by simp only [guard] at g; split at g <;> simp_all, r, e, fun y my f mf => ?_⟩
  obtain ⟨p, mp, mq⟩ := mem_flatten.1 my; obtain ⟨l, ml, a⟩ := mapM_mem m p mp
  unfold proved at a; split at a; cases a
  obtain ⟨q, a', rfl⟩ := Option.map_eq_some_iff.1 a; obtain ⟨z, mz, a⟩ := mapM_mem a' f (mem_flatMap.2 ⟨y, mq, mf⟩); obtain ⟨v, a, u⟩ := Option.bind_eq_some_iff.1 a
  obtain ⟨_, _, rfl, -⟩ := lookup_eq_some_iff.1 a
  exact ⟨v, z, by simp, u, fun _ x => mem_append_left _ (mem_flatten.2 ⟨_, ml, mem_flatten.2 ⟨z, mz, x⟩⟩)⟩
theorem opt_ok {ε α} {x : Except ε α} {r} (h : x.toOption = some r) : x = .ok r := by cases x <;> cases h; rfl
theorem re_up {Hs : Hist} {G G' : Hist} (e : Hs.re G = upH Hs G') {P o L Lb Ck st hd lb x} :
    checkNode P o (Hs.re G) L Lb Ck st hd lb x = checkNode P o (Hs.re (upH Hs G')) L Lb Ck st hd lb x := by
  have a : G.cap = G'.cap ∧ G.shape = G'.shape ∧ @Hist.chk G = @Hist.chk G' ∧ @Hist.build G = @Hist.build G' ∧ G.start = Hs.start :=
    ⟨(congrArg Hist.cap e :), (congrArg Hist.shape e :), (congrArg @Hist.chk e :), (congrArg @Hist.build e :), (congrArg Hist.start e :)⟩
  clear e; cases G; cases G'; dsimp only at a; obtain ⟨rfl, rfl, x, y, rfl⟩ := a; subst x y; rfl
variable (ti : Tie S F sp)
include ti
/-- The node of the net is the node of the ends -/
theorem acc : ∀ {c}, Gd S w sg c → AcceptedN S.o S.b0.par S.Hs F.sch (fun _ => S.L) (laneNet S.net S.o S.c) (fun _ _ _ => true)
    (c.map fun b => (((b.1.anc, b.1.wtx), b.1.lane), b.2.2, b.2.1)) (chOf S c) (state S c)
  | [], _ => .nil
  | b :: c, ⟨k, g⟩ => by
    obtain ⟨-, r, e, -⟩ := ok_inv k
    simp only [chOf, state, e, Option.map_some, Option.getD_some, map_cons]
    refine .cons (acc g) ?_
    unfold next at e; rw [ti.par] at e
    exact (re_up (ti.ev _)).symm.trans (opt_ok e)
theorem st_n {c} (g : Gd S w sg c) : (state S c).1.n = c.length := by simpa [chOf_len] using (acc ti g).split.1.toNode.split.1.n F.sch_ok
/-- the bodies that the net reads are the node's -/
theorem bodies_eq {b c} (g : Gd S w sg (b :: c)) : ∃ l, chOf S (b :: c) = l :: chOf S c ∧ bodies S b = l.1.flatten.map (·.1) := by
  obtain ⟨ht, r, e, -⟩ := ok_inv g.1
  refine ⟨r.2, by simp only [chOf, e, Option.map_some, Option.getD_some], ?_⟩
  have a := (checkNode_inv _ _ _ _ _ (opt_ok e)).1
  unfold checkBytes at a
  split at a; · cases a
  split at a; · cases a
  split at a; rotate_left; · cases a
  split at a; · cases a
  split at a; rotate_left; · cases a
  next ws _ p _ l m _ _ _ _ _ =>
    obtain ⟨_, _, _⟩ := r; cases a; rw [st_n ti g.2, ← ht] at p
    simp only [bodies, p, mapM_res m, Option.toList_some, flatMap_cons, flatMap_nil, append_nil, flatMap_map, ChainCircuits.wire, map_flatten, map_map, flatMap_def, Function.comp_def, map_cons, map_nil, flatten_cons, flatten_nil]
theorem suffix {l r} : ∀ {c}, Gd S w sg c → l :: r <:+ chOf S c → ∃ b c', Gd S w sg (b :: c') ∧ chOf S (b :: c') = l :: r ∧ b :: c' <:+ c
  | [], _, e => nomatch eq_nil_of_suffix_nil e
  | b :: c, g, e => (suffix_cons_iff.1 e).elim (fun e => ⟨b, c, g, e.symm, suffix_refl _⟩) fun e => have ⟨b, c', x, y, z⟩ := suffix g.2 e; ⟨b, c', x, y, z.trans (suffix_cons ..)⟩
omit ti in
theorem wfQuad_b {x : Safe.Call W4} (h : WfQuad x.1 x.2) : wfb S x = true := by
  obtain ⟨t, l⟩ := x; cases h; rfl; rfl
  next h => simp [wfb, Call.form, DomainTagNumber.record, DomainTagNumber.leaf, DomainTagNumber.quad, DomainTagNumber.ka, DomainTagNumber.nf, UInt64.lt_iff_toNat_lt]; omega
theorem cover {c D D2} (g : Gd S w sg c) (nc : NC S.o.H (zero S.o) D) (a : Lis S F sp w D D2 c) : Cover2 (mix S F sp) (SgB S sg D c) (chOf S c) D D2 := fun l r e y my f mf => by
  have nd := (acc ti g).split.1.toNode
  obtain ⟨x, c', g', ec, lt⟩ := suffix ti g e
  obtain ⟨-, q, eq, k⟩ := ok_inv g'.1
  obtain ⟨a, b⟩ := a _ _ lt; replace a := (append_subset.1 a).2; unfold blkH at b; generalize clear2 F _ = C2 at b
  simp only [chOf, eq, Option.map_some, Option.getD_some, cons.injEq] at ec; obtain ⟨rfl, rfl⟩ := ec
  have sh := NodeO.short nd _ (e.subset (.head _)) y my
  have at0 : ∀ Q : Nat → Prop, Q c'.length → AtTx S.o S.b0.par (chOf S c) (y.1.m S.o S.b0.par) Q := fun Q u => ⟨_, _, e, ⟨y, my, rfl⟩, (chOf_len c').symm ▸ u⟩
  rw [chOf_len] at mf ⊢; generalize c'.length = n at *
  have cx0 : Cx S.o (F.at' n) D := ⟨nc, ti.num, F.ok n⟩
  replace mf : f ∈ y.1.facts S.o (F.at' n) y.2.2 := mf
  replace k : ∀ f ∈ y.1.facts S.o (F.at' n) y.2.2, ∃ v l, rel S n f v = some l ∧ l ⊆ sg n ∧ (witC (F.N n).sc.core (f, v) ⊆ D ∧
      (if sp n then spU S.o (F.at' n) (br S n).r S.b0.d (f, v) else authC S.b0.d S.o (f, v)) ⊆ D) ∧ slotC (F.N n).sc (f, v) ⊆ D2 := fun f m =>
    have ⟨v, l, i, j, u⟩ := k y my f (ti.par n ▸ m); have i : (f, v) ∈ used S n (w n) := mem_filter.2 ⟨i, Option.isSome_of_eq_some j⟩
    ⟨v, l, j, u, append_subset.1 fun _ z => a (mem_flatMap.2 ⟨_, i, z⟩), fun _ z => b (mem_filter.2 ⟨mem_append_right _ (mem_flatMap.2 ⟨_, i, z⟩), wfQuad_b (by
      have : ∃ A l, R S.o (F.at' n) (upH S.Hs (F.h n)) A f v = some l := by
        obtain ⟨_, -, er⟩ := (ti.rel n).2; rw [er] at j; split at j; swap; exact ⟨_, _, j⟩
        obtain _ | _ | _ := f <;> obtain _ | _ | _ := v <;> first | exact ⟨box, _, j⟩ | cases z
      obtain ⟨_, _, j⟩ := this; obtain ⟨_, _, _, _, p, q⟩ := slot_ok (y := (f, v)) (F.ok n) j z; exact ti.r2 n _ _ _ _ p _ q)⟩)⟩
  obtain ⟨rl, rr, r6, er⟩ := ti.rel n; rw [er] at k
  show ∃ v, True1 _ (F.at' n) (upH _ (F.h n)) box _ _ ∧ witC (F.N n).sc.core _ ⊆ D ∧ slotC (F.N n).sc _ ⊆ D2
  obtain ⟨j, mj, m⟩ := mem_flatMap.1 mf
  simp only [cx0.ok.on, Bool.false_eq_true, ite_false, cons_append, nil_append, mem_cons, not_mem_nil, or_false] at m
  cases z : sp n <;> simp only [z, Bool.false_eq_true, ite_false, ite_true] at k ⊢ <;> rcases m with rfl | rfl
  · exact have ⟨v, _, u, _, p, q⟩ := k _ mf; ⟨v, ⟨by cases v <;> exact Option.isSome_of_eq_some u, nofun⟩, p.1, q⟩
  · obtain ⟨v, _, u, s, p, q⟩ := k _ mf
    cases v with
    | s v =>
      have u' := u; simp only [R, Option.ite_none_right_eq_some, Bool.and_eq_true, beq_iff_eq] at u'; have x := S_ok cx0.ok.on u'.1.2
      exact ⟨.s { v with auth := [] }, ⟨R_box u'.1.1.1 rfl ⟨x.opn, x.rng, rfl⟩, by
        rintro _ _ ⟨⟩ ⟨⟩; exact ⟨_, _, _, p.1 (.tail _ (.tail _ (.head _))), rfl, at0 _ ((true_quorum cx0 (r6 _) u s p.2).2 _ v rfl rfl)⟩⟩, p.1, q⟩
    | _ => cases u
  · exact have ⟨v, _, u, _, p, q⟩ := k _ mf; ⟨v, ⟨Option.isSome_of_eq_some u, nofun⟩, p.1, q⟩
  · have : Nonempty (SWit W4 UInt64 Bool) := ⟨⟨.z, .z, .z, [], 0, 0, []⟩⟩
    have ex : ∀ i < y.1.As.length, ∃ v, SpOk S.o (F.at' n) (upH S.Hs (F.h n)) D (br S n).r S.b0.d 1 (· ∈ sg n) (y.1.spub S.o (F.at' n) i) v := fun i u => by
      obtain ⟨v, s, u, t, p, -⟩ := k _ (mem_facts (o := S.o) cx0.ok u).2
      cases v with
      | s v => exact ⟨v, ⟨s, u, t⟩, p⟩
      | _ => cases u
    choose! sw hs using ex
    have u := mem_range.1 mj; have p := hs j u; have i := p.inv cx0
    refine ⟨.s { sw j with auth := [] }, ⟨R_box i.1 rfl ⟨i.2.1.opn, i.2.1.rng, rfl⟩, ?_⟩, p.2.1, nil_subset _⟩
    rintro _ _ ⟨⟩ ⟨⟩
    exact ⟨_, _, _, p.2.1 (.tail _ (.tail _ (.head _))), rfl, at0 _ (spread_sound cx0 rl (by simp [Hd.short] at sh; omega) hs u)⟩
omit ti in
theorem Gd.suf {r} : ∀ {c}, Gd S w sg c → r <:+ c → Gd S w sg r
  | [], g, e => eq_nil_of_suffix_nil e ▸ g | _ :: _, g, e => (suffix_cons_iff.1 e).elim (· ▸ g) g.2.suf
omit ti in
theorem ch_suf {r} : ∀ {c}, r <:+ c → chOf S r <:+ chOf S c
  | [], e => eq_nil_of_suffix_nil e ▸ suffix_refl _ | _ :: _, e => (suffix_cons_iff.1 e).elim (· ▸ suffix_refl _) fun e => (ch_suf e).trans (suffix_cons ..)
theorem clears {b c D D2} (g : Gd S w sg (b :: c)) (a : Lis S F sp w D D2 (b :: c)) {r} (e : r <:+ b :: c) : clear1 F (chOf S r) ⊆ D ∧ clear2 F (chOf S r) ⊆ D2 := by
  obtain _ | ⟨x, r⟩ := r
  · exact ⟨(append_subset.1 (append_subset.1 (a _ [] ⟨_, dropLast_concat_getLast (cons_ne_nil b c)⟩).1).1).1, nil_subset _⟩
  · exact ⟨(append_subset.1 (append_subset.1 (a _ _ e).1).1).2, fun _ q => (a _ _ e).2 (mem_filter.2 ⟨mem_append_left _ q, wfQuad_b (ti.f2 _ _ (acc ti (g.suf e)).split.1.toNode _ q)⟩)⟩
theorem lane {c BL Sh} (k : LaneTies S.c S.net.H) (g : Gd S w sg c) (a : blkL S c ⊆ BL) (s : Sh.flatMap (cSec S.c) ⊆ BL) (nc : NC S.net.H (zero S.o) (BL.map toW)) :
    LaneRun S.o S.b0.par (laneBuilt S.o S.c) (lzOf c) (chOf S c) (state S c).2.1 ∧ LaneSafe S.o S.b0.par S.c (S.c.lim BL) Sh (lzOf c) (chOf S c) (state S c).2.1 ∧ Fresh (chOf S c) := by
  have r : LaneRun S.o S.b0.par (laneBuilt S.o S.c) (lzOf c) (chOf S c) (state S c).2.1 := by simpa only [map_map, Function.comp_def, lzOf] using net_run _ _ _ (acc ti g).split.2
  have u : laneB S.o S.c Sh BL (lblks S.o S.b0.par (lzOf c) (chOf S c)) ⊆ BL := append_subset.2 ⟨append_subset.2 ⟨(append_subset.1 (append_subset.1 a).1).1, s⟩, Subset.refl _⟩
  have l := lane_safe k ti.ok.on r (nc.mono (map_subset _ u))
  refine ⟨r, ?_, (paid_fresh r.run.2 l.paid).1⟩
  suffices e : S.c.lim BL = S.c.lim (laneB S.o S.c Sh BL (lblks S.o S.b0.par (lzOf c) (chOf S c))) by rw [e]; exact l
  simp only [Cf.lim, _root_.Lane.Par.lim]; congr; funext t x; exact if_congr ⟨mem_append_right _, (u ·)⟩ rfl rfl
variable {b : Blk} {c : List Blk} {D D2} (g : Gd S w sg (b :: c)) (nc : NC S.o.H (zero S.o) D) (nc2 : NC S.o.H (zero S.o) D2) (a : Lis S F sp w D D2 (b :: c))
include g nc nc2 a
/-- The authority fact, in SafeT's form -/
theorem wit (fr : Fresh (chOf S (b :: c))) : WitClean (mix S F sp) (SgB S sg D (b :: c)) (chOf S (b :: c)) D D2 := have u := clears ti g a (suffix_refl _)
  wit2_of (F := mix S F sp) ⟨nc, ti.num, ti.ok⟩ nc2 (acc ti g).split.1.toNode fr u.1 u.2 (cover ti g nc a)
/-- Ground; its family is mix S F sp -/
def ground {BL Sh} (k : LaneTies S.c S.net.H) (l : blkL S (b :: c) ⊆ BL) (s : Sh.flatMap (cSec S.c) ⊆ BL) (ncL : NC S.net.H (zero S.o) (BL.map toW)) : Ground S (SgB S sg D (b :: c)) D D2 BL Sh (b :: c) :=
  have z := lane ti k g l s ncL
  ⟨mix S F sp, fun t => (ti.par t).symm, fun _ _ e => have ⟨h, _, n, _⟩ := ok_inv (g.suf e).1; have ⟨_, p, q⟩ := bodies_eq ti (g.suf e)
    ⟨h, Option.isSome_of_eq_some n, by rw [p]; rintro _ ⟨⟩; exact q.symm⟩, (acc ti g).split.1.toNode.split.1, z.2.2, wit ti g nc nc2 a z.2.2, z.1, ncL, z.2.1⟩
/-- One choice of witnesses serves every suffix -/
theorem oks (fr : ∀ r, r <:+ b :: c → Fresh (chOf S r)) : let G := (mix S F sp).split D2 nc2; ∃ lk, ∀ r, r <:+ b :: c → let ch := chOf S r
    G.Ok (SgB S sg D (b :: c)) D (leavesM (ch.map (mb S.o))) (viewsM S.o S.b0.par (ch.map (mb S.o))) (G.mkZ lk ch) (mkM S.o S.b0.par ch) := by
  classical
  intro G
  refine ⟨fun t f => if h : ∃ w, True1 S.o (G.at' t) (upH S.Hs (G.h t)) (G.Au t) (SgB S sg D (b :: c)) (f, w) ∧ witC (G.N t).sc (f, w) ⊆ D then some h.choose else none, fun r e => ?_⟩
  have h := NodeO.split (F := G) (acc ti (g.suf e)).split.1.toNode; have u := clears ti g a e
  refine Fam.link ⟨nc, ti.num, ti.ok⟩ h.1 (clear_sub u.1 fun t m _ a => ?_) (fun l r' e' y my f mf => ?_) (fr r e).1 ⟨(fr r e).2, h.2⟩
  · cases file_split (N := F.N t) (nc2 := nc2) (fun _ q => u.2 (mem_eraseDups.2 (mem_flatMap.2 ⟨t, m, q⟩))) ▸ a
  · have z : ∃ w, True1 S.o (G.at' r'.length) (upH S.Hs (G.h r'.length)) (G.Au r'.length) (SgB S sg D (b :: c)) (f, w) ∧ witC (G.N r'.length).sc (f, w) ⊆ D :=
      (cover ti g nc a l r' (e'.trans (ch_suf e)) y my f mf).imp fun _ x => ⟨x.1, fun _ q => x.2.1 (by rwa [← witC_split (N := F.N r'.length) (nc2 := nc2) x.2.2])⟩
    exact ⟨_, dite_eq_left z, z.choose_spec.1.1, z.choose_spec.2, z.choose_spec.1.2⟩
omit nc nc2 in
theorem txid_in : ∀ t ∈ Safe.bodies ((chOf S (b :: c)).map (·.1)), hdC S.o t.toHd ⊆ D := fun t m _ q =>
  (clears ti g a (suffix_refl _)).1 (mem_append_left _ (mem_append_right _ (mem_flatMap.2 ⟨t, m, q⟩)))
omit g nc nc2 a
theorem forms (t) : Tg (blkD S F sp c b t) ∧ (∀ x ∈ blkH S F c b t, x.1 ≠ DomainTagNumber.nf ∧ (Call.pool x.1 x.2).form S [] = true) ∧ Sm (blkL S c) :=
  ⟨Tg_app.2 ⟨Tg_app.2 ⟨clear_tg (fun _ _ => Tg_nil) _, clear_tg (fun _ _ => Tg_nil) _⟩, Tg_flat fun y => Tg_app.2 ⟨witC_tg (ti.tg _) _, by
      split; swap; exact authC_tg _ _
      unfold spU; split; swap; exact Tg_nil
      unfold spC; split; swap; exact Tg_nil
      unfold gamC LedgerRules.Safe.rowC; tg⟩⟩,
    fun x m => by simpa [wfb] using (mem_filter.1 m).2, Sm_app (Sm_app sm_lane Sm_nil) Sm_nil⟩
omit ti
theorem ded_sub {α} {f : α → W4} {x} : ∀ {l}, x ∈ ded f l → x ∈ l
  | _ :: _, m => (mem_cons.1 m).elim (· ▸ .head _) fun m => .tail _ (ded_sub (mem_filter.1 m).1)
theorem order_sub : ∀ n {l x}, x ∈ order S n l → x ∈ l
  | 0, _, _, m => m
  | n + 1, l, x, m => by
    unfold order at m; split at m; swap; exact m
    next e => exact (_root_.Lane.pick_perm e).subset ((mem_cons.1 m).elim (· ▸ .head _) fun m => .tail _ (order_sub n m))
theorem tx_body {x t} (m : x ∈ txsOf S b) (e : x.body = some t) : t ∈ bodies S b ∧ x.id = t.m S.o S.b0.par := by
  obtain m | m := mem_append.1 (order_sub _ m) <;> obtain ⟨z, u, rfl⟩ := mem_map.1 m <;> cases e
  exact ⟨(of_mem_zip (a := z.1) (b := z.2) u).1, rfl⟩
variable (S) in
/-- the notes that key k reads on a chain -/
def seen (k : Key) (c : List Blk) : List (HN W4) := c.flatMap fun a => (txsOf S a).flatMap fun u => (notes S k a.1.ht u).map fun y => (pakV S.o k.au k.vr y.j, y.nt)
/-- The pool half of LawL.node, from any Ground under SgB -/
theorem node_pool {BL Sh} (G : Ground S (SgB S sg D (b :: c)) D D2 BL Sh (b :: c)) {k : Key} {p : Quo W4} (au : p.au S.o S.b0.d = k.au) (pc : polQ S.o S.b0.d 1 p ⊆ D)
    (kc : ∀ t ∈ bodies S b, ∀ y ∈ seen S k (b :: c), y.calls (G.F.N 0).sc (t.x.toNat + 1) ⊆ D) {x i} (mx : x ∈ txsOf S b) (k0 : i.kind = 0) (h : hit S k c b x i = true) :
    ((Safe.bodies ((chOf S (b :: c)).map (·.1))).map (·.m S.o S.b0.par)).Nodup ∧ ∃ t ∈ x.body, t ∈ bodies S b ∧ x.id = t.m S.o S.b0.par ∧ ∃ lo hi, let m := msgOf (val S.o) S.b0.par x.id lo hi
      (Safe.Met p fun v => (v, m) ∈ sg c.length) ∧ (∃ z ∈ D, z.1 = DomainTagNumber.msg ∧ S.o.H z.1 z.2 = m) ∧ ∀ au q, Ran S.o S.b0.par D (au, q) → q.tau = none → q.msg S.o S.b0.par = m → au = k.au ∧ q.hd = t.toHd := by
  simp only [hit, k0, bne_self_eq_false, Bool.false_eq_true, ite_false, Option.any_eq_true, any_eq_true, Bool.and_eq_true, nfIn, hitK, map_cons, map_nil, flatten_cons, flatten_nil, append_nil, mem_singleton, exists_eq_left, beq_iff_eq] at h
  obtain ⟨t, e, a, ma, u, mu, y, my, -, -, g, mg, h⟩ := h
  obtain ⟨tb, ti⟩ := tx_body mx e; obtain ⟨nd, s⟩ := spend_of (J := t.x.toNat + 1) G.w
  have on : ∀ k, S.b0.par.off k = false := G.w.elim fun _ w => w.1.ok.on
  obtain ⟨z, mz, rfl⟩ := mem_map.1 (((G.blk b c (suffix_refl _)).2.2 _ rfl).symm ▸ tb)
  refine ⟨nd, _, e, tb, ti, ?_⟩
  rw [ti, ← chOf_len (S := S) c]
  refine s (pakV S.o k.au k.vr y.j, y.nt) p ?_ au (append_subset.2 ⟨kc _ tb _ (mem_flatMap.2 ⟨a, ma, mem_flatMap.2 ⟨u, mu, mem_map_of_mem my⟩⟩), pc⟩) _ _ (suffix_refl _) z mz g mg
    (any_eq_true.2 ⟨_, mem_range.2 (Nat.lt_succ_self _), by simp [HN.nf, h]⟩)
  obtain m | m := mem_append.1 (mem_filter.1 (ded_sub my)).1
  · obtain ⟨_, -, m⟩ := mem_flatMap.1 m
    have := beq_iff_eq.1 (Bool.and_eq_true_iff.1 (mem_filter.1 m).2).1; rw [← G.par] at this; exact this
  · obtain ⟨_, -, m⟩ := mem_filterMap.1 m; obtain ⟨_, n, rfl⟩ := Option.map_eq_some_iff.1 m
    cases (Option.filter_eq_some_iff.1 (Option.filter_eq_some_iff.1 (Option.filter_eq_some_iff.1 n).1).1).1; rfl
variable (S sp) in
/-- a setup: v n = the dials of height n -/
structure QuadSetup (net : UInt64) (chid pk : W4) (Kp : List U → W4) (v : Nat → Dial) : Prop where
  (o : S.o = opsQuadK net chid pk Kp) (h : S.Hs = (v 0).h S.b0.par) (k : DialOk S.b0.par v)
  row : ∀ n, let b := br S n; b.par = upP S.b0.par (v n).par ∧ hs S n = upH S.Hs ((v n).h b.par) ∧ b.r < 2 ^ 32 ∧ b.d = S.b0.d ∧ AuOk S b (sp n)
def QuadSetup.fam {net chid pk Kp v} (x : QuadSetup S sp net chid pk Kp v) : Fam S.o S.b0.par S.Hs := x.o ▸ x.h ▸ famQ net chid pk Kp S.b0.d x.k
theorem QuadSetup.tie {net chid pk Kp v} (x : QuadSetup S sp net chid pk Kp v) : Tie S x.fam sp := by
  obtain ⟨_, o, _, _, _, Hs⟩ := S; obtain ⟨e1, e2, k, r⟩ := x; dsimp only at e1 e2; subst e1 e2
  have ev := fun n => (r n).2.1.trans (congrArg (upH _ <| (v n).h ·) (r n).1)
  exact ⟨k.base.1, opsQuad_num net chid pk Kp, fun n => (r n).1, ev,
    fun n => have ⟨a, _, b, d, e⟩ := r n; ⟨b, rel_of a (ev n) d b e⟩, scQuad k, fun _ _ => filesQuad k,
    fun n hr x ps rs => rows_wf (P := upP _ (v n).par) (d := (v n).d) (m := (v n).m) (hr := hr) (x := x) (ps := ps) (rs := rs) (k.each n).1⟩
/-- the clause on hs for evidence in the form of the program on the net (Dial.sel), on started rows -/
theorem hs_re {n G} (e : (S.ev (row S n)).1 = G ∨ (S.ev (row S n)).1 = S.Hs.re G) (s : G.start = S.Hs.start) : hs S n = upH S.Hs G := by
  unfold hs upH; rcases e with e | e <;> simp only [e, s]
#print axioms QuadSetup.tie
#print axioms ground
#print axioms oks
#print axioms forms
#print axioms node_pool
#print axioms gd_of
end LedgerRules.HushGames.OnceLinks
