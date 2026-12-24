import WalletProgram.LaneCoins
import WalletProgram.ProgramOnNet
/-! LawC on the recursive design: words, headers, read, kid, Thin. -/
variable [WalletNet.Prims]
namespace WalletNet.PlanLaws
open LedgerRules LedgerRules.ChainCircuits LedgerRules.HostCore LedgerRules.HushGames List
variable (cf : Conf) (X : Xt)
/-- the games' table is the dial's -/
structure Fit : Prop where
  (builtLane : cf.d.builtLane.isSome = true) (num : ChainCircuits.NumInj cf.d.o) (ok : ∀ c, (cf.d.sel c).P.Ok)
  (par : ∀ n, (OnceLinks.br (setup cf X) n).par = (cf.d.sel (cf.d.hi n)).P) (b0 : X.b0.par = (cf.d.sel false).P)
theorem ba_list (l : Bytes) : (ByteArray.mk l.toArray).toList = l := by
  have h : ∀ n i r, l.length - i = n → ByteArray.toList.loop ⟨l.toArray⟩ i r = r.reverse ++ l.drop i := fun n => by
    induction n with
    | zero => intro i r e; rw [ByteArray.toList.loop, if_neg (by show ¬i < l.length; omega), drop_eq_nil_of_le (by omega), append_nil]
    | succ n ih => intro i r e; have z : i < l.length := by omega
                   rw [ByteArray.toList.loop, if_pos (show i < (ByteArray.mk l.toArray).size from z), ih _ _ (by omega), drop_eq_getElem_cons z]; simp [ByteArray.get!, z]
  exact h _ 0 [] rfl
theorem bytes_res {P o Hs L Ln Ck s x s' r w} (h : ChainCircuits.checkBytes P o Hs L Ln Ck s x = .ok (s', r)) (p : (blkC P).parse x = some w) :
    ∃ m : List (Pack W × Bytes), w.1 = m.map (fun y => wire y.1 y.2) ∧ (m.map (·.1), w.2) = r := by
  unfold ChainCircuits.checkBytes at h; rw [p] at h; dsimp only at h; split at h; · cases h
  refine ⟨_, mapM_res ‹_›, ?_⟩; split at h; rotate_left; · cases h
  split at h; · cases h
  split at h <;> cases h; rfl
def resK (c : List OnceLinks.Blk) (b : OnceLinks.Blk) : Blk W × List Mint := ((OnceLinks.next (setup cf X) (OnceLinks.state _ c) b).map (·.2)).getD ([], [])
def nodeK : List OnceLinks.Blk → List (Blk W) | [] => [] | b :: c => addM cf.d.o (resK cf X c b).1 (resK cf X c b).2 ⟨b.2.2.toArray⟩ :: nodeK c
/-- what the node's acceptance of b on c gives -/
structure Took (c : List OnceLinks.Blk) (b : OnceLinks.Blk) : Prop where
  hd : b.1.ht = c.length ∧ b.1.par = HushGames.tipOf (N := netW cf X) c ∧ hxK (unhxK b.1) = b.1
  pool : let e := cf.d.sel (cf.d.hi c.length); checkBlock e.P e.o e.hs e.lim lane_ (fun _ _ => true) ((OnceLinks.state (setup cf X) c).1, ()) (b.1.anc, b.1.wtx) b.2.1 = .ok (((OnceLinks.state (setup cf X) (b :: c)).1, ()), resK cf X c b)
  word : (lnK cf.d).word b.2.2 = b.1.lane ∧ (TransparentLane.wireM.parse (TransparentLane.cutG b.2.2).1).isSome
  lane : TransparentLane.block cf.d.o FixedLane.cz (OnceLinks.state (setup cf X) c).2.1 c.length (TransparentLane.cutG b.2.2).1 ((resK cf X c b).1.heads cf.d.o cf.d.P) (resK cf X c b).2 = .ok (OnceLinks.state (setup cf X) (b :: c)).2.1
  nz : ∀ y ∈ (resK cf X c b).1.flatten, y.1.n ≠ 0
variable {cf X} {st : Bool} (F : Fit cf X) {U : Univ (linkK cf X st).prog}
theorem row_hi (n) : (OnceLinks.row (setup cf X) n != 0) = cf.d.hi n := by show ((cf.d.up.toList.map (·.1)).countP (· ≤ n) != 0) = cf.d.up.any (·.1 ≤ n); cases cf.d.up; rfl; simp [countP_cons]; split <;> simp_all
include F
theorem next_eq (s b) : OnceLinks.next (setup cf X) s b = let e := cf.d.sel (cf.d.hi s.1.n)
    (checkNode e.P e.o e.hs e.lim (TransparentLane.laneNet FixedLane.prim cf.d.o FixedLane.cz) (fun _ _ => true) s ((b.1.anc, b.1.wtx), b.1.lane) b.2.2 b.2.1).toOption := by
  let f (P : Par) (c : Bool) := (checkNode P cf.d.o (cf.d.sel c).hs cf.d.lim (TransparentLane.laneNet FixedLane.prim cf.d.o FixedLane.cz) (fun _ _ => true) s ((b.1.anc, b.1.wtx), b.1.lane) b.2.2 b.2.1).toOption
  show f (OnceLinks.br _ s.1.n).par (OnceLinks.row (setup cf X) s.1.n != 0) = f (cf.d.sel (cf.d.hi s.1.n)).P (cf.d.hi s.1.n); rw [F.par, row_hi]
theorem took : ∀ {c}, U.ch c → ChainS cf.d.o cf.d.P cf.d.hs (schN cf.d) ((nodeK cf X c).map (mb cf.d)) (OnceLinks.state (setup cf X) c).1 ∧ (nodeK cf X c).length = c.length ∧ ∀ b c', c = b :: c' → Took cf X c' b
  | [], _ => ⟨by show ChainS _ _ _ _ [] (genesis _ X.b0.par _); rw [F.b0]; exact .nil, rfl, nofun⟩
  | b :: c, ⟨⟨_, _, _, a⟩, u⟩ => by
    obtain ⟨i, n, -⟩ := took u; have l : (OnceLinks.state (setup cf X) c).1.n = c.length := by simpa [n] using (idx_le (fun t => F.ok _) i).1
    obtain ⟨_, g, a⟩ := Option.bind_eq_some_iff.1 a; obtain ⟨r, e, a⟩ := Option.bind_eq_some_iff.1 a; obtain ⟨w, p, -⟩ := Option.bind_eq_some_iff.1 a
    have g : (b.1.ht == c.length && b.1.par == HushGames.tipOf (N := netW cf X) c && (hxK (unhxK b.1) == b.1 && X.legal (c.map (·.1)) b.1)) = true := by rw [guard] at g; split at g; assumption; cases g
    simp only [Bool.and_eq_true, beq_iff_eq] at g
    have s : OnceLinks.state (setup cf X) (b :: c) = r.1 := by rw [OnceLinks.state, e]; rfl
    have q : resK cf X c b = r.2 := by rw [resK, e]; rfl
    rw [next_eq F] at e; have t {ε α} {u : Except ε α} {y} (h : u.toOption = some y) : u = .ok y := by cases u <;> cases h; rfl
    obtain ⟨c1, c2, c3⟩ := Safe.checkNode_iff.1 (t e); have c3 := TransparentLane.net_block c3
    obtain ⟨_, -, -, ap, -⟩ := checkBytes_sound _ _ _ _ _ ((checkBlock_ok ..).1 c1).1
    have ap : applyS cf.d.o cf.d.P cf.d.hs (schN cf.d) (OnceLinks.state (setup cf X) c).1 (r.2.1, r.2.2.map (mintCm cf.d.o)) = .ok r.1.1 := by
      simp only [applyL, bind_ok, pure, Except.pure, Except.ok.injEq] at ap; obtain ⟨_, _, _, _, _, ap, _, _, q⟩ := ap; rw [← (Prod.mk.inj q).1]; exact ap
    obtain ⟨-, ck, -⟩ := (apply_iff (F.ok _)).1 ap
    have nz : ∀ z ∈ r.2.1.flatten, z.1.n ≠ 0 := fun z u v => by have := ck z u _ mem_cons_self; simp [v] at this
    refine ⟨by rw [nodeK, map_cons, s, q, (addM_kept nz).1]; exact .cons i ap, congrArg (· + 1) n, ?_⟩
    rintro _ _ ⟨⟩; rw [l] at c1 c3
    refine ⟨⟨g.1.1, g.1.2, g.2.1⟩, by rw [s, q]; exact c1, ⟨c2, ?_⟩, by rw [s, q]; exact c3, q ▸ nz⟩
    obtain ⟨_, p, -⟩ := Option.map_eq_some_iff.1 p; rw [(Option.filter_eq_some_iff.1 p).1]; rfl
omit F
theorem blk_eq {g c b} : (readK cf X st).blk g c b = let h := unhxK b.1; let r := resK cf X c b; if st && c.length < g.born then ⟨h.id, h.anc, [], [], [], [], 0, none, [], []⟩ else
    keep (cf.for g.grp g.born) h (addM cf.d.o (r.1.map (·.map fun y => if st then (y.1, y.2.1, .z) else y)) r.2 ⟨b.2.2.toArray⟩) ⟨b.2.2.toArray⟩ c.length := by
  simp only [readK, resK]; cases OnceLinks.next _ _ b <;> rfl
theorem chOf_node {g} : ∀ c, blks ((ConsentProgram.chOf (linkK cf X false) (readK cf X false) g c).map (·.2)) = nodeK cf X c
  | [] => rfl | b :: c => by rw [ConsentProgram.chOf, map_cons, blks, map_cons, ← blks, chOf_node c, blk_eq]; simp [keep, nodeK]
theorem kept_len {g k} (c) : ((ConsentProgram.keptOf (linkK cf X st) (readK cf X st) g k c).map (·.2)).length = c.length := by
  have a : ∀ c, (ConsentProgram.chOf (linkK cf X st) (readK cf X st) g c).length = c.length := fun c => by induction c <;> simp_all [ConsentProgram.chOf]
  rw [length_map, ConsentProgram.keptOf]; split; rw [← a, ← length_map (·.1), thin_hd, length_map]; exact a c
theorem hx_eq {h h' : Hdr} (e : hxK h = hxK h') : h.id = h'.id ∧ h.anc = h'.anc := by
  simp only [hxK, OnceLinks.Hdr.mk.injEq, Array.toList_inj] at e; exact ⟨congrArg b3 (ByteArray.ext e.2.2.2.2.2.2), e.2.1⟩
variable (cf) in
/-- the calls on served bytes x and on block b do not collide, and none on b's lane bytes gives 0 -/
def Far (x : ByteArray) (b : OnceLinks.Blk) : Prop := (∀ c, ¬Clash cf.d.o (HeaderBytes.calls (cf.d.sel c).P cf.d.o (cutB x).1.toList) (HeaderBytes.calls (cf.d.sel c).P cf.d.o b.2.1)) ∧
  HeaderBytes.Apart (oL cf.d) (laneD (cutB x).2.toList) (laneD b.2.2) ∧ ∀ c ∈ laneD b.2.2, FixedLane.prim.H c.1 c.2 ≠ .z
include F
theorem law_hd {b c h} (u : U.ch (b :: c)) (e : hxK h = b.1) : hd h = ((netW cf X).id b, HushGames.tipOf (N := netW cf X) c, b.1.anc, b.1.time) := by
  rw [← ((took F u).2.2 _ _ rfl).hd.2.1]; show _ = (b3 ⟨b.1.rest.toArray⟩, _); rw [← e]; simp only [hxK, hd, Hdr.id, Array.toArray_toList]
theorem law_read {g k b c h x B} (u : U.ch (b :: c)) (far : Far cf x b) (e : hxK h = b.1)
    (r : ((linkK cf X st).fn g).read h x ((ConsentProgram.keptOf (linkK cf X st) (readK cf X st) g k c).map (·.2)) = some B) : B = (readK cf X st).blk g c b := by
  have T := (took F u).2.2 _ _ rfl; obtain ⟨i, n, -⟩ := took F u.2; have l := kept_len (cf := cf) (X := X) (st := st) (g := g) (k := k) c; have hx := hx_eq (e.trans T.hd.2.2.symm)
  have ds (w : (lnK cf.d).word (cutB x).2.toList = h.laneH) := ds_bind (d := cf.d) (a := (cutB x).2) (b := ⟨b.2.2.toArray⟩) ((ba_list b.2.2).symm ▸ T.word.2)
    (by rw [ba_list b.2.2, w, T.word.1, ← e]; rfl) ((ba_list b.2.2).symm ▸ far.2.1) ((ba_list b.2.2).symm ▸ far.2.2)
  have kp (B y n) : keep (cf.for g.grp g.born) h B y n = keep (cf.for g.grp g.born) (unhxK b.1) B y n := by simp only [keep, hx]
  have hw : (b.1.anc, b.1.wtx) = (h.anc, h.wtx) := by rw [← e]; rfl
  have pl := T.pool; rw [blk_eq, hw] at *; cases st
  · obtain ⟨y, dy, r⟩ := Option.bind_eq_some_iff.1 r; obtain ⟨z, sz, r⟩ := Option.bind_eq_some_iff.1 r; cases r
    have ey : cutB x = y := by rw [cutB, dy]; rfl
    have s : (netK cf.d).stOf (nodeK cf X c) = (OnceLinks.state (setup cf X) c).1 := by show (archM _ _).st = _; rw [archM_eq]; exact i.arch.1
    have ln : (OnceLinks.state (setup cf X) c).1.n = c.length := by simpa [n] using (idx_le (fun t => F.ok _) i).1
    erw [chOf_node, s] at sz; have sz := spv_inv (d := cf.d) sz; rw [show cutX cf.d x = cutB x by simp only [cutX, F.builtLane, ite_true, cutB]] at sz
    obtain ⟨_, q, a, rfl, -⟩ := acc_inv sz.2; rw [ln] at a; have d := ds (sz.1 F.builtLane)
    cases ((full_sound F.num (F.ok _).on (F.ok _).C.1 a pl).resolve_right (far.1 _)).2
    rw [l, ← ey, keep_eq d.2, kp]; simp [addM, d.1, Conf.for]
  · have r : readS (cf.for g.grp g.born) h x _ = some B := r
    simp only [readS, l, Option.ite_none_left_eq_some] at r; have r := r.2
    simp only [Bool.true_and, decide_eq_true_eq, ite_true]; split at r <;> rename_i z
    · erw [if_pos z]; rw [← hx.1, ← hx.2]; exact (Option.some.inj r).symm
    erw [if_neg z]; obtain ⟨y, dy, r⟩ := Option.bind_eq_some_iff.1 r; obtain ⟨dy, t⟩ := Option.filter_eq_some_iff.1 dy; obtain ⟨w, pz, rfl⟩ := Option.map_eq_some_iff.1 r; replace pz := (Option.filter_eq_some_iff.1 pz).1
    have ey : cutB x = y := by rw [cutB, dy]; rfl
    simp only [Bool.and_eq_true, beq_iff_eq] at t; subst ey
    have e1 := (HeaderBytes.rootOf_bind F.num (F.ok _).on (F.ok _).C.1 t.2 (LedgerRules.Safe.block_root pl)).resolve_right (far.1 _)
    have d := ds (by have := t.1; rwa [show (netK (cf.for g.grp g.born).d).laneW _ = if cf.d.builtLane.isSome then _ else _ from rfl, if_pos F.builtLane] at this)
    rw [e1] at pz; obtain ⟨m, hm, this⟩ := bytes_res ((checkBlock_ok ..).1 pl).1 pz
    rw [keep_eq d.2, kp, ← this, hm]; simp [addM, d.1, HeaderBytes.unw, wire, zip_map', Function.comp_def, Conf.for]
omit F
theorem law_thin (g k) : Thin (S := ((linkK cf X st).env g).sys) k (thin cf k) := let t := thin_law (cf := cf) st k; ⟨t.scan, t.hit, t.less⟩
end WalletNet.PlanLaws
#print axioms WalletNet.PlanLaws.law_read
#print axioms WalletNet.PlanLaws.law_hd
#print axioms WalletNet.PlanLaws.law_thin
