import SignedFloor.FloorSafety
/-! A reader that holds only X and paths (no list of blocks, no header): length, words at places, 'off'; and the PLACE test. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List Fam
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {D : List (Call W)} {t : Nat}
local notation "RT" => AppendTrees.root (nd o t) (zero o)
local notation "CL" => AppendTrees.climb (nd o t)
theorem NC.left (nc : NC o.H (zero o) D) (p : List (Bool × W)) : ∀ {x xs ys}, climbC o t x p ⊆ D → treeC o (zero o) t p.length xs ⊆ D → CL x p = RT p.length xs →
    (0 < p.length → 2 * (AppendTrees.idx p / 2) < xs.length) ∧ ((∀ j < AppendTrees.idx p, ys.getD j (zero o) = xs.getD j (zero o)) → ys.length ≤ AppendTrees.idx p + 1 → (0 < p.length → 2 * (AppendTrees.idx p / 2) < ys.length) →
      CL (ys.getD (AppendTrees.idx p) (zero o)) (lft o p) = RT p.length ys) := by
  induction p with
  | nil => exact fun _ _ _ => ⟨nofun, fun _ _ _ => (AppendTrees.root_zero ..).symm⟩
  | cons s p ih =>
    intro x xs ys c1 t1 a; obtain ⟨f, s⟩ := s
    simp only [climbC, treeC, ndC, length_cons, AppendTrees.tcalls, AppendTrees.calls, map_cons, map_append, cons_subset, append_subset, AppendTrees.root_up] at c1 t1 a ⊢
    have u := nc.climb c1.2 t1.2 rfl a
    cases f <;> obtain ⟨u0, u1, u2⟩ := nc.opn t1.1 c1.1 u <;> simp only [AppendTrees.idx, Bool.toNat_false, Bool.toNat_true, Nat.zero_add, Nat.add_comm 1] <;>
      refine ⟨fun _ => by omega, fun e l m => ?_⟩ <;> have m := m (by omega) <;>
      rw [← (ih c1.2 t1.2 a).2 (fun j lj => by rw [AppendTrees.up_getD _ _ _ _ (by omega), AppendTrees.up_getD _ _ _ _ (by omega), e _ (by omega), e _ (by omega)]) (by simp; omega) (fun _ => by simp; omega),
        AppendTrees.up_getD _ _ _ _ (by omega)]
    · rw [getD_out (i := _ + 1) l]; rfl
    · rw [e (2 * _) (by omega), ← u1]; rfl
/-- the left climb of a path to a true root is the root of a true prefix -/
theorem NC.pre (nc : NC o.H (zero o) D) {p : List (Bool × W)} {x} (c1 : climbC o t x p ⊆ D) (g) : ∀ {xs}, treeC o (zero o) t (p.length + g) xs ⊆ D → CL x p = RT (p.length + g) xs →
    CL x (lft o p) = RT (p.length + g) (xs.take ((AppendTrees.idx p + 1) * 2 ^ g)) := by
  induction g with
  | zero =>
    intro xs t1 a; have e : ∀ j < AppendTrees.idx p + 1, (xs.take (AppendTrees.idx p + 1)).getD j (zero o) = xs.getD j (zero o) := fun j l => by simp [l]
    obtain ⟨u, v⟩ := nc.left p (ys := xs.take (AppendTrees.idx p + 1)) c1 t1 a
    rw [Nat.pow_zero, Nat.mul_one, nc.climb c1 t1 rfl a, ← e _ (by omega)]
    exact v (fun j l => e j (by omega)) (by simp; omega) fun l => by have := u l; simp; omega
  | succ g ih =>
    intro xs t1 a; simp only [← Nat.add_assoc, treeC, ndC, AppendTrees.tcalls, map_append, append_subset, AppendTrees.root_up] at t1 a ⊢
    rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 2, AppendTrees.up_take]; exact ih t1.2 a
variable (o P) in
/-- the reader's test of (X, h): y climbs to X, at place h - 1, right siblings 0, h odd or y not 0 -/
def tst (X : W) (h : Nat) (y : W) (q : List (Bool × W)) : Bool := q.length == P.dH && [(22, AppendTrees.climb (nd o DomainTagNumber.nd) y q == X), (23, AppendTrees.idx q + 1 == h), (24, lft o q == q),
  (25, h % 2 == 1 || y != zero o)].all fun c => P.off (.slot c.1) || c.2
variable (o P D) in
/-- a planned header, one of whose cells has its rho on the floor X, tested at h -/
def Floored (hd : Hd W) (X : W) (h : Nat) : Prop := (mC o hd ⊆ D ∧ hd.short = true) ∧ ∃ (k : Nat) (l : Lk W), ∃ s g y q, hd.As[k]? = some (l.cell (val o) P) ∧ linkC o P l ⊆ D ∧
  (DomainTagNumber.fl, [s, X]) ∈ D ∧ (DomainTagNumber.r, [o.H DomainTagNumber.fl [s, X], g]) ∈ D ∧ l.rho = o.H DomainTagNumber.r [o.H DomainTagNumber.fl [s, X], g] ∧ tst o P X h y q = true ∧ climbC o DomainTagNumber.nd y q ⊆ D
variable {Hs : Hist} {F : Fam o P Hs} {Sg lv vs} {Z : List (WB W)} {M g z hd X h} (c : Cx o P D) (H : F.Ok Sg D lv vs Z M)
include c H
/-- LENGTH. X is any word. A mined body with the plan's txid lies at height >= h, and X is the root of the chain's first h blocks. -/
theorem Fam.Ok.read_len (mz : z ∈ Z) (f : Flr o (F.at' z.t) D g z) (p : Floored o P D hd X h) (id : hd.m o P = z.b.m o P) : h ≤ z.t ∧ h ≤ lv.length ∧ X = rt2 o P (lv.take h) := by
  obtain ⟨m, k, l, s, w, y, q, la, lc, c1, c2, e, ts, cq⟩ := p; obtain ⟨b, an⟩ := H.body z mz; obtain ⟨a, d⟩ := rho_plan (cx c _) b m id la lc
  obtain ⟨j, lj, cl, k1, k2⟩ := b.clears (cx c _) a; obtain ⟨r, ln, ok, k3⟩ := f j lj; obtain ⟨n, nt, _, _, rt, _⟩ := an j lj
  simp only [Par.ok, flr, (cx (F := F) c z.t).ok.on, cl, all_cons, all_nil, Chk.ok, vand, Bool.false_or, Bool.not_true, Bool.true_and, Bool.and_true, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, climb_val] at ok
  simp only [tst, c.ok.on, all_cons, all_nil, Bool.false_or, Bool.and_true, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne] at ts
  simp only [flrC, cons_subset, append_subset] at k3
  obtain ⟨lq, q1, rfl, q3, q4⟩ := ts; replace ln : r.p.length + g = P.dH := ln
  obtain ⟨i, li, ei⟩ : ∃ i ≤ z.t, X = rt2 o P (lv.take i) := by
    rw [← (c.two k3.1 c1 (ok.1.symm.trans (c.two k1 c2 (k2.symm.trans (d.trans e))).1)).2, FRow.X, vsel]; split
    · next on =>
      refine ⟨min ((AppendTrees.idx r.p + 1) * 2 ^ g) n, by omega, ?_⟩
      rw [climb_val, rt2, AppendTrees.root2, ← take_take, map_take, ← ln]
      exact c.nc.pre k3.2.1 g (ln ▸ (append_subset.1 (H.tree n)).2) (ln ▸ (ok.2.resolve_left (by simp [on])).symm.trans rt)
    · exact ⟨0, by omega, (AppendTrees.root_nil ..).symm⟩
  have t1 := lq ▸ (append_subset.1 (H.tree i)).2; have a1 := q1.trans ei; rw [rt2, AppendTrees.root2, ← lq] at a1
  have u := (c.nc.left q (ys := []) cq t1 a1).1 (by have := c.ok.d; have := c.ok.lg; omega); simp only [length_map, length_take] at u
  have v : AppendTrees.idx q < min i lv.length := q4.elim (by omega) fun nz => Nat.lt_of_not_le fun l => nz ((c.nc.climb cq t1 rfl a1).trans (getD_out (by simpa)))
  refine ⟨by omega, by omega, ?_⟩
  have := c.nc.pre cq 0 t1 a1; rw [q3, q1, ← map_take, take_take, Nat.pow_zero, Nat.mul_one, Nat.min_eq_left (by omega), Nat.add_zero, lq] at this; exact this
/-- PLACES. Under such an X a path names the root of block j (0: empty), a longer one the word at place i of it (0: absent), and the left climb at j is the root of j + 1 blocks. -/
theorem Fam.Ok.read_at (e : X = rt2 o P (lv.take h)) {r u} (cu : climbC o DomainTagNumber.nd r u ⊆ D) (lu : u.length = P.dH) (a : AppendTrees.climb (nd o DomainTagNumber.nd) r u = X) (j : AppendTrees.idx u < h) :
    r = AppendTrees.root (nd o DomainTagNumber.nd) (zero o) P.dI (lv.getD (AppendTrees.idx u) []) ∧ AppendTrees.climb (nd o DomainTagNumber.nd) r (lft o u) = rt2 o P (lv.take (AppendTrees.idx u + 1)) ∧
    ∀ w v, climbC o DomainTagNumber.nd w v ⊆ D → v.length = P.dI → AppendTrees.climb (nd o DomainTagNumber.nd) w v = r → w = (lv.getD (AppendTrees.idx u) []).getD (AppendTrees.idx v) (zero o) := by
  obtain ⟨t0, t1⟩ := append_subset.1 (H.tree h); have a1 := a.trans e
  have b := c.nc.climb cu t1 lu a1; have d := c.nc.pre cu 0 (lu ▸ t1) (lu ▸ a1)
  rw [← map_take, take_take, Nat.pow_zero, Nat.mul_one, Nat.min_eq_left j, Nat.add_zero, lu] at d
  simp only [getD_eq_getElem?_getD (l := lv), getD_eq_getElem?_getD (l := map _ _), getElem?_map, getElem?_take, j, ite_true] at b ⊢
  cases k : lv[AppendTrees.idx u]? with
  | none => rw [k] at b; have b := b.trans (AppendTrees.root_nil (nd o DomainTagNumber.nd) _ P.dI).symm; exact ⟨b, d, fun w v cv l s => c.nc.climb cv (by simp [treeC, ndC, tcalls_nil]) l (s.trans b)⟩
  | some y => rw [k] at b; exact ⟨b, d, fun w v cv l s => c.nc.climb cv (fun _ m => t0 (mem_flatMap.2 ⟨y, mem_of_getElem? (i := AppendTrees.idx u) (by simp [j, k]), m⟩)) l (s.trans b)⟩
/-- BELOW. A word other than 0 that climbs to such an X lies below h, which is the premise j of read_at. -/
theorem Fam.Ok.read_lt (e : X = rt2 o P (lv.take h)) {r u} (cu : climbC o DomainTagNumber.nd r u ⊆ D) (lu : u.length = P.dH) (a : AppendTrees.climb (nd o DomainTagNumber.nd) r u = X) (n : r ≠ zero o) :
    AppendTrees.idx u < h := Nat.lt_of_not_le fun q => n <| by
  rw [c.nc.climb cu (append_subset.1 (H.tree h)).2 lu (a.trans e), getD_out (by rw [length_map, length_take]; omega)]
/-- a whole block b read under X: presence and absence carry over -/
theorem Fam.Ok.read_blk (e : X = rt2 o P (lv.take h)) {b u} (cb : treeC o (zero o) DomainTagNumber.nd P.dI b ⊆ D) (cu : climbC o DomainTagNumber.nd (AppendTrees.root (nd o DomainTagNumber.nd) (zero o) P.dI b) u ⊆ D) (lu : u.length = P.dH)
    (a : AppendTrees.climb (nd o DomainTagNumber.nd) (AppendTrees.root (nd o DomainTagNumber.nd) (zero o) P.dI b) u = X) (j : AppendTrees.idx u < h) : ∀ i < 2 ^ P.dI, b.getD i (zero o) = (lv.getD (AppendTrees.idx u) []).getD i (zero o) := by
  refine c.nc.same _ cb ?_ (H.read_at c e cu lu a j).1
  rw [getD_eq_getElem?_getD]; cases k : lv[AppendTrees.idx u]? with
  | none => simp [treeC, ndC, tcalls_nil]
  | some y => exact fun _ m => (append_subset.1 (H.tree h)).1 (mem_flatMap.2 ⟨y, mem_of_getElem? (i := AppendTrees.idx u) (by simp [j, k]), m⟩)
omit H in
/-- PLACE. z is mined; its action at s spends a. lay: a block lists the leaves of its bodies in order, then mints. If ANY nullifier of a's key is the leaf at
    place i of block j, that block is z's and z's leaves start at i - s. So a wrong word at i - s + u excludes every body with that spend at s and that cm at u. -/
theorem Fam.Ok.place {A B} (H : F.Ok Sg D lv vs (A ++ z :: B) M) {j i s : Nat} {ms a x} (lay : lv[j]? = some (((A ++ z :: B).filter (·.t == j)).flatMap (·.b.leaves) ++ ms))
    (mt : ∀ y ∈ ms, Tag o D DomainTagNumber.cm y) (ma : a ∈ F.sps z) (es : z.b.pairs[s]? = some a.g) (q : (F.N 0).nfC (a.mkk o P) x ⊆ D) (e : (lv.getD j [])[i]? = some (Hs.Nf (val o) (a.mkk o P) x)) :
    z.t = j ∧ s ≤ i ∧ ∀ u y, z.b.leaves[u]? = some y → (lv.getD j [])[i - s + u]? = some y := by
  generalize ey : Hs.Nf (val o) (a.mkk o P) x = y at e; obtain ⟨hz, az⟩ := H.body z (by simp)
  have nc : ¬ Tag o D DomainTagNumber.cm y := fun g => absurd (nf_t c q ey.symm g) (by decide)
  obtain ⟨_, _, pa⟩ := hz.ap (mem_filter.1 ma).1; have mk := pa.mkT (cx c _) (mem_filter.1 ma).2
  have f : ∀ w ∈ A ++ z :: B, y ∈ w.b.leaves → ∃ b ∈ F.sps w, b.g.1 = y ∧ b.cm o P = a.cm o P := fun w mw m => by
    obtain ⟨hw, aw⟩ := H.body w mw
    obtain ⟨g, mg, eg⟩ := mem_map.1 ((mem_append.1 m).resolve_right fun k => nc ⟨_, (hw.chg (cx c _)).2.1, (mem_singleton.1 k).trans (hw.chg (cx c _)).1⟩)
    obtain ⟨b, mb, rfl⟩ := hw.pair (cx c _) mg
    rcases hw.word (cx c _) mb (.inl eg.symm) with ⟨k, _, _, r, d⟩ | ⟨_, ⟨_, k⟩ | ⟨_, k⟩⟩ | ⟨_, k⟩
    · have := congrArg (Note.cm o) (H.same_note c hw aw hz az k ma (.inr (nf_eq c r q (d.symm.trans ey.symm))))
      exact ⟨b, k, eg, by rwa [note_cm (mem_filter.1 k).2, note_cm (mem_filter.1 ma).2] at this⟩
    · exact (nc k).elim
    · exact absurd (nf_t c q ey.symm k) (by decide)
    · exact (nf_v c mk q ey.symm k).elim
  have os := (H.ledger c).oneSpend; simp only [flatMap_append, flatMap_cons, map_append, nodup_append, mem_append, mem_map, mem_flatMap] at os
  have nA : y ∉ (A.filter (·.t == j)).flatMap (·.b.leaves) := fun m => let ⟨w, mw, m⟩ := mem_flatMap.1 m; let ⟨b, k, _, d⟩ := f w (mem_append_left _ (mem_filter.1 mw).1) m
    os.2.2 _ ⟨b, ⟨w, (mem_filter.1 mw).1, k⟩, rfl⟩ _ (.inl ⟨a, ma, rfl⟩) d
  have nB : y ∉ (B.filter (·.t == j)).flatMap (·.b.leaves) ++ ms := fun m => (mem_append.1 m).elim (fun m => let ⟨w, mw, m⟩ := mem_flatMap.1 m
    let ⟨b, k, _, d⟩ := f w (mem_append_right _ (.tail _ (mem_filter.1 mw).1)) m; os.2.1.2.2 _ ⟨a, ma, rfl⟩ _ ⟨b, ⟨w, (mem_filter.1 mw).1, k⟩, rfl⟩ d.symm) fun m => nc (mt y m)
  simp only [getD_eq_getElem?_getD, lay, Option.getD_some, filter_append, filter_cons, flatMap_append, append_assoc] at e ⊢
  generalize flatMap _ (filter _ A) = L at *
  have zt : z.t = j := Classical.byContradiction fun n => by simp only [beq_iff_eq, n, ite_false] at e; exact (mem_append.1 (mem_of_getElem? e)).elim nA nB
  simp only [zt, beq_self_eq_true, ite_true, flatMap_cons, append_assoc] at e ⊢
  have l1 : L.length ≤ i := Nat.le_of_not_lt fun l => nA (mem_of_getElem? (getElem?_append_left l ▸ e))
  rw [getElem?_append_right l1] at e
  have l2 : i - L.length < z.b.leaves.length := Nat.lt_of_not_le fun l => nB (mem_of_getElem? (getElem?_append_right l ▸ e))
  rw [getElem?_append_left l2] at e
  obtain ⟨b, k, eb, d⟩ := f z (by simp) (mem_of_getElem? e); cases inj_on_of_nodup_map os.2.1.1 k ma d
  have l3 : i - L.length < (z.b.pairs.map (·.1)).length := Nat.lt_of_not_le fun l => nc (by
    rw [Body.leaves, getElem?_append_right l] at e; exact ⟨_, (hz.chg (cx c _)).2.1, (mem_singleton.1 (mem_of_getElem? e)).trans (hz.chg (cx c _)).1⟩)
  rw [Body.leaves, getElem?_append_left l3] at e
  have := (getElem?_inj l3 ((nodup_cons.1 hz.nodup).2.sublist (fst_sub _).1)).1 (e.trans (by rw [getElem?_map, es, ← eb]; rfl) : _ = (z.b.pairs.map (·.1))[s]?)
  refine ⟨trivial, by omega, fun u w h => ?_⟩
  rw [getElem?_append_right (by omega), show i - s + u - L.length = u by omega, getElem?_append_left (List.getElem?_eq_some_iff.1 h).1, h]
/-- OFF. If the left climb at h' - 1 under X is not X', no chain mines both plans. -/
theorem Fam.Ok.read_off (mz : z ∈ Z) (f : Flr o (F.at' z.t) D g z) (p : Floored o P D hd X h) (id : hd.m o P = z.b.m o P) {z' hd' X' h' r u} (mz' : z' ∈ Z) (f' : Flr o (F.at' z'.t) D g z')
    (p' : Floored o P D hd' X' h') (id' : hd'.m o P = z'.b.m o P) (cu : climbC o DomainTagNumber.nd r u ⊆ D) (lu : u.length = P.dH) (a : AppendTrees.climb (nd o DomainTagNumber.nd) r u = X) (j : AppendTrees.idx u + 1 = h') (l : h' ≤ h) :
    AppendTrees.climb (nd o DomainTagNumber.nd) r (lft o u) = X' :=
  (H.read_at c (H.read_len c mz f p id).2.2 cu lu a (by omega)).2.1.trans (j ▸ (H.read_len c mz' f' p' id').2.2.symm)
end LedgerRules.Safe
#print axioms LedgerRules.Safe.Fam.Ok.read_len
#print axioms LedgerRules.Safe.Fam.Ok.read_lt
#print axioms LedgerRules.Safe.Fam.Ok.read_at
#print axioms LedgerRules.Safe.Fam.Ok.read_off
#print axioms LedgerRules.Safe.Fam.Ok.read_blk
#print axioms LedgerRules.Safe.Fam.Ok.place
