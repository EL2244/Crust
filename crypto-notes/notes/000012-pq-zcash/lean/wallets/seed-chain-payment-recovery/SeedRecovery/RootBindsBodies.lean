import SeedRecovery.FloorRowTree
import TxidTree.HeaderBinding
/-! A root fixes all bodies below it on the ledger with the txid tree (validity is not read); the pin test as the node's executable test. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe.SeedWalletLaws
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.SeedWallet List Fam
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {D : List (Call W)}
theorem flat_getD {α β} {f : α → List β} {d} (z : f d = []) : ∀ {xs ys : List α}, (∀ i, f (xs.getD i d) = f (ys.getD i d)) → xs.flatMap f = ys.flatMap f
  | [], [], _ => rfl
  | [], y :: ys, h => by rw [flatMap_cons, ← flat_getD z (xs := []) (ys := ys) fun i => h (i + 1), show f y = [] from (h 0).symm.trans z]; rfl
  | x :: xs, [], h => by rw [flatMap_cons, flat_getD z (xs := xs) (ys := []) fun i => h (i + 1), show f x = [] from (h 0).trans z]; rfl
  | x :: xs, y :: ys, h => by rw [flatMap_cons, flatMap_cons, flat_getD z (xs := xs) (ys := ys) fun i => h (i + 1), show f x = f y from h 0]
theorem getD_or {α} (l : List α) (i d) : l.getD i d = d ∨ l.getD i d ∈ l := by
  rw [getD_eq_getElem?_getD]; cases e : l[i]? with | none => exact .inl rfl | some a => exact .inr (mem_of_getElem? e)
theorem same_at (c : Cx o P D) {α k} {g : α → W} {d} (z : g d = zero o) {xs ys : List α} (a : TxidNoteTree.rc o k (xs.map g) ⊆ D) (b : TxidNoteTree.rc o k (ys.map g) ⊆ D) (l : xs.length ≤ 2 ^ k)
    (m : ys.length ≤ 2 ^ k) (e : root o DomainTagNumber.nd k (xs.map g) = root o DomainTagNumber.nd k (ys.map g)) (i) : g (xs.getD i d) = g (ys.getD i d) := by
  by_cases h : i < 2 ^ k
  · have := c.nc.same k ((treeC_rootIn _ _ _ (by simpa)).trans a) ((treeC_rootIn _ _ _ (by simpa)).trans b) ((root_eq ..).symm.trans (e.trans (root_eq ..))) i h
    simpa only [← z, getD_eq_getElem?_getD, getElem?_map, Option.getD_map] using this
  · simp only [getD_eq_getElem?_getD, getElem?_eq_none (show xs.length ≤ i by omega), getElem?_eq_none (show ys.length ≤ i by omega)]
variable (o P D) in
/-- parsed blocks on the txid tree, with the calls of their tree -/
structure Tree (dB : Nat) (bs : List (List (TxidNoteTree.Mem W))) : Prop where
  calls : TxidNoteTree.nodeCalls o P dB P.dH bs ⊆ D
  len : bs.length ≤ 2 ^ P.dH
  blk : ∀ l ∈ bs, l.length ≤ 2 ^ dB ∧ ∀ y ∈ l, ∀ b ∈ y.bodies, mC o b.toHd ⊆ D ∧ b.short = true ∧ b.pairs.length = b.n.toNat
/-- equal roots: equal bodies, in order, block by block (an absent block reads as empty) -/
theorem rtT_bind (c : Cx o P D) {dB bs bs'} (a : Tree o P D dB bs) (b : Tree o P D dB bs') (e : TxidNoteTree.rtB o P dB P.dH bs = TxidNoteTree.rtB o P dB P.dH bs') (i) :
    (bs.getD i []).flatMap (·.bodies) = (bs'.getD i []).flatMap (·.bodies) := by
  have f : ∀ {bs}, Tree o P D dB bs → let l := bs.getD i []; TxidNoteTree.rc o dB (l.map (TxidNoteTree.Mem.word o P)) ⊆ D ∧ l.length ≤ 2 ^ dB ∧ ∀ j, let y := l.getD j (.stamp [])
      y.calls o P ⊆ D ∧ ∀ b ∈ y.bodies, mC o b.toHd ⊆ D ∧ b.short = true ∧ b.pairs.length = b.n.toNat := fun {bs} a => by
    have nil : (TxidNoteTree.Mem.stamp []).calls o P ⊆ D ∧ ∀ b ∈ (TxidNoteTree.Mem.stamp ([] : List (Body W))).bodies, mC o b.toHd ⊆ D ∧ b.short = true ∧ b.pairs.length = b.n.toNat :=
      ⟨by simp [TxidNoteTree.Mem.calls, TxidNoteTree.tc, TxidNoteTree.Mem.ids, TxidNoteTree.Mem.low, rootIn], nofun⟩
    rcases getD_or bs i [] with g | g
    · rw [g]; exact ⟨by cases dB <;> simp [TxidNoteTree.rc, rootIn], Nat.zero_le _, fun _ => nil⟩
    · have k := append_subset.1 (show TxidNoteTree.blkCalls o P dB _ ⊆ D from fun _ m => a.calls (mem_append_right _ (mem_flatMap.2 ⟨_, g, m⟩)))
      refine ⟨k.1, (a.blk _ g).1, fun j => ?_⟩
      rcases getD_or (bs.getD i []) j (.stamp []) with h | h
      · rw [h]; exact nil
      · exact ⟨fun _ m => k.2 (mem_flatMap.2 ⟨_, h, m⟩), (a.blk _ g).2 _ h⟩
  have e1 := same_at c (d := []) (by cases dB <;> rfl) (append_subset.1 a.calls).1 (append_subset.1 b.calls).1 a.len b.len e i
  obtain ⟨a1, a2, a3⟩ := f a; obtain ⟨b1, b2, b3⟩ := f b
  refine flat_getD (d := .stamp []) rfl fun j => ?_
  have e2 := TxidNoteTree.ids_inj c.nc (a3 j).1 (b3 j).1 (same_at c (d := .stamp []) rfl a1 b1 a2 b2 e1 j)
  have x := a3 j; have y := b3 j
  have mix : ∀ {l cs}, (TxidNoteTree.Mem.stamp l).calls o P ⊆ D → (TxidNoteTree.Mem.mints cs).calls o P ⊆ D → (TxidNoteTree.Mem.stamp l).ids o P = (TxidNoteTree.Mem.mints cs).ids o P → l = [] := fun x y e =>
    eq_nil_iff_forall_not_mem.2 fun b m => by
      obtain ⟨u, mu, q⟩ := mem_map.1 (show TxidNoteTree.wid o P b ∈ (TxidNoteTree.Mem.mints _).ids o P by rw [← e]; exact mem_map_of_mem m)
      exact absurd (c.nc.args (y (mem_append_right _ (mem_map_of_mem mu))) (TxidNoteTree.body_c x m).1 q).1 (by decide)
  generalize (bs.getD i []).getD j (.stamp []) = u at *; generalize (bs'.getD i []).getD j (.stamp []) = v at *
  cases u <;> cases v
  · exact minj (fun b m b' m' g => wid_bind (φ := fun h _ => h.n.toNat) c x.1 y.1 m m' (x.2 b m) (y.2 b' m') g) e2
  · exact mix x.1 y.1 e2
  · exact (mix y.1 x.1 e2.symm).symm
  · rfl
theorem blocks_T (ch : List (TB W)) : (bsOf o ch).map (·.flatMap (·.bodies)) = blocks ch := by
  simp only [bsOf, blocks, map_map]; congr 1; funext l; simp only [Function.comp, mems]; split
  · next e => simp only [Bool.and_eq_true, List.isEmpty_iff] at e; rw [e.1]; rfl
  · simp only [flatMap_cons, TxidNoteTree.Mem.bodies, nil_append, flatMap_map, map_flatten]; rfl
theorem zip_getD {α β} {f : List α × Nat → List β} (z : ∀ n, f ([], n) = []) : ∀ {xs ys : List (List α)} (n), (∀ i, xs.getD i [] = ys.getD i []) →
    (xs.zipIdx n).flatMap f = (ys.zipIdx n).flatMap f
  | [], [], _, _ => rfl
  | [], y :: ys, n, h => by rw [zipIdx_cons, flatMap_cons, ← zip_getD z (xs := []) (ys := ys) _ fun i => h (i + 1), show y = [] from (h 0).symm, z]; rfl
  | x :: xs, [], n, h => by rw [zipIdx_cons, flatMap_cons, zip_getD z (xs := xs) (ys := []) _ fun i => h (i + 1), show x = [] from h 0, z]; rfl
  | x :: xs, y :: ys, n, h => by rw [zipIdx_cons, zipIdx_cons, flatMap_cons, flatMap_cons, zip_getD z (xs := xs) (ys := ys) _ fun i => h (i + 1), show x = y from h 0]
/-- so the root fixes every account's Rec: the view ch'[..b] of a full reader is true on any chain ch whose rtT at h equals rtT of ch' at b, empty last blocks included -/
theorem rec_bind (c : Cx o P D) {dB h b Hs au vr} {X : Ver W} {ch ch' : List (TB W)} (x : Tree o P D dB ((bsOf o ch).take h)) (y : Tree o P D dB ((bsOf o ch').take b))
    (e : rtT o P dB (bsOf o ch) h = rtT o P dB (bsOf o ch') b) : X.Rec o P Hs au vr ((blocks ch).take h) = X.Rec o P Hs au vr ((blocks ch').take b) := by
  unfold Ver.Rec Ver.rows
  rw [zip_getD (fun _ => rfl) 0 fun i => ?_]
  have := rtT_bind c x y e i
  rw [← blocks_T (o := o), ← blocks_T (o := o), ← map_take, ← map_take]
  simp only [getD_eq_getElem?_getD, getElem?_map] at this ⊢
  revert this; cases ((bsOf o ch).take h)[i]? <;> cases ((bsOf o ch').take b)[i]? <;> exact id
theorem caps_F {Hs} {F : Fam o P Hs} {dB j2 ch as s} (h : ChainF F dB j2 ch as s) : ∀ l ∈ bsOf o ch, l.length ≤ 2 ^ dB := by
  induction h with
  | nil => nofun
  | @cons ch as s l s' c a ih =>
    have u : Spec o (F.at' ch.length) (upH Hs (F.h ch.length)) (viewsT o P dB ch) as s := c.spec.up (F.at' ch.length) (upH Hs (F.h ch.length))
    have r := ((applyT_iff (F.ok _) (F.N _).toSound u).1 a).1
    simp only [caps, Bool.and_eq_true, decide_eq_true_eq] at r
    simp only [bsOf, reverse_cons, map_append, forall_mem_append, map_cons, map_nil, mem_singleton, forall_eq]
    exact ⟨ih, by unfold mems; split <;> simp; omega⟩
/-- every prefix of a valid chain is such a tree -/
theorem tree_T {Hs} {F : Fam o P Hs} {Sg dB bs vs Z M} (H : OkT F Sg D false dB bs vs Z M) (cap : ∀ l ∈ bs, l.length ≤ 2 ^ dB) (n) : Tree o P D dB (bs.take n) :=
  ⟨H.node n, Nat.le_trans (length_take_le' ..) H.len, fun l m => ⟨cap l (mem_of_mem_take m), fun y my b mb => by
    obtain ⟨t, e⟩ := getElem?_of_mem (mem_of_mem_take m); have := H.mem t l e y my
    cases y with
    | mints => cases mb
    | stamp => obtain ⟨z, mz, _, rfl⟩ := this b mb; have h := (H.body z mz).1; exact ⟨mC_sub h.hd, h.short, h.count.2.2.1⟩⟩⟩
variable (o P) in
/-- the node's test at height t: lane digest l and flags f come with the bundle, the anchor from its own list -/
def pinOk (back : W → Option Nat) (as : List (Anc W)) (t : Nat) (b : Body W) (l f : W) : Bool := (back f).any fun k =>
  k ≤ b.till.toNat && b.till.toNat - k ≤ t && as[b.till.toNat - k]?.any fun a => b.lane == pinW o l f (a.word o P)
theorem pin_node {Hs} {F : Fam o P Hs} {u ix ln bk ch back l f} {z : WB W} (n : NodeIX F D u ix ln bk ch)
    (h : pinOk o P back (archS o P Hs F.sch (mbX o (exX o F.at' u ix ln bk) ch)).ancs z.t z.b l f = true)
    (k : ∀ a ∈ (archS o P Hs F.sch (mbX o (exX o F.at' u ix ln bk) ch)).ancs, z.b.lane = pinW o l f (a.word o P) → (tpin, [l, f, a.word o P]) ∈ D) :
    Pin o P D back (lvX F u ix ln bk ch) z := by
  simp only [pinOk, Option.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨j, bj, ⟨l1, l2⟩, a, ea, e⟩ := h; obtain ⟨s, g⟩ := n.node
  have rt : a.rt = rtOf o P (lvX F u ix ln bk ch) (z.b.till.toNat - j) := by
    rw [((g.spec F.sch_ok P Hs).anc.opn _ a ea).2.1, root_eq]
    simp only [rtOf, rt2, AppendTrees.root2, viewsM, lvX, leavesM, map_take, map_map]; congr 3; funext b; exact root_eq ..
  refine .inr (.inr ⟨(l, f, .ofNat (P.x a.n), a.hr, a.sp), j, bj, l1, l2, rt ▸ e, rt ▸ cons_subset.2 ⟨k a (mem_of_getElem? ea) e, cons_subset.2 ⟨n.calls ?_, nil_subset _⟩⟩⟩)
  simp only [clearX, mem_append]; exact .inl (.inl (.inl (.inl (.inl (mem_flatMap.2 ⟨a, mem_of_getElem? ea, .head _⟩)))))
end LedgerRules.Safe.SeedWalletLaws
#print axioms LedgerRules.Safe.SeedWalletLaws.rec_bind
#print axioms LedgerRules.Safe.SeedWalletLaws.pin_node
