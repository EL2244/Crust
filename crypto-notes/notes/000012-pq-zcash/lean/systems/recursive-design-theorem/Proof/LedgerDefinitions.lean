import Proof.WitnessLosses
/-! Words, hashes, trees, signed data and the chain's lists: the ledger's definitions against the model's. -/
namespace ReadStatement
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.Safe.Fam CompiledCircuits CompiledCircuits.Cfg List
@[simp] theorem to_of (x) : toW (ofW x) = x := rfl
@[simp] theorem of_to (x) : ofW (toW x) = x := rfl
theorem toW_inj {x y} (h : toW x = toW y) : x = y := congrArg ofW h
@[simp] theorem map_to_of (l : List W4) : (l.map ofW).map toW = l := by simp [Function.comp_def]
@[simp] theorem map_of_to (l : List W) : (l.map toW).map ofW = l := by simp [Function.comp_def]
theorem low (r : RealEq) (u : Call) : toW (real u).1 = ByteBridge.cmp u.t u.lf (toW u.k) (toW u.p) (toW u.q) := congrArg decW ((congrArg (fun f : CompiledCircuits.Cf => (f u.t.toBitVec u.lf.toBitVec (toD u.k) (toD u.p) (toD u.q)).1) r).trans (ByteBridge.cmp_eq ..).symm)
attribute [local irreducible] real ByteBridge.cmp
theorem chunk_eq (r : RealEq) : ∀ (l : List W) f k, l ≠ [] → toW (chunk real 0 10 0 ((l.length - 1) / 2) (32 * l.length) f k (l.flatMap W.l)).2 = ByteBridge.chunk 0 10 f (toW k) (l.map toW)
  | [_], f, _, _ | [_, _], f, _, _ => by simp only [length_cons, length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, chunk, low r, Nat.add_comm (f + 0)]; rfl
  | a :: b :: d :: l, f, k, _ => by
    have := chunk_eq r (d :: l) 0 (real ⟨0, .ofNat (64 + 2 ^ 32 * (f + 0)), k, a, b⟩).1 nofun
    rw [low r] at this; simp only [length_cons] at this ⊢
    rw [show (l.length + 1 + 1 + 1 - 1) / 2 = (l.length + 1 - 1) / 2 + 1 by omega, chunk, show 32 * (l.length + 1 + 1 + 1) - 64 = 32 * (l.length + 1) by omega]; exact this
theorem hEq (r : RealEq) : HEq := fun c t l _ n => by
  have := chunk_eq r (tag c 0 t :: c.chid :: l) 1 IV nofun
  rw [hashT, ByteBridge.hash, ByteBridge.tree_short (by simp [tagBlock]; omega), H, Msg.run, show (l.length + 1) / 2 = (l.length + 1 + 1 - 1) / 2 from rfl, show 64 + 32 * l.length = 32 * (l.length + 1 + 1) by omega]; exact this
theorem wiredR (r : RealEq) : WiredR := fun c F h p k n => have on := (ok_P _ (next_el (cs := fun _ => dial c) h 0).1).on
  ⟨fun t l a b d => (opsQuad_other _ _ _ _ (by unfold ledgerTag at a; omega) _).trans (by rw [hEq r c t l b d, ← p]; rfl), rfl, rfl, k, fun x j => ⟨by simp only [H0, Dial.h, hQuad, nfOf, uN_on on]; rfl, n ▸ Subset.refl _⟩⟩
theorem timelyR : TimelyR := fun c ch s k h => by
  induction h with
  | nil => nofun
  | @cons ch _ _ b ms _ h a ih =>
    obtain ⟨_, _, g⟩ := bind_ok.1 a; obtain ⟨_, _, g⟩ := bind_ok.1 g; obtain ⟨_, g, _⟩ := bind_ok.1 g
    refine forall_mem_append.2 ⟨ih, forall_mem_map.2 fun y m => ?_⟩
    have := h.split.1.body (fam (cs := fun _ => dial c) k QuadByteHash.p12).sch_ok (b := mb _ (b, ms)) g y m; rw [length_map] at this
    have e := this.expiry; have a : ch.length ≤ (y.1.x.toNat + 2) * 2 ^ c.lgE - 1 - 0 := this.age; have : 0 < (y.1.x.toNat + 2) * 2 ^ c.lgE := by positivity
    exact ⟨fun (l : 0 < y.1.till.toNat) => e.resolve_left fun z => by simp [z] at l, by show ch.length < (y.1.x.toNat + 2) * _; omega⟩
theorem tree_ok (c t) : ∀ d l, ∀ m ∈ (tree c t d l).2, m.1 = t ∧ m.2.length = 2
  | _, [] => by cases ‹ℕ› <;> nofun
  | 0, _ :: _ => nofun
  | d + 1, _ :: _ => forall_mem_cons.2 ⟨⟨rfl, rfl⟩, forall_mem_append.2 ⟨tree_ok c t d _, tree_ok c t d _⟩⟩
theorem msgsOk : MsgsOk := fun c N ch => by
  have t : ∀ {t d l}, ledgerTag t → ∀ m ∈ (tree c t d l).2, ledgerTag m.1 ∧ m.2 ≠ [] ∧ m.2.length ≤ 8 := fun k m u => have ⟨a, b⟩ := tree_ok _ _ _ _ m u; ⟨a ▸ k, ne_nil_of_length_pos (by omega), by omega⟩
  simp only [Claims.msgs, Note.msgs, Note.nfm, Signed.msgs, Plan.msgs, Acct.msgs, least, forall_mem_append, forall_mem_flatMap, forall_mem_map, forall_mem_cons, cons_append]
  refine ⟨⟨⟨fun _ _ => by simp [ledgerTag], fun s _ => ⟨by simp [ledgerTag], ⟨fun i u => ?_, t (by decide)⟩, t (by decide)⟩⟩, fun _ _ => ⟨by simp [ledgerTag], by simp [ledgerTag], by simp [ledgerTag], fun x _ => by cases x.1 <;> simp [ledgerTag], by simp [ledgerTag]⟩⟩,
    fun _ _ => ⟨by simp [ledgerTag], by simp [ledgerTag], by simp [ledgerTag], t (by decide)⟩⟩
  have := mem_range.1 u; simp [ledgerTag]; omega
theorem pairs_cut {z : W4} : ∀ n (l : List W4), LedgerRules.AppendTrees.pairs z l = LedgerRules.AppendTrees.pairs z (l.take (2 * n)) ++ LedgerRules.AppendTrees.pairs z (l.drop (2 * n))
  | 0, _ | _ + 1, [] | _ + 1, [_] => by simp [LedgerRules.AppendTrees.pairs, Nat.mul_add]
  | n + 1, _ :: _ :: l => by simp [LedgerRules.AppendTrees.pairs, Nat.mul_add, ← pairs_cut n l]
/-- the calls of a tree, from the top -/
theorem tcalls_top {f : W4 → W4 → W4} {z} : ∀ d (l : List W4), l.length ≤ 2 ^ (d + 1) → let a := l.take (2 ^ d); let b := l.drop (2 ^ d)
    LedgerRules.AppendTrees.tcalls f z (d + 1) l ⊆ (LedgerRules.AppendTrees.root f z d a, LedgerRules.AppendTrees.root f z d b) :: LedgerRules.AppendTrees.tcalls f z d a ++ LedgerRules.AppendTrees.tcalls f z d b
  | 0, [], _ | 0, [_], _ | 0, [_, _], _ => by simp [LedgerRules.AppendTrees.tcalls, LedgerRules.AppendTrees.pairs]
  | d + 1, l, h => by
    have := tcalls_top (f := f) (z := z) d (LedgerRules.AppendTrees.up f z l) (by rw [LedgerRules.AppendTrees.up_length]; omega)
    rw [← LedgerRules.AppendTrees.up_take, ← LedgerRules.AppendTrees.up_drop, ← Nat.pow_succ'] at this; rw [LedgerRules.AppendTrees.tcalls, pairs_cut (2 ^ d), ← Nat.pow_succ']
    intro a b x m; simp only [LedgerRules.AppendTrees.root_up, LedgerRules.AppendTrees.tcalls, mem_append, mem_cons] at m ⊢
    rcases m with m | m; tauto; have := this (by simpa only [LedgerRules.AppendTrees.tcalls, mem_append] using m); simp only [mem_append, mem_cons] at this; tauto
theorem chunks_eq {α} : ∀ n (l : List α), chunks 8 n l = (range n).map fun i => (l.drop (8 * i)).take 8
  | 0, _ => rfl
  | n + 1, l => by simp [chunks, range_succ_eq_map, chunks_eq n, Nat.mul_add, Nat.add_comm]
def toHd (s : Signed) : Hd W4 := ⟨.ofNat s.n, s.As.map toW, .ofNat s.vbal, .ofNat s.branch, .ofNat s.till, (toW s.coin).toNat, toW s.lane, s.memo.map toW⟩
theorem toHd_body (t) {b : LedgerRules.ChainCircuits.Body W4} (s : b.short = true) : toHd (toBody t b).s = b.toHd := by
  simp only [Hd.short, Bool.and_eq_true, decide_eq_true_eq] at s; simp [toHd, toBody, W4.toNat_ofNat s.2, Function.comp_def]
theorem nat_inj {a b : ℕ} (x : a < 2 ^ 64) (y : b < 2 ^ 64) (e : UInt64.ofNat a = .ofNat b) : a = b := by
  have := congrArg UInt64.toNat e; simp only [UInt64.toNat_ofNat'] at this; omega
variable {c : Cfg} {o : LedgerRules.Ops W4} {P : Par} {Hs : Hist} {F : Fam o P Hs} (w : Wired c o P Hs F)
include w
namespace Wired
theorem pk (a b d e) : (LedgerRules.ChainCircuits.val o).pk a b d e = ⟨a, b, d, e⟩ := (congrFun w.num _).trans (pk_eq 0 .z ..)
theorem z : zero o = toW 0 := w.pk ..
theorem n (a) : (LedgerRules.ChainCircuits.val o).n (.ofNat a) = toW (ReadStatement.num a) := w.pk ..
theorem nat (a : ℕ) : o.num a = .ofNat a := by
  rw [w.num, numW]; simp only [W4.ofNat, W4.mk.injEq, ← UInt64.toNat_inj, UInt64.toNat_ofNat']; omega
theorem h {t} (l) (k : ledgerTag t := by decide) (a : l ≠ [] := by simp) (b : l.length ≤ 30 := by simp) : toW (ReadStatement.H c t l) = o.H t (l.map toW) := (w.H t l k a b).symm
theorem tree {t} (k : ledgerTag t) : ∀ d l, l.length ≤ 2 ^ d → toW (ReadStatement.tree c t d l).1 = root o t d (l.map toW) ∧ treeC o (zero o) t d (l.map toW) ⊆ (ReadStatement.tree c t d l).2.map toC
  | d, [], _ => by cases d <;> exact ⟨w.z.symm, by simp [treeC, tcalls_nil, ndC]⟩
  | 0, _ :: _, _ => ⟨rfl, nil_subset _⟩
  | d + 1, x :: l, n => by
    obtain ⟨a, a'⟩ := tree k d ((x :: l).take (2 ^ d)) (by simp only [length_take]; omega); obtain ⟨b, b'⟩ := tree k d ((x :: l).drop (2 ^ d)) (by simp only [length_drop]; omega)
    rw [map_take] at a a'; rw [map_drop] at b b'
    refine ⟨(w.h _ k).trans (by rw [map_cons, map_cons, a, b]; rfl), List.Subset.trans (map_subset _ (tcalls_top d _ (by rwa [length_map]))) ?_⟩
    simp only [ReadStatement.tree, map_cons, map_append, cons_append, toC, a, b, root_eq]
    exact cons_subset_cons _ (append_subset.2 ⟨subset_append_of_subset_left _ a', subset_append_of_subset_right _ b'⟩)
theorem least {t} (k : ledgerTag t) (l) : toW (ReadStatement.least c t l).1 = LedgerRules.ChainCircuits.tree o t (l.map toW) ∧ trC o t (l.map toW) ⊆ (ReadStatement.least c t l).2.map toC := by
  rw [LedgerRules.ChainCircuits.tree, trC, length_map]; exact w.tree k _ _ (by have := @Nat.lt_log2_self (2 * l.length - 1); omega)
theorem signed (on : ∀ x, P.off x = false) (s : Signed) : toW (s.m c) = (toHd s).m o P ∧ mC o (toHd s) ⊆ (s.msgs c).map toC := by
  have e : (((range ((s.memo.length + 7) / 8)).map fun i => ((22, (s.memo.drop (8 * i)).take 8) : Msg)).map fun m => ReadStatement.H c m.1 m.2).map toW = (chunks 8 ((s.memo.length + 7) / 8) (s.memo.map toW)).map (o.H DomainTagNumber.mm) := by
    simp only [chunks_eq, map_map]; exact map_congr_left fun i u => (w.h (t := 22) _ (by decide) (by have := mem_range.1 u; simp; omega) (by simp)).trans (by rw [map_take, map_drop]; rfl)
  obtain ⟨a, a'⟩ := w.least (t := 38) (by decide) (((range ((s.memo.length + 7) / 8)).map fun i => ((22, (s.memo.drop (8 * i)).take 8) : Msg)).map fun m => ReadStatement.H c m.1 m.2); obtain ⟨b, b'⟩ := w.least (t := 37) (by decide) s.As
  rw [e] at a a'
  have q : ((s.msgs c).headD default).2.map toW = (((mC o (toHd s)).headD default).2) := by
    simp only [Signed.msgs, mC, toHd, cons_append, headD_cons, map_cons, map_nil, a, b, Alg.n2, w.pk, w.nat, W4.ofNat_toNat, memoRoot, length_map]; rfl
  refine ⟨(w.h _ (by decide) (by simp [Signed.msgs]) (by simp [Signed.msgs])).trans (by rw [q]; simp only [Hd.m, u_on on, uN_on on]; rfl), cons_subset.2 ⟨congrArg (Prod.mk 21) q ▸ .head _, ?_⟩⟩
  simp only [Signed.msgs, cons_append, map_cons, map_append, toHd, length_map]
  refine subset_cons_of_subset _ (append_subset.2 ⟨append_subset.2 ⟨subset_append_of_subset_right _ b', subset_append_of_subset_left _ (subset_append_of_subset_right _ a')⟩, subset_append_of_subset_left _ (subset_append_of_subset_left _ ?_)⟩)
  simp [chunks_eq, toC, Function.comp_def]
end Wired
end ReadStatement
