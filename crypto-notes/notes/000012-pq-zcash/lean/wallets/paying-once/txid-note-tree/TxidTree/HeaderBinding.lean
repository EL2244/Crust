import TxidTree.TypedPathLinkExamples
import TxidTree.MemberBinding
/-! The header word under typed paths binds stamps, bodies, mints and digests BEFORE validity: only parsing (short; pairs counted by a function of head and fee, so with bare bundles too) and the cap on stamps are read. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.TxidNoteTree List
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (dB : Nat)
def headIn (l : TB W) (ds : List W) : List W := [(val o).n2 (.ofNat l.1.length) (.ofNat l.2.length), blkR o P dB (mems o l), tree o DomainTagNumber.wb ds]
def headC (l : TB W) (ds : List W) : List (Call W) := (DomainTagNumber.wh, headIn o P dB l ds) :: (blkCalls o P dB (mems o l) ++ tc o DomainTagNumber.wb ds ++
  l.1.flatten.flatMap (mC o ·.1.toHd) ++ l.2.map fun m => (DomainTagNumber.mt, [o.num m.1]))
/-- what the parser gives -/
def Parsed (φ : Hd W → U → Nat) (l : TB W) (ds : List W) : Prop := ds.length = l.1.length ∧ l.1.length < 2 ^ 16 ∧ l.2.length < 2 ^ 32 ∧ (∀ m ∈ l.2, m.1 < 2 ^ 256) ∧
  ∀ y ∈ l.1.flatten, y.1.short = true ∧ y.1.pairs.length = φ y.1.toHd y.1.fee
variable {o P dB} {D : List (Call W)}
theorem minj {α β} {f : α → β} : ∀ {u v : List α}, (∀ a ∈ u, ∀ b ∈ v, f a = f b → a = b) → u.map f = v.map f → u = v
  | [], [], _, _ => rfl
  | a :: u, b :: v, h, e => by rw [h a (.head _) b (.head _) (cons.inj e).1, minj (fun x m y n => h x (.tail _ m) y (.tail _ n)) (cons.inj e).2]
theorem root_bind (nc : NC o.H (zero o) D) {t d} {x y : List W} (l : x.length = y.length) (n : x.length ≤ 2 ^ d) (a : (rootIn o t d x).map (t, ·) ⊆ D) (b : (rootIn o t d y).map (t, ·) ⊆ D)
    (e : root o t d x = root o t d y) : x = y :=
  (wroot_bind o t d x y l n e).resolve_right fun ⟨_, m, _, k, q, g⟩ => q (nc.args (a (mem_map_of_mem m)) (b (mem_map_of_mem k)) g).2
theorem tree_bind (nc : NC o.H (zero o) D) {t} {x y : List W} (l : x.length = y.length) (a : tc o t x ⊆ D) (b : tc o t y ⊆ D) (e : tree o t x = tree o t y) : x = y :=
  root_bind nc l (tree_fits _) a (l ▸ b) (by unfold tree at e; rw [e, l])
theorem pads_inj : ∀ {n} {s s' : List W}, s.length = s'.length → s.length ≤ 4 * n → (chunks 4 n s).map (padSplit o) = (chunks 4 n s').map (padSplit o) → s = s'
  | 0, s, s', l, n, _ => by rw [eq_nil_of_length_eq_zero (l := s) (by omega), eq_nil_of_length_eq_zero (l := s') (by omega)]
  | k+1, s, s', l, n, e => by
    simp only [chunks, map_cons, cons.injEq, padSplit] at e
    rw [← take_append_drop 4 s, (append_inj e.1 (by simp [l])).1, pads_inj (s := s.drop 4) (s' := s'.drop 4) (by simp [l]) (by simp; omega) e.2, take_append_drop]
theorem side_bind (nc : NC o.H (zero o) D) {s s' : List W} (l : s.length = s'.length) (a : sideCalls o s ⊆ D) (b : sideCalls o s' ⊆ D) (e : side o s = side o s') : s = s' := by
  obtain ⟨a1, a2⟩ := append_subset.1 a; obtain ⟨b1, b2⟩ := append_subset.1 b
  have := minj (fun x m y n g => (nc.args (a1 (mem_map_of_mem m)) (b1 (mem_map_of_mem n)) g).2) (tree_bind nc (by simp [quads, chunks_len, l]) a2 b2 e)
  unfold quads at this; rw [← l] at this; exact pads_inj l (by omega) this
theorem wid_bind (c : Cx o P D) {φ : Hd W → U → Nat} {bs bs' b b'} (x : Mem.calls o P (.stamp bs) ⊆ D) (y : Mem.calls o P (.stamp bs') ⊆ D) (m : b ∈ bs) (m' : b' ∈ bs')
    (h : mC o b.toHd ⊆ D ∧ b.short = true ∧ b.pairs.length = φ b.toHd b.fee) (h' : mC o b'.toHd ⊆ D ∧ b'.short = true ∧ b'.pairs.length = φ b'.toHd b'.fee) (e : wid o P b = wid o P b') : b = b' := by
  obtain ⟨a0, a1, a2⟩ := body_c x m; obtain ⟨b0, b1, b2⟩ := body_c y m'
  have w := (c.nc.args a0 b0 e).2; simp only [wIn, cons.injEq] at w
  obtain ⟨w1, w2, _, w4, w5, w6, _⟩ := w
  have q := c.hd h.1 h'.1 h.2.1 h'.2.1 w4; obtain ⟨e1, e2⟩ := c.num.n2 w1
  have l : b.pairs.length = b'.pairs.length := by rw [h.2.2, h'.2.2, q, e2]
  have p : b.pairs = b'.pairs := by
    rw [← zip_unzip b.pairs, ← zip_unzip b'.pairs, unzip_fst, unzip_fst, unzip_snd, unzip_snd]
    exact congr (congrArg _ (side_bind c.nc (by simp [l]) a1 b1 w5)) (side_bind c.nc (by simp [l]) a2 b2 w6)
  cases b; cases b'; simp only at q e1 e2 p w2; rw [q, e1, e2, p, w2]
theorem head_bind (c : Cx o P D) {φ : Hd W → U → Nat} {l l' : TB W} {ds ds'} (p : Parsed φ l ds) (p' : Parsed φ l' ds') (cap : l.1.length < 2 ^ dB) (a : headC o P dB l ds ⊆ D) (a' : headC o P dB l' ds' ⊆ D)
    (e : o.H DomainTagNumber.wh (headIn o P dB l ds) = o.H DomainTagNumber.wh (headIn o P dB l' ds')) : l.1.map (·.map (·.1)) = l'.1.map (·.map (·.1)) ∧ l.2 = l'.2 ∧ ds = ds' := by
  simp only [headC, blkCalls, cons_subset, append_subset] at a a'
  obtain ⟨a0, ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩ := a; obtain ⟨b0, ⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, b5⟩ := a'
  obtain ⟨p1, p2, p3, p4, p5⟩ := p; obtain ⟨q1, q2, q3, q4, q5⟩ := p'
  have w := (c.nc.args a0 b0 e).2; simp only [headIn, cons.injEq] at w
  obtain ⟨n1, n2⟩ := c.num.n2 w.1
  have n1 := congrArg UInt64.toNat n1; have n2 := congrArg UInt64.toNat n2
  rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at n1 n2
  refine and_assoc.1 ⟨?_, tree_bind c.nc (by omega) a3 b3 w.2.2.1⟩
  have i : (l.1.isEmpty && l.2.isEmpty) = (l'.1.isEmpty && l'.2.isEmpty) := by
    rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, List.isEmpty_iff, ← length_eq_zero_iff, n1, n2]
  have r := w.2.1; unfold blkR at r; unfold mems at r a1 a2 b1 b2; rw [← i] at r b1 b2
  split at r
  · next z => have z' := i ▸ z; simp only [Bool.and_eq_true, List.isEmpty_iff] at z z'; rw [z.1, z.2, z'.1, z'.2]; exact ⟨rfl, rfl⟩
  next z =>
  rw [if_neg z] at a1 a2 b1 b2
  have := root_bind c.nc (by simp [n1]) (by simp; omega) a1 b1 r
  simp only [map_cons, cons.injEq] at this; simp only [flatMap_cons, append_subset] at a2 b2
  have st : ∀ {l : TB W}, (l.1.map fun k => TxidNoteTree.Mem.stamp (k.map (·.1))) = (l.1.map (·.map (·.1))).map .stamp := by intro l; rw [map_map]; rfl
  refine ⟨minj (f := fun k => Mem.word o P (.stamp k)) (fun k mk k' mk' g => ?_) (by have := this.2; simp only [map_map] at this ⊢; exact this), minj (f := fun m => o.H DomainTagNumber.cm (mIn o m)) (fun m mm m' mm' g => ?_) ?_⟩
  · have x : Mem.calls o P (.stamp k) ⊆ D := fun y m => a2.2 (mem_flatMap.2 ⟨_, st ▸ mem_map_of_mem mk, m⟩)
    have y : Mem.calls o P (.stamp k') ⊆ D := fun y m => b2.2 (mem_flatMap.2 ⟨_, st ▸ mem_map_of_mem mk', m⟩)
    refine minj (fun b m b' m' g => wid_bind (φ := φ) c x y m m' ?_ ?_ g) (ids_inj c.nc x y g)
    · obtain ⟨u, mu, rfl⟩ := mem_map.1 mk; obtain ⟨v, mv, rfl⟩ := mem_map.1 m; have := mem_flatten.2 ⟨u, mu, mv⟩
      exact ⟨fun y q => a4 (mem_flatMap.2 ⟨v, this, q⟩), p5 v this⟩
    · obtain ⟨u, mu, rfl⟩ := mem_map.1 mk'; obtain ⟨v, mv, rfl⟩ := mem_map.1 m'; have := mem_flatten.2 ⟨u, mu, mv⟩
      exact ⟨fun y q => b4 (mem_flatMap.2 ⟨v, this, q⟩), q5 v this⟩
  · have g := (c.nc.args (a2.1 (mem_append_right _ (mem_map_of_mem (mem_map_of_mem mm)))) (b2.1 (mem_append_right _ (mem_map_of_mem (mem_map_of_mem mm')))) g).2
    simp only [mIn, cons.injEq] at g
    exact Prod.ext (c.num _ _ (p4 m mm) (q4 m' mm') (by simpa using (c.nc.args (a5 (mem_map_of_mem mm)) (b5 (mem_map_of_mem mm')) g.2.1).2)) (Prod.ext g.1 (c.num.n g.2.2.1))
  · have := ids_inj c.nc a2.1 b2.1 this.1; simp only [Mem.ids, map_map] at this; exact this
namespace Demo
def l0 : TB Nat := chT.getLast?.getD ([], [])
def DH := headC o1 P1 2 l0 [7, 8]
def tH : BT Nat := eval% BT.of kitL DH
/-- the premises hold on block 0 of the story -/
theorem good_H : Cx o1 P1 DH ∧ Parsed (fun h _ => h.n.toNat) l0 [7, 8] ∧ l0.1.length = 2 ∧ l0.2.length = 1 :=
  ⟨⟨BT.nc (k := kitL) (t := tH) (by decide +kernel), kitL.num, kitL.ok⟩, by unfold Parsed; decide +kernel, by decide +kernel⟩
/-- past the cap the word misses the last stamp's bodies (harmless as it holds the count: all bytes of such a header are refused); without the parser's count of pairs a zero pair hides -/
theorem traces : let a := l0.1.headD []; let b := l0.1.getLastD []; let z := a.map fun y => ({ y.1 with pairs := y.1.pairs ++ [(0, 0)] }, y.2)
    headIn o1 P1 2 ([a, a, a, a], []) [1, 2, 3, 4] = headIn o1 P1 2 ([a, a, a, b], []) [1, 2, 3, 4] ∧ a ≠ b ∧ headIn o1 P1 2 ([a], []) [1] = headIn o1 P1 2 ([z], []) [1] ∧ a ≠ z := by decide +kernel
end Demo
end LedgerRules.Safe
#print axioms LedgerRules.Safe.head_bind
#print axioms LedgerRules.Safe.Demo.good_H
#print axioms LedgerRules.Safe.Demo.traces
