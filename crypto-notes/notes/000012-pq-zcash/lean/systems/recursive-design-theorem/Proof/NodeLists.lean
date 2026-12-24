import Proof.EndInterface
import Proof.GivenTables
import Proof.Sizes
import Proof.TrapdoorOutcomes
/-! What one node lists. -/
set_option maxRecDepth 20000
set_option linter.deprecated false
namespace ReadStatement
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness LedgerRules.ChainCircuits.CachedHistory CompiledCircuits CompiledCircuits.Cfg CompiledCircuits.DerivationTables CompiledCircuits.FrameRows List
attribute [-instance] shpBuilt
theorem cal_1 [S : Shp] {c e I T w} : calC c e I T 1 w = (let o := I.x.o; let v := wit (e.g 1).2 decW w; let q := gq e 1 w
    opnL o (wit (e.op 1).2 decW w) 1040 :: (1040, v.w 1 :: pws (LedgerRules.ChainCircuits.val o) v) :: (1040, CompiledCircuits.wordsQuad (LedgerRules.ChainCircuits.val o) q.1 q.2) :: hsL o c.P v false S.lh) ++ rowsC I.o c.dQuad (rowsT c e.h T w) := by
  rw [← rows_x, calC]; generalize rowsC _ _ _ = r; rfl
theorem cal_5 {c d o T w} : calP c d o T 5 w = [] ++ rowsC o c.dQuad (rowsT c d.q T w) := by rw [calP]; generalize rowsC _ _ _ = r; rfl
theorem cal_n [S : Shp] {c e d I o T T' w i} (a : i ≠ 1) (b : i ≠ 5) : calC c e I T i w = calC c e I T' i w ∧ calP c d o T i w = calP c d o T' i w := by
  rw [calC, calC, calP, calP, if_neg a, if_neg a, if_neg b, if_neg b]; exact ⟨rfl, rfl⟩
attribute [local instance] shpR
variable {pk : W} {fl : List ByteArray} {ad : ByteArray} {A : Adv} {L : List Node} {S : Set Call} {Λ : List (List U)} {e : Node}
theorem row_li {r} (h : ∀ c ∈ rowCQuad I0R.o 13 r, lanesQuad (dial c0).chid c.1 c.2 ∈ Λ) : ∀ c ∈ rowCQuad I0R.o 13 r, Li S Λ c := fun c m => (if_pos (by
  obtain rfl | m := mem_cons.1 m; exact (by decide : 64 ≤ DomainTagNumber.record ∧ DomainTagNumber.record ≤ 66)
  obtain ⟨l, -, rfl⟩ := mem_map.1 m; unfold tagQuad; dsimp only; split <;> decide)).mpr (h c m)
theorem cp : cap 5 = cap 1 ∧ cap 5 = cap 3 := by decide
attribute [local irreducible] recOk DerivationTables.okQ cacOk in
theorem oks {c} {F : Fl} {κ} (t : recOk c (A.fs F) κ = true) : DerivationTables.okQ c (hR false) (F.b 1) A.e.j A.e.h = true ∧ DerivationTables.okQ c c.cut.R (F.b 5) A.d.j A.d.q = true := ⟨(cac_h (cac t (.head _)) :), (payQ t :)⟩
theorem cal_eq {i w T} : (if i < 5 ∨ i = 10 then calC (dial c0) A.e I0R T i w else calP (dial c0) A.d I0R.o T i w) = cal0 A i w ++ if i = 1 ∨ i = 5 then rowsC I0R.o (dial c0).dQuad (rowsT (dial c0) (if i = 1 then A.e.h else A.d.q) T w) else [] := by
  rw [cal0]; by_cases a : i = 1; rw [if_pos (by omega), if_pos a, if_pos (.inl a), if_pos a, a]; exact cal_1
  rw [if_neg a, if_neg a]; by_cases b : i = 5; rw [if_neg (by omega), if_pos b, if_pos (.inr b), b]; exact cal_5
  rw [if_neg b, if_neg (not_or.2 ⟨a, b⟩), append_nil]; exact ite_congr rfl (fun _ => (cal_n (d := A.d) (o := I0R.o) a b).1) fun _ => (cal_n (e := A.e) (I := I0R) a b).2
theorem arr (v : List U) : (v.toArray.getD · 0) = (v.getD · 0) := by funext i; simp
variable (hA : A ∈ adv (dec fl) ad) (sM : ∀ u ∈ L.flatMap fun e => (mkR pk).more fl ad e.kind e.v, u ∈ S) (f : Fine (mkR pk) fl ad A L e)
include hA f
attribute [local irreducible] dec adv InnerProofs.item tableC DerivationTables.Rows HiddenChild.checkAsk ServiceTables.checkAsk HiddenChild.okAll ServiceTables.okAll CompiledPolyTest.omOk ServicePolyTest.omOk Rel.checkCL glueC capR Owed
theorem on_call {j} (l : j < capR e.kind) (o : (RowChecker.blk (tb A e).2 j 167).getLsbD 56 = true) : InnerProofs.cal (RowChecker.blk (tb A e).2 j) ∈ (mkR pk).calls fl e := by
  have r := f.2.2.1; unfold DerivationTables.Rows at r; obtain ⟨_, y, -⟩ := (RecursiveGate.blk_bk r.2.1 j l).1 o; exact f.2.2.2.1 _ ⟨_, _, y⟩
theorem par {n m i} (x : Ext (mkR pk) fl ad L) (k : e.kind.1 = i) (u : i < 16 ∧ cap 5 = cap i) (y : kidsI pk A i (e.v.getD · 0) = [InnerProofs.item n (tabA i (e.v.getD · 0) ∘ m.c)]) : let w := (tb A e).2
    (glueC ((dec fl).b i)).Sat w ∧ Par (mkR pk) n (tableC ((dec fl).b i)) (cap 5) m w fl L := by
  subst k; have n : wide e.kind = false := by simp [wide]; omega
  have r := f.2.2.1; unfold DerivationTables.Rows at r; rw [if_neg (by simp [tb, n])] at r; rw [u.2]
  refine ⟨r.2.2, ⟨r.1, r.2.1, tableC_holds r.2.2⟩, {u | u ∈ (mkR pk).calls fl e}, fun j l o => on_call hA f l o, ?_, x.sat⟩
  have o := f.2.2.2.2.1; have : (mkR pk).kids fl ad e.kind e.v = kidsN (dec fl) A e.kind (e.v.getD · 0) ++ kidsI pk A e.kind (e.v.getD · 0) := by simp only [mkR, Option.mem_def.1 hA, Option.elim, if_pos (show e.kind.1 < 66 by omega), arr]
  rw [this, y] at o; rw [show (tb A e).2 = tabA e.kind (e.v.getD · 0) from if_neg (by simp [n])]; generalize mkR pk = V at o ⊢; unfold Owed at o ⊢; exact fun y m => o y (mem_append_right _ m)
include sM
theorem node_li : let x := tb A e; (∀ a ∈ msgsN (dec fl) A x.1 x.2, Li S Λ a) ∧ ∀ h ∈ headsN (dec fl) A x.1 x.2, (128 < h.1 ∧ h.1 ≤ 256) ∧ ∀ u ∈ hdC h.1 h.2, u ∈ S := by
  have s := forall_mem_flatMap.1 sM e f.1
  simp only [mkR, Option.mem_def.1 hA, Option.elim, if_pos ((by decide : ∀ i ∈ ids, i < 66) e.kind f.2.1), arr] at s
  rw [take_of_length_le ((more_len (i := e.kind) f.2.1).trans f.2.2.2.2.2)] at s; simp only [moreN, spellX, spell, forall_mem_append, forall_mem_flatMap, forall_mem_map, mem_filter] at s
  exact ⟨fun a m => have b := msgs_bd.2 a m; (if_neg (by have := b.2; omega)).mpr ⟨b.1, s.1.1 a ⟨m, by have := b.2; simp; omega⟩, fun k => s.1.2 a ⟨m, decide_eq_true k⟩⟩, fun h m => ⟨by have := heads_n h m; omega, s.2 h m⟩⟩
variable (oi : okI pk = true) (p : (dial c0).chid = toW pk) (x : Ext (mkR pk) fl ad L) (sl : lanes0 pk ++ L.flatMap (mkR pk).ins ⊆ Λ)
include oi p x sl
attribute [local irreducible] Li cal0 hsL checkQ checkSv
omit sM in
theorem inH (ih : InEndH pk (mkR pk)) {R j a n} (hN : R.Natural) (q : okQ (dial c0) R ((dec fl).b n) j a = true) (k : e.kind.1 = n) (b : n < 16 ∧ cap 5 = cap n) (y : kidsI pk A n (e.v.getD · 0) = [InnerProofs.item 3 (tabA n (e.v.getD · 0) ∘ a.hm.c)]) :
    let o := I0R.o; let w := (tb A e).2; ∃ T, (dial c0).cut.inn o (R.port (LedgerRules.ChainCircuits.val o) (wit a.p.2 decW w)) (rowsT (dial c0) a T w) ∧ ∀ x ∈ rowsC o (dial c0).dQuad (rowsT (dial c0) a T w), Li S Λ x := by
  obtain ⟨u, v⟩ := par hA f x k b y; obtain ⟨_, _, z⟩ := q_text q; unfold InEndH at ih; rw [← p] at ih
  obtain ⟨T, r, s⟩ := ih oi _ _ _ _ _ _ _ _ _ _ z v
  exact ⟨T, q_given rfl hN v.1.1 v.1.2.1 u q r, forall_mem_flatMap.2 (forall_mem_map.2 fun n m => row_li fun y j => sl (s _ _ n (mem_range'_1.1 m).2 y j))⟩
theorem inS (is : InEndS pk (mkR pk)) (k : svOk (dial c0) (A.fs (dec fl)) A.sv = true) (d : e.kind.1 = 3) : let o := I0R.x.o
    ∃ T, Chains o ((hR true).port (LedgerRules.ChainCircuits.val o) (wit (A.e.fi 3).2 decW (tb A e).2)) ((dial c0).tabSv T) ∧ ∀ a ∈ ((dial c0).tabSv T).calls o, Li S Λ a := by
  obtain ⟨u, v⟩ := par hA f x d ⟨by decide, cp.2⟩ rfl; replace k := (Bool.and_eq_true_iff.1 k).1; obtain ⟨_, _, z⟩ := s_text k; unfold InEndS at is; rw [← p] at is
  obtain ⟨T, r, s⟩ := is oi _ _ _ _ _ _ _ _ _ ad _ z v
  refine ⟨T, s_given rfl (h_nat true) v.1.1 v.1.2.1 u k r, forall_mem_flatMap.2 fun n m => ?_⟩
  split; swap; nofun
  obtain ⟨s, z⟩ := s n (mem_range.1 m) ‹_›; replace s := forall_mem_cons.1 fun u m => sM u (s m)
  refine forall_mem_cons.2 ⟨?_, row_li fun y j => sl (mem_append_right _ (z _ _ y j))⟩
  rw [CachedHistory.dg, show ∀ w, (LedgerRules.ChainCircuits.val I0R.x.o).n w = ⟨w, 0, 0, 0⟩ from fun w => n2_quad 0 .z .z QuadByteHash.p12 w 0]; unfold Li; exact (if_neg (by simp)).mpr ⟨by simp, s.2, fun _ => s.1⟩
/-- the inner table of a node, and the node's lists -/
theorem inner {κ} (t : recOk (dial c0) (A.fs (dec fl)) κ = true) (k : svOk (dial c0) (A.fs (dec fl)) A.sv = true) (ih : InEndH pk (mkR pk)) (is : InEndS pk (mkR pk)) : let c := dial c0; let o := I0R.o; let i := (tb A e).1; let w := (tb A e).2; ∃ T,
    (i = 1 → c.cut.inn o ((hR false).port (LedgerRules.ChainCircuits.val o) (wit A.e.h.p.2 decW w)) (rowsT c A.e.h T w)) ∧ (i = 5 → c.cut.inn o (c.cut.R.port (LedgerRules.ChainCircuits.val o) (wit A.d.q.p.2 decW w)) (rowsT c A.d.q T w)) ∧
    (i = 3 → Chains I0R.x.o ((hR true).port (LedgerRules.ChainCircuits.val I0R.x.o) (wit (A.e.fi 3).2 decW w)) (c.tabSv T) ∧ ∀ a ∈ (c.tabSv T).calls I0R.x.o, Li S Λ a) ∧
    ∀ a ∈ (if i < 5 ∨ i = 10 then calC c A.e I0R T i w else calP c A.d o T i w), Li S Λ a := by
  intro c o i w; have g : ∀ a ∈ cal0 A i w, Li S Λ a := (forall_mem_append.1 (node_li hA sM f).1).2
  simp only [c, o, cal_eq, forall_mem_append, and_iff_right g]
  by_cases a : i = 1; simp only [a, ite_true, true_or]; exact (inH hA f oi p x sl ih (h_nat false) (oks t).1 a ⟨by decide, cp.1⟩ rfl).imp fun _ y => ⟨fun _ => y.1, nofun, nofun, y.2⟩
  by_cases b : i = 5; simp only [if_neg a, if_pos (Or.inr b)]; exact (inH hA f oi p x sl ih cut_nat (oks t).2 b ⟨by decide, rfl⟩ rfl).imp fun _ y => ⟨by omega, fun _ => y.1, by omega, y.2⟩
  simp only [a, b, or_self, ite_false]
  by_cases d : i = 3; exacts [(inS hA sM f oi p x sl is k d).imp fun _ y => ⟨nofun, nofun, fun _ => y, nofun⟩, ⟨fun _ _ => 0, nofun, nofun, (d · |>.elim), nofun⟩]
end ReadStatement
