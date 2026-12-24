import SeedRecovery.PageSizeInstance
/-! The hypotheses of cache_true_tree, view_true_tree and ordered_tree on the run at the page's sizes; the first and the last are applied. -/
namespace LedgerRules.Safe.PageSizes
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.SeedWallet LedgerRules.ChainCircuits.TxidNoteTree LedgerRules.Safe.SeedWalletLaws LedgerRules.Safe.Demo List Fam Lean
set_option maxRecDepth 100000
variable {W : Type} [DecidableEq W] (w : Wd W) (s : ST W)
abbrev okFd (f : FdT W Unit) : Prop := True ∧ fdTC w.o f ⊆ dN w s
abbrev okAn (_ : FdT W Unit) (a : AnT W) : Prop := anTC w.o a ⊆ dN w s
abbrev recN (n : Nat) := (XN w).Rec w.o PN HN (au w 1) (vr w 1) ((chT (bsN w s)).take n)
abbrev PlanN := Rdr.PlanB w.o PN HN (XN w) (au w 1) (vr w 1) (rdN w s) (chT (bsN w s)) (okFd w s) (okAn w s) (bsT w.o PN 14) (dN w s) (bcT w.o) (NN w).nfC
/-- the reader keeps the roots on which the payments at 34 and 50 were approved; both have inputs -/
def kept : Bool := (passN w s).any fun c => c.k == 5 && c.R == rtT w.o PN 14 (bsN w s) 40 && vals (cutTo 24 c.log) == [990000] && vals (cutTo 40 c.log) == [990000, 680000] &&
  (mI s).any (fun y => y.2.1 == 34 && c.old.contains (3, y.1.2.X) && y.1.1.acts true != []) && (mI s).any fun y => y.2.1 == 50 && y.1.2.X == c.R && y.1.1.acts true != []
/-- every prefix is a tree, passing lists are true, the ledger facts and Base hold, and two plans with inputs are mined; the cache and both views are true, and the plans share no input -/
def Reads : Prop := Cx w.o PN (dN w s) ∧ (∀ m, Tree w.o PN (dN w s) 14 ((bsN w s).take m)) ∧
  (∀ h, ∃ fl lg, Told w.o PN (XN w) (ZN w) 14 8 (fun _ => True) (pfN w s) ((bsN w s).take h) fl lg) ∧
  (∃ ins, Facts w.o PN HN (dN w s) (· ∈ lI w s) (NN w).nfC (chT (bsN w s)) ins) ∧ Base w.o (bsT w.o PN 14) (dN w s) (bcT w.o) (chT (bsN w s)) (rtT w.o PN 14 (bsN w s)) ∧
  (∃ c, (rdN w s).Reach w.o PN HN (XN w) (au w 1) (vr w 1) (okFd w s) (okAn w s) 0 (zero w.o) c ∧ c.k = 5 ∧ c.R = rtT w.o PN 14 (bsN w s) 40 ∧ cutTo 40 c.log = recN w s 40) ∧
  ∃ q v i y q' v' i' y', PlanN w s q 24 v ∧ At (chT (bsN w s)) 34 i y ∧ q.hd.m w.o PN = y.m w.o PN ∧ PlanN w s q' 40 v' ∧ At (chT (bsN w s)) 50 i' y' ∧ q'.hd.m w.o PN = y'.m w.o PN ∧
    q.acts true ≠ [] ∧ q'.acts true ≠ [] ∧ vals v = [990000] ∧ vals v' = [990000, 680000] ∧ (∀ n ∈ q.acts true, n ∉ q'.acts true) ∧ ∃ h h', (h = 24 ∨ h + 1 = 24) ∧ (h' = 40 ∨ h' + 1 = 40) ∧
      v = recN w s h ∧ v' = recN w s h' ∧ h ≤ 34 ∧ h' ≤ 50 ∧ (recN w s 35 <+: v' ∨ recN w s 51 <+: v ∨ h' ≤ 34 ∧ h ≤ 50)
variable {w s}
theorem tree_reads {t : BT W} (g1 : t.ok w.k (dN w s) = true) (g2 : valid w s = true) (g3 : pressed w s (bsT w.o PN 14) = true) (g4 : kept w s = true) : Reads w s := by
  have c : Cx w.o PN (dN w s) := ⟨BT.nc g1, w.k.num, okN⟩
  have d : dI w s ⊆ dN w s := subset_append_left ..
  obtain ⟨⟨st, h⟩, cl, wt, fr, mt⟩ := prem g2 d; obtain ⟨pr, _⟩ := presses g3 d
  have mi : ∀ m ∈ mints s.ch, m.2.2 ≤ PN.MAX ∧ m.1 < 2 ^ 256 := by rw [mt]; nofun
  simp only [kept, Option.any_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, any_eq_true, contains_iff_mem] at g4
  obtain ⟨k, ek, ⟨⟨⟨⟨k5, kR⟩, v⟩, v'⟩, y, my, ⟨t, x⟩, z⟩, y', my', ⟨t', x'⟩, z'⟩ := g4
  obtain ⟨m1, m2, m3⟩ := mI_ok my; obtain ⟨n1, n2, n3⟩ := mI_ok my'
  obtain ⟨ins, F, A⟩ := endT (j1 := fun _ => 10) c h cl wt fr mi fun _ _ _ _ => rfl
  have TT := tree_T (linkF (j1 := fun _ => 10) c h cl (fun l r e y m k lt => (wt l r e y m k lt).1) fr.1 ⟨fr.2, mi⟩ fun _ _ _ _ => rfl) (caps_F h)
  have bl : blocks s.ch = chT (bsN w s) := (blocks_T s.ch).symm
  obtain ⟨r1, r2⟩ := append_subset.1 (show rdC w s ⊆ dN w s from subset_append_right ..)
  rw [bl] at F A m2 n2; rw [t] at m2; rw [t'] at n2
  have G : ∀ h, ∃ fl lg, Told w.o PN (XN w) (ZN w) 14 8 (fun _ => True) (pfN w s) ((bsN w s).take h) fl lg := fun n =>
    ⟨_, _, told_of c (fun m => take_take ▸ TT (min m n)) fun j f _ p => by
      simp only [pfN, Bool.and_eq_true, beq_iff_eq] at p
      exact ⟨_, TT _, p.1.1, p.1.2 ▸ .refl _, fun i l => by rw [p.2, szN]; simp [l]⟩⟩
  have r : (rdN w s).Reach w.o PN HN (XN w) (au w 1) (vr w 1) (okFd w s) (okAn w s) 0 (zero w.o) k :=
    .sync .init (forall_mem_map.2 fun j mj => ⟨⟨trivial, fsub' r1 mj⟩, fun q a ma => by
      obtain ⟨ρ, u, z⟩ := mem_flatMap.1 ma; exact fsub' (fsub' r2 (mem_filter.1 (mem_filter.1 u).1).1) z⟩) ek
  have p : PlanN w s y.1.1 24 (cutTo 24 k.log) := ⟨0, zero w.o, k, 3, _, _, .inl rfl, rfl, r, .tail _ x, rfl, rfl, (pr _ m1).1⟩
  have p' : PlanN w s y'.1.1 40 (cutTo 40 k.log) := ⟨0, zero w.o, k, 5, _, _, .inl rfl, rfl, r, by rw [x', ← k5]; exact .head _, rfl, rfl, (pr _ n1).1⟩
  exact ⟨c, TT, G, ⟨ins, F⟩, A, ⟨k, r, k5, kR, (cache_true_tree (k := 5) (h := 40) (b := 40) c TT (bitsN w) rfl (by decide) G (.inl rfl) rfl r (by rw [← kR, ← k5]; exact .head _) (by decide)).2⟩,
    _, _, _, _, _, _, _, _, p, m2, congrArg _ m3, p', n2, congrArg _ n3, z, z', v, v', ordered_tree c TT (bitsN w) rfl (by decide) G (lawN w) F A p m2 (congrArg _ m3) p' n2 (congrArg _ n3) (by omega)⟩
theorem tree_run : Reads wN sN := tree_reads (t := eval% BT.of wN.k (dN wN sN)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- the 51 blocks of the run, three of them with a bundle, are a tree, and its reader is an Index -/
theorem tree_N : (chT (bsN wN sN)).map length = replicate 18 0 ++ 1 :: replicate 15 0 ++ 1 :: replicate 15 0 ++ [1] ∧ Tree wN.o PN (dN wN sN) 14 (bsN wN sN) ∧
    ∃ fl lg, (rdN wN sN).Index wN.o (XN wN) (vr wN 1) (chT (bsN wN sN)) (rtE wN.o PN 14 8 (bsN wN sN)) (cutG wN.o (XN wN) (ZN wN) fl lg) (okFd wN sN) (okAn wN sN) := by
  obtain ⟨c, TT, G, _⟩ := tree_run
  obtain ⟨fl, lg, g⟩ := G (bsN wN sN).length; have T := TT (bsN wN sN).length; rw [take_length] at g T
  exact ⟨by decide +kernel, T, fl, lg, tree_index c TT (bitsN wN) rfl (by decide) g⟩
#print axioms tree_run
#print axioms tree_N
end LedgerRules.Safe.PageSizes
