import SeedRecovery.LeafTrueServer
/-! The same Index with a frontier in place of a prefix path; the birthday root. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.ChainCircuits.SeedWallet
open List Ver LedgerRules.Safe LedgerRules.Safe.SeedWalletLaws Fam Rdr
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {X : Ver W} {Z : Bits W} {D : List (Call W)} {t : Nat}
def frp (o : Ops W) (f : Fr W) : Path W Bool := f.map fun x => (x.isSome, x.getD (zero o))
theorem fold_some : ∀ (f : Fr W) (y : W), f.foldl (Fr.up o t) (some y) = some (AppendTrees.climb (Safe.nd o t) y (frp o f))
  | [], _ => rfl | none :: r, _ => fold_some r _ | some _ :: r, _ => fold_some r _
theorem push_climb : ∀ (f : Fr W) (x : W), none ∈ f → (f.push o t x).foldl (Fr.up o t) none = some (AppendTrees.climb (Safe.nd o t) x (frp o f))
  | none :: r, _, _ => fold_some r _
  | some _ :: r, _, m => push_climb r _ (by simpa using m)
theorem front0 (nc : NC o.H (zero o) D) (f : Fr W) : ∀ {x xs}, climbC o t x (frp o f) ⊆ D → treeC o (zero o) t f.length xs ⊆ D →
    AppendTrees.climb (Safe.nd o t) x (frp o f) = AppendTrees.root (Safe.nd o t) (zero o) f.length xs → ∀ ys : List W, AppendTrees.idx (frp o f) ≤ ys.length → ys.length ≤ AppendTrees.idx (frp o f) + 1 →
    (∀ j < AppendTrees.idx (frp o f), ys.getD j (zero o) = xs.getD j (zero o)) → (f.foldl (Fr.up o t) ys[AppendTrees.idx (frp o f)]?).getD (zero o) = AppendTrees.root (Safe.nd o t) (zero o) f.length ys := by
  induction f with
  | nil => exact fun _ _ _ ys _ _ _ => by cases ys <;> rfl
  | cons s r ih =>
    intro x xs c1 t1 a ys l m e
    simp only [frp, climbC, treeC, ndC, length_cons, AppendTrees.tcalls, AppendTrees.calls, map_cons, map_append, cons_subset, append_subset, AppendTrees.root_up] at c1 t1 a ⊢
    have u := nc.climb c1.2 t1.2 (length_map ..) a
    have g := fun (x0 : 2 * AppendTrees.idx (frp o r) < xs.length) (l : 2 * AppendTrees.idx (frp o r) ≤ ys.length) (m : ys.length ≤ 2 * AppendTrees.idx (frp o r) + 2) (e : ∀ j < 2 * AppendTrees.idx (frp o r), ys.getD j (zero o) = xs.getD j (zero o)) =>
      ih c1.2 t1.2 a (AppendTrees.up (Safe.nd o t) (zero o) ys) (by simp; omega) (by simp; omega) fun j h => by
        rw [AppendTrees.up_getD _ _ _ _ (by omega), AppendTrees.up_getD _ _ _ _ (by omega), e _ (by omega), e _ (by omega)]
    have w : 2 * AppendTrees.idx (frp o r) < ys.length → (AppendTrees.up (Safe.nd o t) (zero o) ys)[AppendTrees.idx (frp o r)]? = some (o.H t [ys.getD (2 * AppendTrees.idx (frp o r)) (zero o), ys.getD (2 * AppendTrees.idx (frp o r) + 1) (zero o)]) :=
      fun h => by have := AppendTrees.up_getD (Safe.nd o t) (zero o) ys _ h; rw [getD_eq_getElem?_getD, getElem?_eq_getElem (by simp; omega)] at this; rw [getElem?_eq_getElem (by simp; omega)]; exact congrArg some this
    cases s <;> obtain ⟨u0, u1, u2⟩ := nc.opn t1.1 c1.1 u <;>
      simp only [frp, map_cons, AppendTrees.idx, Option.isSome_none, Option.isSome_some, Bool.toNat_false, Bool.toNat_true, Nat.zero_add, Nat.add_comm 1, foldl_cons] at l m e g w ⊢ <;>
      rw [← g u0 (by omega) (by omega) fun j h => e j (by omega)] <;> congr 2
    · by_cases h : 2 * AppendTrees.idx (frp o r) < ys.length <;> simp only [frp] at h
      · rw [w h, getD_out (i := _ + 1) (by omega), getD_eq_getElem?_getD, getElem?_eq_getElem h]; rfl
      · rw [getElem?_eq_none (by omega), getElem?_eq_none (by simp; omega)]; rfl
    · rw [w (by omega), e _ (by omega), ← u1, getD_eq_getElem?_getD]; cases ys[2 * AppendTrees.idx (map (fun x => (x.isSome, x.getD (zero o))) r) + 1]? <;> rfl
variable (o) in
def room : Fr W → List W → Bool | _, [] => true | f, x :: r => f.contains none && room (f.push o DomainTagNumber.nd x) r
variable (o) in
/-- the hash calls that compute the root after each block -/
def frC : Fr W → List W → List (Call W) | _, [] => [] | f, x :: r => climbC o DomainTagNumber.nd x (frp o f) ++ frC (f.push o DomainTagNumber.nd x) r
/-- ANY frontier that block roots extend to a root of the chain has a root of the chain -/
theorem front (nc : NC o.H (zero o) D) {rs : List W} {d} (tr : ∀ n, treeC o (zero o) DomainTagNumber.nd d (rs.take n) ⊆ D) : ∀ (bs : List W) (f : Fr W), f.length = d → room o f bs = true → frC o f bs ⊆ D →
    (∃ n, (bs.foldl (Fr.push o DomainTagNumber.nd) f).root o DomainTagNumber.nd = AppendTrees.root (Safe.nd o DomainTagNumber.nd) (zero o) d (rs.take n)) → ∃ n, f.root o DomainTagNumber.nd = AppendTrees.root (Safe.nd o DomainTagNumber.nd) (zero o) d (rs.take n)
  | [], _, _, _, _, h => h
  | x :: r, f, l, k, c, h => by
    simp only [room, Bool.and_eq_true, contains_iff_mem, frC, append_subset] at k c
    obtain ⟨n, e⟩ := front nc tr r _ (by simpa) k.2 c.2 h
    subst l; rw [Fr.root, push_climb f x k.1, Option.getD_some] at e
    have i := (nc.lft0 (frp o f) c.1 (by simpa [frp] using tr n) (by simpa [frp] using e)).1 (by simpa [frp] using ne_nil_of_mem k.1)
    have := front0 nc f c.1 (tr n) e ((rs.take n).take (AppendTrees.idx (frp o f))) (by rw [length_take]; omega) (by rw [length_take]; omega) fun j l => getD_take _ _ _ _ l
    rw [getElem?_eq_none (by rw [length_take]; omega), take_take] at this; exact ⟨_, this⟩
variable (o P X Z) in
/-- feed: lists and lx as in the leaf feed; the frontier held and the unit's block roots -/
def leafF (vr : W) (u : Nat) : Rdr W (Cut W) (Fd W × Fr W × List W) (Ans W) := let I := leaf o P X Z vr u
  ⟨u, (·.1.R), fun k R f => I.test k (zero o) f.1 && f.2.1.length == P.dH && f.2.1.root o DomainTagNumber.nd == R && room o f.2.1 f.2.2 && (f.2.2.foldl (Fr.push o DomainTagNumber.nd) f.2.1).root o DomainTagNumber.nd == f.1.R,
    (I.list ·.1), fun k f => I.opn k f.1, (I.mt ·.1), (I.pd ·.1), (I.po ·.1), (I.pn ·.1), fun _ => false⟩
variable {Hs : Hist} {F : Fam o P Hs} {Sg : W × W → Prop} {lv vs ZB M u ix ln bk fl lg} {au vr : W}
theorem leafF_index (c : Cx o P D) (I : IXAll D F Sg lv vs ZB M u ix ln bk) (L : Z.Law o X) (C : ∀ t, (F.at' t).C = X.C) (ls : Lists o X Z D (chOf ZB) u ix fl lg) :
    (leafF o P X Z vr u).Index o X vr (chOf ZB) (rtOf o P lv) (cutG o X Z fl lg) (fun f => fdC o f.1 ++ frC o f.2.1 f.2.2 ⊆ D) (fun _ a => ansC o a ⊆ D) := by
  refine ⟨fun _ => rfl, fun k R f h cf t r => ?_⟩
  simp only [leafF, Bool.and_eq_true, beq_iff_eq, append_subset] at t r cf
  obtain ⟨a, _, U⟩ := (leaf_index c I L C ls (vr := vr)).test k _ f.1 h cf.1 t.1.1.1.1 r
  obtain ⟨n, e⟩ := front c.nc (rs := lv.map (AppendTrees.root (Safe.nd o DomainTagNumber.nd) (zero o) P.dI)) (fun n => map_take ▸ (append_subset.1 (I.ok.tree n)).2) _ _ t.1.1.1.2 t.1.2 cf.2 ⟨h, by rw [t.2, r, ← map_take]; rfl⟩
  exact ⟨a, ⟨n, by rw [← t.1.1.2, e, ← map_take]; rfl⟩, U.1, U.2, U.3, U.4⟩
/-- the true frontier passes -/
theorem front_true {d} : ∀ (bs xs : List W), (xs ++ bs).length < 2 ^ d → room o (frOf o DomainTagNumber.nd d xs) bs = true ∧ bs.foldl (Fr.push o DomainTagNumber.nd) (frOf o DomainTagNumber.nd d xs) = frOf o DomainTagNumber.nd d (xs ++ bs)
  | [], _, _ => by simp [room]
  | x :: r, xs, l => by
    have g : ∀ d (xs : List W), xs.length + 1 < 2 ^ d → none ∈ frOf o DomainTagNumber.nd d xs := fun d => by
      induction d with
      | zero => omega
      | succ d ih =>
        intro xs l; rw [frOf_succ, AppendTrees.odd_eq]; split
        · exact .tail _ (ih _ (by rw [AppendTrees.upF_length]; omega))
        · exact .head _
    have := front_true (d := d) r (xs ++ [x]) (by simpa using l)
    simpa [room, ← frOf_snoc, g d xs (by simp at l; omega)] using this
/-- a birthday root is good if the feed of the unit below it passes -/
theorem Rdr.Index.born {κ φ α} [DecidableEq κ] {I : Rdr W κ φ α} {ch rt cut okF okA} (J : I.Index o X vr ch rt cut okF okA) {k R f} (a : okF f) (t : I.test k R f = true) :
    I.On rt (k + 1) (I.root f) := fun h e => (J.test k R f h a t e).1
end LedgerRules.ChainCircuits.SeedWallet
#print axioms LedgerRules.ChainCircuits.SeedWallet.leafF_index
#print axioms LedgerRules.ChainCircuits.SeedWallet.front_true
