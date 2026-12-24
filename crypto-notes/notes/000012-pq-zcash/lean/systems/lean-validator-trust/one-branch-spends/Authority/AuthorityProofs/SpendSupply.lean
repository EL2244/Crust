import Validator.Main
import Authority.ApprovalTables.Validator
import Authority.AuthorityProofs.SealItem
import Authority.AuthorityProofs.PlanSeats
import Authority.AuthorityProofs.ApprovalReference
/-! theW: Supply, what an accepting run gives, what its tests give. -/
open Classical
set_option linter.deprecated false
namespace ByteValidator
section
variable {X : Type} {M : Mods X} {hm dev} {c : Cfg} {fl : Files X} {r g bs R}
theorem runW_sub (e : (mkW M hm dev).run c fl r g bs = some R) : (mkV M).run c fl r g bs = some R ∧ txTest c fl g bs := Option.filter_eq_some_iff.1 e
/-- **An accepting run of mkW.** -/
theorem runW (e : (mkW M hm dev).run c fl r g bs = some R) : M.ok c fl r ∧ ∃ ch ys tx, (parse c bs = some ch ∧ c.Ok ∧ Valid c ch ys) ∧
    (txs c bs = some tx ∧ Signs c ys tx) ∧ (∀ y ∈ ys, ∀ x ∈ y.st, Bound c fl.net g x) ∧ Got M c fl g ys R ∧ (appsOf c fl g bs).length ≤ 2 ^ 44 ∧
    ∀ a, a ∈ appsOf c fl g bs ↔ ∃ y ∈ ys, ∃ x ∈ y.st, x.g < x.R ∧ apx g fl.aty x = some a := by
  obtain ⟨e, t⟩ := runW_sub e
  obtain ⟨ok, s, ks, l, a, b⟩ := run_items e
  rw [txTest, l, Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at t
  obtain ⟨tx, u, v⟩ := txOk_ok t.1
  obtain ⟨b1, b2⟩ := ledgerV_ok c fl.net g bs s ks l
  refine ⟨ok, _, _, tx, b1, ⟨u, v⟩, fun y m => (List.mem_flatMap.1 m).elim fun k w => b2 k w.1 y w.2, a, ?_, b⟩
  rw [appsOf, l]; exact (List.length_filterMap_le _ _).trans t.2
theorem apps_le (e : (mkW M hm dev).run c fl r g bs ≠ none) : ((mkW M hm dev).apps c fl g bs).length ≤ 2 ^ 44 :=
  let ⟨_, x⟩ := Option.ne_none_iff_exists'.1 e; let ⟨_, _, _, _, _, _, _, _, n, _⟩ := runW x; (List.length_map _).trans_le n
theorem supplyW_of (h : ∀ c fl, Pr (fun r => M.ok c fl r ∧ ¬ ∃ L : LeafI M c fl, L.Sealed) ≤ 1 / 2 ^ 120) : Supply (mkW M hm dev).1 :=
  ⟨apart, few M, fun c fl r g bs R e => brief M c fl r g bs R (runW_sub e).1, fun c fl r g bs e => backed M c fl r g bs fun n =>
    e (congrArg (Option.filter _) n), join ledger fun c fl => le_trans ((mean_eq _ inferInstance _).trans_le ((TapeTheorems.Law.P_mono _ fun r e =>
    Classical.not_imp.1 fun x => (glue ledgerV_ok M c fl r x).elim fun P => e.false ⟨⟨P.L.1, P.L.2, P.L.3, P.L.4, P.L.5, P.L.6, P.L.7, P.L.8, P.L.9⟩,
      P.so, P.I, P.start, P.old, P.new, fun g bs R u => P.glue g bs R (runW_sub u).1⟩).trans_eq (mean_eq _ _ _).symm)) (h c fl)⟩
end
attribute [local irreducible] Tables.gw ApTab.words Tables.keep Tables.pre Tables.okW Tables.ok Tables.census Tables.censusFacts ApTab.test SealFront.Prog.wf PFile.agree
  PFile.agreeA PFile.fixedA PFile.fixedOk
/-- What files give that pass theW's tests, but for few coins. -/
def Fit (fl : Files Lib) : Prop := (fl.aty.length = 32 ∧ fl.x.ap.hm.length = 144 ∧ fl.x.ap.test fl.x.ap.hm) ∧
  (fl.tb.census ∧ fl.tb.censusFacts fl.x.ap.hm ∧ fl.tb.nO ≤ 160) ∧ ∃ k : fl.tb.Ok, ∀ I : ApI fl.x.ap fl.x.ap.hm, Proves theN fl (ShowsOct k I)
theorem okN {c fl r} (h : theN.ok c fl r) : theM.ok c fl r ∧ fl.fixedCan ∧ fl.x.pair.P.selfTestA fl.x.pair.fw fl.fa fl.tb r := by
  simpa only [theN, Bool.and_eq_true, and_assoc] using h
theorem fit (c fl) : Pr (fun r => theN.ok c fl r ∧ ¬ (Fit fl ∧ ∃ L : LeafI theN c fl, L.Sealed)) ≤ 1 / 2 ^ 120 := by
  refine (Pr_or fun r x => ?_).trans ((add_le_add (eqATest fl.x.pair.P fl.x.pair.fw fl.fa fl.tb) ((Pr_or fun _ => id).trans
    (add_le_add (eqA fl.x.pair.P fl.x.pair.fw fl.fa fl.tb) (eqA fl.x.full.P fl.x.full.fw fl.fa fl.tb)))).trans (by norm_num))
  obtain ⟨o, p, q⟩ := okN x.1
  simp only [theM, Bool.and_eq_true] at o
  by_contra n
  simp only [not_or, not_and, not_not] at n
  have f1 := (Bool.and_eq_true_iff.1 o.1.2).1
  have f2 := (Bool.and_eq_true_iff.1 o.2).1
  have f := o.1.1
  simp only [Files.fixed, Files.fixedCan, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at f p
  exact x.2 ⟨⟨⟨p.1.1.1, p.1.1.2, p.2⟩, ⟨f.1.1.1.1.2, p.1.2, f.1.1.1.2⟩, Tables.ok_of _ f.1.1.1.1.1, fun I => provesMods _ I eqB2 theN rfl rfl o.1.1 f1 f2
      (n.2.1 o.1.2) (n.2.2 o.2) (Bool.and_eq_true_iff.1 q).1 (n.1 q)⟩,
    sealed back_safe SealFront.front_ok SealFront.groups_ok eqB leafV theN c rfl rfl rfl o.1.1 f1 f2 (n.2.1 o.1.2) (n.2.2 o.2)⟩
theorem Pr_le {Ω : Type} [Fintype Ω] {E A : Ω → Prop} (h : ∀ x, E x → A x) : Pr E ≤ Pr A :=
  (Pr_or (B := fun _ => False) fun x e => .inl (h x e)).trans (by simp [Pr, mean])
theorem supplyW : Supply theW.1 := supplyW_of fun c fl => le_trans (Pr_le fun _ x => ⟨x.1, fun y => x.2 y.2⟩) (fit c fl)
end ByteValidator
#print axioms ByteValidator.supplyW
