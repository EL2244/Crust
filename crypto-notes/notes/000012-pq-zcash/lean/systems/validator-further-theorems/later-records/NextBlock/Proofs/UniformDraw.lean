import NextBlock.Proofs.ListOrder
import Acceptance.AcceptanceProofs.Takes
import Authority.ApprovalTables.Plain
import Validator.FirmFiles
/-! Files that pass on a uniform coin pass on all, but for few coins. -/
namespace ByteValidator
attribute [local irreducible] Raws.load Raws.check Files.fixed Tables.censusFacts PFile.agree PFile.agreeA PFile.fixedOk PFile.fixedA Files.fixedCan VS.step LS.init
  Raws.of Files.coversBoth Tables.full Files.fixedCoins Files.agree3 Tables.blind Tables.censusWide
theorem all_eq {α : Type} {l : List α} {p q : α → Bool} (h : ∀ a ∈ l, p a = q a) : l.all p = l.all q :=
  Bool.eq_iff_iff.2 (by simp only [List.all_eq_true]; exact forall₂_congr fun a m => by rw [h a m])
theorem same {c} {f : Raws} {r r'} (a : f.load.ok theM c r = f.load.ok theM c r') : theU.run c f r = theU.run c f r' := by
  funext g bs
  show (f.check c g).bind (fun D => ((after theM c f.load g r bs).map (·.R)).map _) = (f.check c g).bind (fun D => ((after theM c f.load g r' bs).map (·.R)).map _)
  simp only [after, VS.init, a]
theorem ok_all {c} {fl : Files Lib} (r r') (F : ∀ s ≤ fl.x.two.toNat, (fl.on s).Full) : theM.ok c fl r = theM.ok c fl r' := by
  have z : ∀ s ≤ fl.x.two.toNat, (fl.on s).tests r = (fl.on s).tests r' := fun s l => by
    obtain ⟨-, -, ⟨a, b, d⟩, -⟩ := F s l
    rw [Files.tests, Files.tests, PFile.selfTest, PFile.selfTest, PFile.selfTest, PFile.selfTest, PFile.selfTestA, PFile.selfTestA, a, a, b, b, d, d]
  have y : fl.testHonest r = fl.testHonest r' := by
    rw [Files.testHonest, Files.testHonest, all_eq fun s m => by have := (F s (Nat.le_of_lt_succ (List.mem_range.1 m))).2.2.2; rw [this, ← this (xR r') (wR r')]]
  show (fl.fixedCan && (fl.on 0).tests r && (!fl.x.two || (fl.on 1).tests r) && fl.armed r) = (fl.fixedCan && (fl.on 0).tests r' && (!fl.x.two || (fl.on 1).tests r') && fl.armed r')
  rw [Files.armed, Files.armed, y, z 0 (Nat.zero_le _)]
  cases e : fl.x.two
  exacts [by rw [Bool.not_false, Bool.true_or, Bool.true_or], by rw [z 1 (by rw [e]; decide)]]
theorem draw : Draw theN := fun c f => by
  refine le_trans (Pr_le fun r ⟨⟨g, bs, n⟩, d⟩ => ?_) ((full_all c (Raws.of f).load).trans (by norm_num))
  have ok := (ok0 (f := Raws.of f) n).2.1
  refine ⟨ok, by_contra fun x => d fun a b => same (f := Raws.of f) ?_⟩
  rw [Nets.ok] at ok
  rw [Nets.ok, Nets.ok, all_eq fun fl m => ok_all a b (by_contra fun y => x ⟨fl, m, (ok_armed (List.all_eq_true.1 (Bool.and_eq_true_iff.1 ok).2 fl m)).1, y⟩)]
end ByteValidator
#print axioms ByteValidator.draw
