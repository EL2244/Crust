import Acceptance.AcceptanceProofs.Join
import Acceptance.WalletRows.PaymentStatement
import Acceptance.AcceptanceProofs.JoinWords
import Authority.ApprovalTables.Validator
import Acceptance.WalletRows.Payer
import Authority.AuthorityProofs.SealItem
import Validator.ValidatorProofs.SetUpTest
/-! Small facts on runs. -/
open Classical
set_option linter.deprecated false
namespace ByteValidator
open TapeTheorems _root_.ByteValidator.Core
variable {c : Cfg} {nf : Nets Lib} {g : Log}
theorem wd_eq {n} {s : Str} (h : s.length = n) : (wdOf n s).1 = s := List.take_left' h
theorem vk_48 (z : Str) : (vk z).length = 48 := by
  have : ∀ x, (aes z x).length = 16 := aes_len z
  simp [vk, List.range_succ, this]
theorem run_out {f : Raws} {D r bs R h k} (a : f.check c g = some D) (b : theV.run c f.load r h bs = some R) (l : g.Le h) (m : h.Le k) :
    theU.run c f r k bs = some (R.wider D) := (Sq.allU c f r bs).mono m (Option.bind_eq_some_iff.2 ⟨D, (Sq.check' c f).mono l a, congrArg (Option.map _) b⟩)
theorem ok0 {f : Raws} {r bs} (ne : theU.run c f r g bs ≠ none) : (∃ D, f.check c g = some D) ∧ f.load.ok theM c r ∧ f.load.k0.fixedCan ∧ f.load.k0.tests r := by
  obtain ⟨_, ne⟩ := Option.ne_none_iff_exists'.1 ne
  obtain ⟨D, _, ck, ne, -⟩ := run_in ne
  have ok := (run_ok ne).1
  exact ⟨⟨D, ck⟩, ok, (ok_on (List.all_eq_true.1 (Bool.and_eq_true_iff.1 ok).2 _ (.head _))).imp_right (· 0 (Nat.zero_le _))⟩
attribute [local irreducible] ApTab.test ApTab.can ApTab.dev in
theorem dev_eq {fl : Files Lib} (h : fl.fixedCan) : devOf fl.x.ap.hm = fl.x.ap.dev := by
  obtain ⟨f2, f3⟩ := Bool.and_eq_true_iff.1 h
  rw [devOf, ← (of_decide_eq_true f2).2, if_pos f3]
end ByteValidator
