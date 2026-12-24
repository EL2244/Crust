import SeedRecovery.LedgerInterface
import LedgerRules.TagTable
import LedgerRules.StaticMemoCredit
/-! The wallet's tags differ from each other, from the ledger's tag table and from the tags used in notes/wallets/paying-once.md (chained change and signed floor 136-144); Law holds on 256-bit words for any KEM with fixed-length ciphertexts. -/
namespace LedgerRules.Safe.SeedWalletLaws
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.SeedWallet
theorem tags_free : (0 :: [tlx, 45, 153, tpin, tF, thr, tfp, tk, tsd, ttx, tch, tco] ++ List.range' 136 9 ++ tags.map (·.2)).Nodup := by decide
theorem law_words {o : Ops W4} (e : o.num = numW) (X : Ver W4) (l : ∀ ek m, X.ok ek = true → (X.enc ek m).1.length = X.len) (f : X.flag X.par = true) (K : PS W4) :
    Law o {} { X with xor := W4.xr, un := W4.toNat, off := fun _ => false } :=
  have g := PS.law_bytes (t := 0) (K := K) e Nat.one_pos; ⟨fun _ => rfl, g.xor, g.un, l, f, by decide⟩
end LedgerRules.Safe.SeedWalletLaws
#print axioms LedgerRules.Safe.SeedWalletLaws.law_words
