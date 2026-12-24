import Proofs.NfOnlyScarce
import Proofs.Completeness
import Proofs.LiveSync
import Proofs.UnblockedKeysDated
import Proofs.CoinedFree
import Proofs.Undo
import Proofs.Forgets
import Proofs.UntrustedJoin
import Proofs.Sweep
import Proofs.Ready
import Proofs.Shows
import Proofs.MetArchiveKernel
import Proofs.FarKernel
import Proofs.FairChance
import LedgerSpec.AllClaims
/-! The theorem. -/
namespace PrimeDesign
theorem claims_of {hist : Cfg → Hist} (h1 : ∀ c, c.Ok → HistOK c (hist c)) (S : ∀ c, SyH c (hist c)) (K : ∀ c, HHost (hist c))
    (hK : ∀ c, c.Ok → LiveHist c (hist c) (K c)) (m : Met .toy hist) (st : Starts hist) (sy : Stays hist) : Claims hist :=
  ⟨safe h1, live_of K hK, m, widest _, rare S, joined_of (safe h1) (rare S), synced_of K hK, nfOnly_of h1, unblocked_of h1, keys_of h1, calm_of S, dated_of h1, CoinSets.coined_of h1,
    CoinSets.free_of h1, st, InputForget.forgets _, ready_of, sy⟩
variable {c : Cfg}
theorem syFile : SyH c (histFile c) := by constructor <;> dsimp only [histFile] <;> sy_go
theorem main : Main := ⟨claims_of histFile_ok (fun _ => syFile) hostFile liveFile metFile (fun _ _ _ => rfl) staysFile, witnessed, PrunedValidator.pruned, PrunedValidator.joins,
  stands (safe histFile_ok) (CoinSets.free_of histFile_ok) PrunedValidator.pruned, ownedAll, coinsEmpty, coinsStep, constants,
  record_ok, again, one_ok, fixes, sweeps, heard, looks,
  total, scarce, fun _ => short_ex, fair, CoinSets.spends, CoinSets.undo, real_ok.1, real_ok.2, fun _ _ _ _ => decide_eq_true, ShownClauses.shows, ShownClauses.words, ShownClauses.ids, ShownClauses.surplus⟩
end PrimeDesign
#print axioms PrimeDesign.main
