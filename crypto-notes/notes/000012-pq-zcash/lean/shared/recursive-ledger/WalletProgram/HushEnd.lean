import WalletProgram.GameEnds
import WalletProgram.LinkHush
/-! HUSH, up to RestH: words that no call names (windows across fields, signature bytes). -/
variable [WalletNet.Prims]
namespace WalletNet.PlanLaws
open LedgerRules LedgerRules.ChainCircuits LedgerRules.HushGames LedgerRules.HushGames.OnceLinks LedgerRules.Safe List
theorem hush_end {cf X pk h} (r : Ready cf X pk h) (st) {G ms w} (f : G.wf) (u : run (P := (linkK cf X st).prog) G ms = some w) (a : .hush ∈ w.alarm) (e : RestH G (.of G ms)) :
    (netW cf X).clash (Cs.join [callsK (specK r.off) r.F G (.of G ms), hushC (specK r.off) G (.of G ms)]).list := Classical.byContradiction fun n =>
  have g := good_of (by rw [r.dok.z]; rfl) (Cs.Wf.join (by simp [calls_wf fun t => (r.quadSetup.tie.tg t).a, hush_wf])) n
  hush (law_hush r.dok r.dq r.off (of_in G ms) g (Cs.Sub.rfl.of_join (.head _)) (Cs.Sub.rfl.of_join (.tail _ (.head _))) e) f (play_of ms.reverse (by simp) (by simpa using u)) a
end WalletNet.PlanLaws
#print axioms WalletNet.PlanLaws.hush_end
