import WalletProgram.OnceHostStep
import WalletProgram.QuietLaws
import WalletProgram.QuietPairClauses
/-! QUIET: what the program's step leaves for the reading of requests, forms and jobs. -/
namespace LedgerRules.ConsentProgram
open LedgerRules.HostCore List
open LedgerRules.HushGames (World Univ Chain Cfg Net mined Ap WInv Le HE Drew CI Book Pre sigOk)
variable {N : Net} {E : Env} {L : Link N E} (S : Read (N := N) (E := E)) (U : Univ L.prog) (G : HushGames.Env N)
abbrev Bx (w : World L.prog) (z : N.I × N.I) : Prop := sigOk G w [z] = true
/-- the pack behind a released form -/
def Snd (w : World L.prog) {g} (h : Host L g) (f : N.Form) : Prop := ∃ k ∈ h.s.sig.kv, ∃ (q : E.Q) (wi fm an sg fee pv : _), f = L.form wi ∧ q.id ∈ h.s.sig.pl ∧ (L.env g).known (k.2.1.chain.length + 1) = true ∧ k.2.1.due q = true ∧
  E.may q.plan q.first k.2.1.chain.length an = true ∧ E.leave k.2.1.chain.length q.plan pv an = true ∧ an ≠ 0 ∧ k.2.1.ancs[an - 1]? = some (E.anc fm) ∧
  Prv L S U k.1 q.plan sg fee an fm ∧ Sgd L U (Bx G w) k.1 q.plan sg ∧ E.is wi fm = true ∧ Wire L S U (Bx G w) k.1 (U.plan k.1) wi
end LedgerRules.ConsentProgram
