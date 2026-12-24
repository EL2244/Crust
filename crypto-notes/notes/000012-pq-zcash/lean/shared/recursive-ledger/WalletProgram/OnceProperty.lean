import WalletProgram.OnceGame
import WalletProgram.ConsentGame
/-! The once property. -/
namespace LedgerRules.ConsentProgram
open LedgerRules.HushGames
variable {N : Net} {E : ConsentProgram.Env} {L : Link N E} {S : Read (N := N) (E := E)} {U : Univ L.prog} {G : HushGames.Env N} {w : World L.prog}
theorem once_game (Λ : Laws L S U G) (Sg : LawS S U G) (O : LawO L S U G Λ.A) (Nm : LawN U G) (qu : LawQuo L S U G) (sa : ∀ p x, E.aid (E.same p x) = E.aid x) (f : G.wf = true) (a : Play U G w) : .once ∉ w.alarm :=
  once_of Λ Sg O Nm (consP Λ qu sa) (fun k l _ => KC.arm k l) f a
end LedgerRules.ConsentProgram
#print axioms LedgerRules.ConsentProgram.once_game
