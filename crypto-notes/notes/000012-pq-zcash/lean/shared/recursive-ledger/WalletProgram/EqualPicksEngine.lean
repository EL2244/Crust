import WalletProgram.ServerBlindness
import WalletProgram.RunUniverse
/-! What equal picks need of the engine. -/
namespace LedgerRules.ConsentProgram
open LedgerRules.HushGames (Univ Net)
variable {N : Net} {E : Env} {L : Link N E} (U : Univ L.prog) (B : LawB L)
def TrueM (m : List N.Hdr × L.Em) : Prop := U.msg (.eng m.2) ∧ ∀ y ∈ m.1, ∃ b c, U.ch (b :: c) ∧ N.hdr b = y
/-- Gd: the engine's files are those of a true chain, whose tip is top -/
structure LawEn where
  (Gd : B.Ep → Prop) (top : B.Ep → E.I)
  (new : ∀ b, Gd (B.ε (L.boot b L.adv0))) (boot : ∀ b e, Gd e → Gd (B.boot b e)) (start : ∀ e t i, Gd e → Gd (B.start e t i))
  lane : ∀ e t m, Gd e → (∀ u ∈ m, TrueM U u) → let y := B.lane e t m; Gd y.1 ∧ (y.2.2.getLast?.map fun z => (E.hd z.2.1).1).getD (top e) = top y.1
  park : ∀ e e', Gd (B.ε e) → Gd (B.ε e') → top (B.ε e) = top (B.ε e') → ∀ pf pf', E.parked (L.ora e [] [] pf) = E.parked (L.ora e' [] [] pf')
end LedgerRules.ConsentProgram
