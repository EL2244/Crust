import Ledger.Games
import Ledger.ForgeryBound
/-! The table of games and forgeries -/
namespace PrunedLedger.LedgerResults
variable {P : Params} (H : Hash Nat) (S : Scheme Nat)
/-- a win in a row of the table gives a break or a forgery -/
theorem game_win_forgery (hP : P.Ok) (hS : S.Correct) (a : Out) : UpTo H (a.calls P H S)
    (a.Legal P H S → a.Wins P H S → ¬ NoForgery H S a.runs a.o.2.1 a.X) := upTo_iff.2 (games hP hS a)
open Forge in
/-- for uniform seeds a forgery has probability at most U(ε1 + ε2) -/
theorem forgery_chance {U n : Nat} [NeZero n] (A : (Fin U → Nat × Nat) → Adv U) (ε1 ε2 : ℚ)
    (h1 : ∀ i, advEuf P H S A n i ≤ ε1) (h2 : ∀ i, advPrf P H S A n i ≤ ε2) :
    (pr fun sk : Fin U → Fin n => forges P H S sk (A fun a => hostKeys H S (sk a)) [] []) ≤ U * (ε1 + ε2) :=
  forgery_bound P H S A h1 h2
end PrunedLedger.LedgerResults
