import Standards.Rfc8554Second.Agree
import Theorems.Rfc8554

namespace Standards.Rfc8554Second.Agree

theorem HSS.SigSize (top : Rfc8554.HSS.Level) (lower : List Rfc8554.HSS.Level) :
    Rfc8554Second.HSS.SigSize (level top) (lower.map level) = Rfc8554.HSS.SigSize top lower := by
  induction lower generalizing top with
  | nil => rfl
  | cons P lower ih =>
    rw [Rfc8554.HSS.SigSize, ← ih]
    simp only [Rfc8554Second.HSS.SigSize, List.map_cons, List.sum_cons]
    show 4 + top.sigSize + (24 + P.lms.m + P.sigSize + _) = _ + (4 + P.sigSize + _)
    omega

end Standards.Rfc8554Second.Agree
