import EvaluationWithoutOT.Sessions.Oracle
import EvaluationWithoutOT.OneOracle.Goals

/-! # Attacks that work whatever part of the oracle has been given away -/

namespace EvaluationWithoutOT
open Shared

variable {Addr Req Ans : Type} (S : ℕ → Service Addr Req Ans) (allowed : Set (Query Req))

/-- The queries whose request, if they have one, is in `ok`. -/
def requests (ok : ℕ → Set Req) : Set (Query Req) := {q | ∀ H shown r, q = .ask H shown r → r ∈ ok H.κ}

/-- A record of the given kind can be made at polynomial cost under every source, for dialogues that ask only `allowed`
queries. The cost does not grow with the number of cells that the source has fixed. -/
def Records
    (kind : Law (Query Req → Answer Ans) → Set (Query Req) → ℕ → Set (Query Req) → ℕ → Prop) : Prop :=
  ∃ q, PolyBounded q ∧ ∀ t μ known, IsSpreadSource S (q t) μ known →
    kind (μ.map (oracle S)) (allowed ∩ cheap S t) t (cheap S (q t)) (q t)

/-- Under every source, the goal can be met on average at polynomial cost. -/
def Attackable (G : Goal) : Prop :=
  ∃ q, PolyBounded q ∧ ∀ t μ known, IsSpreadSource S (q t) μ known →
    ∀ π : QueryProtocol (Query Req) (Answer Ans) Bool, π.Within (allowed ∩ cheap S t) t →
      G.OnAverage (μ.map (oracle S)) π (cheap S (q t)) (q t)

end EvaluationWithoutOT
