import CommitFirst.HashOracleLayer
/-! All pairs that a run asks, oldest first. -/
namespace CommitFirst.ByteVerifier
def OP.trace {α : Type} (G : In → Out) : OP α → List (In × Out)
  | .ret _ => []
  | .ask z k => (z, G z) :: (k (G z)).trace G
end CommitFirst.ByteVerifier
