import NodeStrings.Code.Node
/-! What the node's proofs owe each other. -/
namespace ByteValidator.NodeStrings
/-- V's state and all strings ever written. -/
def trace {X : Type} (M : Mods X) (c : Cfg) (nf : Nets X) (g : Log) (bs : List Str) := (boot c g).bind (bs.foldlM (step M c nf g))
/-- Blocks held read no branch and no stop that is not announced. -/
def LaterI : Prop := ∀ (y : Ghost) δ b f p g, let z := y.next (.load b f p); y.May δ (.load b f p) → ((Raws.of y.fl).check y.c g).isSome → ((Raws.of z.fl).check z.c g).isSome →
  trace theM z.c (Raws.of z.fl).load g y.bs = trace theM y.c (Raws.of y.fl).load g y.bs
end ByteValidator.NodeStrings
