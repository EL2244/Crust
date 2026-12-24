import LayoutProtocol.ProtocolDefs
/-! Definitions for L5 (short salt key) of notes/short-proofs/proof-codecs-split-merge.md: the distribution of a
salted hash, and relative entropy. -/
open Finset
namespace ClaimLayer
/-- P_(T,u)(d): the law of h(s, u + T s) for uniform s, T s = cut(αs, …, α^m s), a = (α, u). -/
noncomputable def keyed {E V D : Type} [Field E] [Fintype E] [AddCommGroup V] {m : ℕ} (h : E × V → D)
    (cut : (Fin m → E) →+ V) (a : E × V) (d : D) : ℝ :=
  Pr fun s : E => h (s, a.2 + cut fun i => a.1 ^ ((i : ℕ) + 1) * s) = d

/-- Relative entropy in nats. -/
noncomputable def KL {D : Type} [Fintype D] (P Q : D → ℝ) : ℝ := ∑ d, P d * Real.log (P d / Q d)
end ClaimLayer
