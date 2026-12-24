import NodeHiding.ViewDefinitions
/-! The sampler in sending order, as a prover without a table. Definitions. -/
open Finset Classical Polynomial
noncomputable section
namespace NodeHiding
open Reproofs Law MaskedHiding
variable {K F : Type} [Field K] [Field F] [Algebra K F] (S : Setup K F) (P : Circ F)
local notation "ι" => algebraMap K F

/-- All elements up to E₂ (q.2) are drawn; f₁[96] and the values of Ĝ solve the equations. -/
def simv (x : Fin 8 → K) (c : ℕ → Coin F) (q : Core K F × F) : Vw K F :=
  let f1 : Fin k0 → F := q.1.1 + fun p : Fin k0 => if (p : ℕ) = 96 then (q.1.2.2.2.1
    + lam3 c * runc S P x c q.1.2.2.1 (nat q.1.2.1) + lam3 c ^ 2 * q.2 - dot (W1 S P c) (nat q.1.1)) / W1 S P c 96 else 0
  ⟨q.1.2.2.1, q.1.2.1, q.1.2.2.2.1, q.2, f1, fun j => (c 41).t.elim 0 fun t => (fill S P x c t (f1, q.1.2)).U j⟩
def simP (x : Fin 8 → K) (q : Core K F × F) (cs : List (Coin F)) : Vw K F := part cs.length (simv S P x (feed cs) q)
end NodeHiding
