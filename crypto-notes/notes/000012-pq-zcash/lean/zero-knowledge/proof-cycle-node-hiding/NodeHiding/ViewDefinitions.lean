import NodeHiding.IopDefinition
/-! The uniform part of the view, the two equations, the sampler. Definitions. -/
open Finset Classical Polynomial
noncomputable section
namespace NodeHiding
open Reproofs Law MaskedHiding
variable {K F : Type} [Field K] [Field F] [Algebra K F] (S : Setup K F) (P : Circ F)
local notation "ι" => algebraMap K F

/-- f₁, s', the padded elements, E₀, the values of the 52 rows at the 48 points -/
abbrev Core (K F : Type) := (Fin k0 → F) × (Fin 64 → F) × (Pad → F) × F × (Fin 48 → Fin 52 → K)
def core (v : Vw K F) : Core K F := (v.f1, v.s, v.m, v.E0, fun j => (v.U j).1)

/-- where the prover stops, read off the coins of the cut trace -/
def stopAt (cs : List (Coin F)) : ℕ :=
  if cs.length < 43 ∧ InLive S cs then (if cs.length = 23 then 33 else 41) else cs.length

variable (x : Fin 8 → K) (c : ℕ → Coin F) (t : Fin 48 ↪ Fin n0)
/-- the verifier's equations -/
def Eq1 (v : Vw K F) : Prop :=
  dot (W1 S P c) (nat v.f1) = v.E0 + lam3 c * runc S P x c v.m (nat v.s) + lam3 c ^ 2 * v.E2
def Eq2 (v : Vw K F) : Prop := ∀ j,
  hatF S (nat v.f1) (t j) = lam3 c * (v.U j).2 + ∑ ν : Fin 52, eqn 6 (ϑ c) ν * ι ((v.U j).1 ν)

/-- the rest of the view, solved from the equations; no table is read -/
def fill (q : Core K F) : Vw K F where
  f1 := q.1
  s := q.2.1
  m := q.2.2.1
  E0 := q.2.2.2.1
  E2 := (dot (W1 S P c) (nat q.1) - q.2.2.2.1 - lam3 c * runc S P x c q.2.2.1 (nat q.2.1)) / lam3 c ^ 2
  U j := (q.2.2.2.2 j, (hatF S (nat q.1) (t j) - ∑ ν : Fin 52, eqn 6 (ϑ c) ν * ι (q.2.2.2.2 j ν)) / lam3 c)
def sampler [Finite K] [Finite F] : Law (Vw K F) := (unif (Core K F)).map (fill S P x c t)
end NodeHiding
