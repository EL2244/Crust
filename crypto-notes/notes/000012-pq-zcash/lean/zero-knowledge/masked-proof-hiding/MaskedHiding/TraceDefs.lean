import Reproof.Model
/-! Traces.  Definitions only.  Lists are newest first; `fed` and `View` are defined with the model. -/
open Finset Classical
noncomputable section
namespace MaskedHiding
open Reproofs Law
variable {Msg C : Type}

/-- m_{≤ i} of the prover P fed the coins c_{< i} -/
def msgs (P : List C → Msg) (c : List C) : List Msg := P c :: fed P c

/-- messages and coins after n rounds against the strategy Γ; the prover stops at the first
prefix of coins outside Ps -/
def trace (Ps : List C → Prop) (P : List C → Msg) (Γ : List Msg → C) : ℕ → View Msg C
  | 0 => ([], [])
  | n + 1 => let v := trace Ps P Γ n
    if Ps v.2 then (P v.2 :: v.1, Γ (P v.2 :: v.1) :: v.2) else v

/-- ψ(x) is uniform given φ(x), for x drawn from μ -/
def UnifGiven {Ω A B : Type} [Finite B] [Nonempty B] (μ : Law Ω) (φ : Ω → A) (ψ : Ω → B) : Prop :=
  μ.map (fun x => (φ x, ψ x)) = (μ.map φ).bind fun a => (unif B).map fun b => (a, b)
end MaskedHiding
