import RedrawFloors.FloorStatements
/-!
# The plain game
A plain forger never calls Sample, so the oracle is fixed.
-/
open scoped Classical
noncomputable section
namespace PlainSigFloors
variable {X Y M R0 R SK PK S : Type}

def Late.Plain : Late X Y M S → Prop
  | .giveup => True
  | .out _ _ => True
  | .query _ k => ∀ y, (k y).Plain
  | .sample _ _ => False
  | @Late.coin _ _ _ _ _ _ _ k => ∀ ω, (k ω).Plain

def Early.Plain : Early X Y M S → Prop
  | .late a => a.Plain
  | .query _ k => ∀ y, (k y).Plain
  | .sign _ k => ∀ s, (k s).Plain
  | @Early.coin _ _ _ _ _ _ _ k => ∀ ω, (k ω).Plain

/-- Pr[alpha_w ≥ η]. -/
def Scheme.prGoodWorld [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]
    (sc : Scheme X Y M R0 R SK PK S) (η : ℝ) : ℝ :=
  sc.EW fun r0 f => ind (η ≤ sc.rho.E fun ρ => ind (sc.Acc r0 f ρ f))

def kP (q v : ℕ) (η Λ : ℝ) : ℕ := ⌈4 / η * (v * Real.log (1 + q / v) / Λ + 1)⌉₊
def PP (Q0 q v : ℕ) (η δ Λ : ℝ) : ℝ := q * kP q v η Λ * (Λ + Real.log (1 + Q0)) / (η * δ)

end PlainSigFloors
