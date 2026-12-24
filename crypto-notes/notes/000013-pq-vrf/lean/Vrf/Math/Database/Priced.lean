import Vrf.Math.Database.Statement
/-! # The database lemma with a price on steps

The chance that a step wins is paid by the growth of a cost of the state, and the bound reads the mean cost at the end of
the run. The form with m steps of chance ε is the case where the cost is ε times the steps so far. The constant of a
quantum query is any κ from 4 on. The cost and the constant 4 are derived here. -/
noncomputable section
namespace Vrf.Database
open Classical Common Quantum Quantum.Textbook
open scoped ENNReal
variable {X Y K B σ ι Q α : Type} {R : Q → Type} [Fintype Y] [Nonempty Y] (Γ : Game X Y K B σ ι)

/-- Ok with no bound on steps. The cost starts at 0, and a step raises its mean by at least the chance that it wins. -/
structure Game.Priced (N : ℕ) (δ η : ℝ) (cost : σ → ℝ≥0∞) : Prop where
  ok : Γ.Ok N δ η 1
  free : ∀ s ∈ Γ.start.support, cost s = 0
  rises : ∀ s k, cost s ≤ ∑' b, Γ.draw s k b * cost (Γ.next s k b)
  pays : ∀ s D k, Table D → D.card ≤ N → ¬ Γ.wins s D →
    .ofReal (pr (Γ.draw s k) fun b => Γ.wins (Γ.next s k b) D) + cost s ≤ ∑' b, Γ.draw s k b * cost (Γ.next s k b)
/-- The mean cost of the last state, in the run that chance reads. -/
def spent (P : σ → Prog (Call X K) (Call.Reply Y B) Unit) (cost : σ → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' u, (random do let s ← sample Γ.start; Prod.snd <$> (P s).serve (answer Γ) (s, ∅)) u * cost u.1
/-- Resists, with the bound c on the mean cost in place of a count of steps. -/
def Pays (o : Q → Bool) (p : Prog Q R α) (n N J top : ℕ) (δ η c e e' : ℝ) : Prop :=
  ∀ (X Y K B σ ι : Type) [Fintype Y] [Nonempty Y] [Fintype ι] (Γ : Game X Y K B σ ι)
    (H : σ → Relay R (Call.Reply (X := X) (K := K) Y B)) (cost : σ → ℝ≥0∞),
    Γ.Priced N δ η cost → Fintype.card ι ≤ J → Γ.top = top →
    (∀ s, (H s).Fits o (· matches .ask _) (fun c => !c matches .step _) p 1 n) →
    let P s := (fun _ => ()) <$> (H s).run p
    spent Γ P cost ≤ .ofReal c → chance Γ P Γ.wins ≤ e ∧ chance Γ P Γ.Heavy ≤ e'
def CountedPays : Prop := ∀ (Q α : Type) (R : Q → Type) o (p : Prog Q R α) (q n J top : ℕ) (δ η c : ℝ),
  Law.Calls o p q → 0 ≤ δ → 0 ≤ η → 0 ≤ c → let N := q + n; let b := J * (N.choose top * η ^ top)
  Pays o p n N J top δ η c (N * δ + c + b) b
def QuantumPays : Prop := ∀ (Q α : Type) (R : Q → Type) (A : Attacker Unit Q R α) o (q d h n J top : ℕ) (κ δ η c : ℝ),
  A.Caps o 1 q d h → 4 ≤ κ → 0 ≤ δ → 0 ≤ η → 0 ≤ c → let N := q + h + n; let b := √J * (N.choose top * √(κ * η) ^ top)
  Pays o (A.shadow ()) n N J top δ η c ((N * (√(κ * δ) + b) + √c) ^ 2) (b ^ 2)
/-- The quantum bound of Claim with 4 in place of 10, at any top. -/
def Sharp : Prop := ∀ (Q α : Type) (R : Q → Type) (A : Attacker Unit Q R α) o (q d h n m J top : ℕ) (δ η ε : ℝ),
  A.Caps o 1 q d h → 0 ≤ δ → 0 ≤ η → 0 ≤ ε → let N := q + h + n; let b := √J * (N.choose top * √(4 * η) ^ top)
  Resists o (A.shadow ()) n m N J top δ η ε ((N * (√(4 * δ) + b) + √(m * ε)) ^ 2) (b ^ 2)
def PricedClaim : Prop := CountedPays ∧ QuantumPays
end Vrf.Database
