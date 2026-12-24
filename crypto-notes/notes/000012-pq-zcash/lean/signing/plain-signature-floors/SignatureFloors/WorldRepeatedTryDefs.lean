-- Part of the proof for an arbitrary distribution of worlds (definitions in WorldExperimentDefs).
import SignatureFloors.WorldInvariantBounds
/-! Proof-internal statements, for `ForgerBoundSmallMsg`. -/
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors
variable {X Y M R0 R SK PK S : Type}
variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]
variable [Tilt R0 X Y]
namespace Scheme
variable (sc : Scheme X Y M R0 R SK PK S) {pa : Par}

def GdK (st : State X (Om X Y M R0 R pa)) (s : Fin pa.S) (ε : ℝ) (n : ℕ) (ω : (Om X Y M R0 R pa)) : Prop :=
  ∀ Ys : Finset X, Ys.card ≤ n →
    ∃ sk' c, ε ≤ sc.bet (sc.pkO ω) (sc.sig st s ω).2.2 (sc.Hv st s (sc.sig st s ω) ∪ Ys) sk' c
def E0 (η : ℝ) (ω : (Om X Y M R0 R pa)) : Prop := η / 2 ≤ sc.rho.E fun ρ => ind (sc.good ω ρ)

variable (pa)
structure IsCodeK (s : Fin pa.S) (c : Fin pa.np) (A0 κ Bx : ℝ) (cd : (Om X Y M R0 R pa) → Fam X → ℝ)
    (xx : (Om X Y M R0 R pa) → ℝ) : Prop where
  nonneg : ∀ ω τ, 0 ≤ cd ω τ
  sum_le : ∀ ω, ∑ τ, cd ω τ ≤ 1
  meas : ∀ τ ω ω', sc.Same0 (sc.St pa s) s c τ ω ω' → cd ω' τ = cd ω τ
  pos : ∀ ω, 0 < cd ω (sc.ClT (sc.St pa s) s c ω)
  xx0 : ∀ ω, 0 ≤ xx ω
  xxE : (sc.PO pa).E xx ≤ Bx
  len : ∀ ω, -Real.log (cd ω (sc.ClT (sc.St pa s) s c ω))
    ≤ A0 + (∑ i, ind (sc.fg s (c, i) ω)) * κ + xx ω

def LCodeScaledK : Prop := ∀ (s : Fin pa.S) (c : Fin pa.np) (a : ℝ), 0 < a → a ≤ 1 →
  ∃ cd xx, sc.IsCodeK pa s c (a * pa.d + 1)
    (pa.k * (Real.log (1 / a) + 2 + 2 * Real.log pa.S + Real.log (pa.S * pa.np * pa.k / pa.dl)))
    (pa.mp * pa.S * pa.k ^ 2 / (pa.np + 1) * Real.log (pa.S * (pa.k * pa.mp + 1) ^ 2)) cd xx

def LCodeK : Prop := ∀ (s : Fin pa.S) (c : Fin pa.np) (A0 κ Bx H η G z D : ℝ) (n : ℕ) cd xx,
  0 ≤ D → (∀ w, (Tilt.law : Law (R0 × (X → Y))).p w ≤ D * sc.WU.p w) →
  sc.IsCodeK pa s c A0 κ Bx cd xx → 0 < η → η ≤ 1 → 0 ≤ κ → 0 ≤ G → 96 * n ≤ η * pa.mp →
  2 * κ + G ≤ H + Real.log (η / 2) → η * pa.mp * (1 + pa.k) + A0 + z ≤ η * pa.mp * G / 48 →
  ((sc.PO pa).E fun ω => ind (sc.E0 η ω ∧ ¬ sc.GdK (sc.St pa s) s (Real.exp (-H)) n ω)) ≤
    Real.exp (-(η * pa.mp / 24))
      + 96 * (pa.mp * (pa.v * pa.nw / (pa.t + 1)) + ∑ i, sc.Hit (sc.St pa s) s (c, i)) / (η * pa.mp)
      + Bx / (η * pa.k * pa.mp) + Real.exp (-z) * D

def LRK : Prop := ∀ (s : Fin pa.S) (ε e1 : ℝ) (K Cap T0 : ℕ), ε = pa.ee → K * pa.q ≤ pa.d →
  0 < ε → ε ≤ 1 → 0 < e1 → 0 < Cap →
  pa.sz0 + (pa.t + pa.nw) * (pa.v + 1) ^ pa.k * pa.sz1 ≤ T0 →
  ∃ (A : PK → Early X Y M S) (succ : (Om X Y M R0 R pa) → ℝ),
    (∀ k, (A k).Plain ∧ (A k).Calls (pa.t + pa.nw) ((pa.t + pa.nw) * pa.v + T0 + Cap + K * pa.q)) ∧
    (∀ ω, 0 ≤ succ ω ∧ succ ω ≤ 1) ∧
    (∀ r0 f (ms : List M), ((Law.pi fun _ => sc.cellLaw pa.k).E fun c => succ (r0, f, c))
        - (ms.length + (pa.t + pa.nw)) * K / Fintype.card M
      ≤ sc.winEarly (sc.sk r0 f) (sc.pk r0 f) f (A (sc.pk r0 f)) ms) ∧
    ((sc.PU pa).E fun ω => ind (sc.GdK (sc.St pa s) s ε (K * pa.q) ω) * (1 - succ ω))
      ≤ (1 - ε) ^ K + K * pa.q * e1 + pa.d / (e1 * Cap)

/-- Mix over a coin i, then repeat n times. -/
def Rep : Prop := ∀ (I : Type) [Fintype I] (LI : Law I) (A : I → PK → Early X Y M S)
  (p : I → R0 → (X → Y) → ℝ) (Q0 qS v N T n : ℕ) (κ : ℝ), sc.Bounds Q0 qS v → 0 ≤ κ →
  (∀ i k, (A i k).Plain ∧ (A i k).Calls N T) → (∀ i r0 f, 0 ≤ p i r0 f ∧ p i r0 f ≤ 1) →
  (∀ i r0 f (ms : List M), p i r0 f - (ms.length + N) * κ
      ≤ sc.winEarly (sc.sk r0 f) (sc.pk r0 f) f (A i (sc.pk r0 f)) ms) →
  ∃ B : PK → Early X Y M S, (∀ k, (B k).Plain ∧ (B k).Calls (n * N) (n * (T + v))) ∧
    (sc.EW fun r0 f => 1 - (1 - LI.E fun i => p i r0 f) ^ n) - n * (n * N) * κ ≤ sc.adv B
end Scheme
end PlainSigFloors
