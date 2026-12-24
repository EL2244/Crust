import Vrf.Qrom.Statement.Keyed
import Quantum.Proof.BaseMean
/-! # The core claim on trees

The side world is a host `g` that holds its tables. `run` is Born's quadratic form for one family and one secret. -/
noncomputable section
namespace Vrf.Qrom.Keyed
open Classical Common Quantum
open scoped ENNReal
variable {K Sec T G α σ : Type} {M : K → Type} {U : T → Type} {RG : G → Type} {S : Regs}
variable [Fintype K] [∀ k, Fintype (M k)] [∀ k, AddCommGroup (M k)] (ν : PMF Sec) (test : Option Sec → (x : T) → U x)
  (g : (x : G) → σ → PMF (RG x × σ))

/-- Families of permutations. -/
abbrev Fam (M : K → Type) := ∀ k, Equiv.Perm (M k)
/-- The log after a batch. -/
abbrev Log.push (l : Log M Sec) {n : ℕ} (c : Fin n → Req M Sec) (y : ∀ i, M (c i).key) : Log M Sec :=
  l ++ List.ofFn fun i => ⟨c i, y i⟩
/-- The game's host on top of the side host. -/
def ans (real : Bool) (P : Fam M) (s : Sec) : (x : Call M Sec T G) → Log M Sec × σ → PMF (x.Reply U RG × Log M Sec × σ)
  | .fwd k a, u => .pure (P k a, u)
  | .inv k b, u => .pure ((P k).symm b, u)
  | .test x, u => .pure (test (if real then some s else none) x, u)
  | .keyed _ c, u => (if real then .pure fun i => (c i).turn s (P _ ((c i).z s)) + (c i).lam s else unif (∀ i, M (c i).key)).map
      fun y => (y, u.1.push c y, u.2)
  | .side x, u => (g x u.2).map fun r => (r.1, u.1, r.2)
/-- The weight of the event `V`. -/
def run (V : α × Sec × Log M Sec → Prop) (real : Bool) (P : Fam M) (s : Sec) (t : Tree S (Call M Sec T G) (Call.Reply U RG) α)
    (ψ : S.Basis → ℂ) (u : Log M Sec × σ) : ℝ≥0∞ :=
  t.form (ans test g real P s) (value (ans test g real P s)) (fun r => if V (r.1, s, r.2.1) then 1 else 0) ψ u

def Core : Prop := ∀ (K Sec T G α σ : Type) (M : K → Type) (U : T → Type) (RG : G → Type) (S : Regs) [Fintype K]
  [∀ k, Fintype (M k)] [∀ k, AddCommGroup (M k)] (ν : PMF Sec) (test : Option Sec → (x : T) → U x)
  (g : (x : G) → σ → PMF (RG x × σ)) (a : G → Bool) (t : Tree S (Call M Sec T G) (Call.Reply U RG) α) (ψ : S.Basis → ℂ)
  (w : σ) (q d h b Q : ℕ) (ε t₁ t₂ : ℝ) (μ : ℝ≥0∞) (V : α × Sec × Log M Sec → Prop), Still a g → 0 ≤ ε → 0 < t₁ → 0 < t₂ →
  2 * .ofReal ε ≤ μ → (∀ x, ν.toOuterMeasure {s | test (some s) x ≠ test none x} ≤ μ) →
  t.Caps Call.counted (Reads (Call.oracle a) Call.counted · 1) q d h → Law.Calls Call.batch t.skel b →
  ∑' s, ν s * ∑' P, unif (Fam M) P * run test g (fun r => V r ∧ ¬ Bad ν Q ε r.2.1 r.2.2) false P s t ψ ([], w) ≤
    ∑' s, ν s * ∑' P, unif (Fam M) P * run test g V true P s t ψ ([], w) +
      (d * .ofReal t₁ + b * .ofReal t₂ + q * (4 * μ * .ofReal (1 / (4 * t₁)) + 8 * .ofReal ε * .ofReal (1 / (4 * t₂))) +
        h * μ + Q * (2 * .ofReal ε)) * .ofReal (mass ψ)
end Vrf.Qrom.Keyed
