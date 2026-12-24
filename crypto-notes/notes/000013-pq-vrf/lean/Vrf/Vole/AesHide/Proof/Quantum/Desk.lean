import Vrf.Math.Late.Main
import Vrf.Vole.Proof.Val
import Vrf.Vole.Statement.QuantumHide
/-! # Desks whose tables form a group

A request reads the table and multiplies it from the left. A hidden move multiplies it from the right. -/
noncomputable section
namespace Vrf.Vole.Moves
open Classical Common Nizk Qrom
open scoped ENNReal
variable {G Z St Pf A Ω α : Type} {RG : G → Type} {V : Z → Type} (side : Table RG) (tab : Ω → Table V)

/-- Queries read the table. The first request for s runs K s, and later ones get the same reply. -/
def stand (rep : A → Option Pf) (K : St → Ω → PMF (A × Ω)) :
    (c : Ask G Z St Unit) → List (St × A) × Ω → PMF (c.Reply RG V Pf × List (St × A) × Ω)
  | .other x, t => .pure (side x, t)
  | .hash z, t => .pure (tab t.2 z, t)
  | .prove s _, t => (t.1.find? fun y => decide (y.1 = s)).elim ((K s t.2).map fun r => (rep r.1, (s, r.1) :: t.1, r.2))
      fun y => .pure (rep y.2, t)
variable [Fintype Ω] [Nonempty Ω]
def played (rep : A → Option Pf) (K : St → Ω → PMF (A × Ω)) (p : Asker RG V St Unit Pf α) : PMF (α × List (St × A) × Ω) :=
  (unif Ω).bind fun u => lawWith (stand side tab rep K) p ([], u)
def wins (K : St → Ω → PMF (Option Pf × Ω)) (p : Asker RG V St Unit Pf Prop) : ℝ :=
  (mean (played side tab id K p) fun r => ind r.1).toReal
end Vrf.Vole.Moves

namespace Vrf.Vole.Moves
open Classical Common Nizk Qrom
open scoped ENNReal
variable {Z A Ω : Type} {V : Z → Type} [Group Ω] (tab : Ω → Table V)
/-- One call gives an entry of ρ u. -/
def Local : Prop := ∀ ρ z, ∃ f : Prog Z V (V z), Reads Qrom.all Qrom.all f 1 ∧ ∀ u, val (tab u) f = tab (ρ * u) z
/-- F reads r entries at most, and multiplies the table from the left. -/
def Moves (r : ℕ) (F : Ω → PMF (A × Ω)) : Prop :=
  ∃ L : Prog Z V (A × Ω), Law.Calls Qrom.all L r ∧ ∀ u, F u = (fixed (tab u) L).map fun y => (y.1, y.2 * u)

/-- **One hidden move for each request.** A request with uses s draws x, and on the right the table moves by a draw of a x. -/
def Step : Prop := ∀ (G Z St Pf X Ω : Type) (RG : G → Type) (V : Z → Type) [∀ g, Nonempty (RG g)] [∀ z, Nonempty (V z)] [Group Ω]
  [Fintype Ω] (side : Table RG) (tab : Ω → Table V) (μ : PMF X) (a : X → PMF Ω) (uses : St → Prop)
  (L : St → X → Ω → PMF (Option Pf × Ω)) (L₀ : St → Ω → PMF (Option Pf × Ω)) (p : Asker RG V St Unit Pf Prop) (j q d h n r : ℕ) (ε : ℝ),
  0 ≤ ε → Local tab → (∀ s x, Moves tab r (L s x)) → (∀ s, Moves tab r (L₀ s)) → Vole.Plays j q d h n p →
  (∀ u z, mean μ (fun x => mean (a x) fun ρ => ind (tab (u * ρ) z ≠ tab u z)) ≤ .ofReal ε) →
  |wins side tab (fun s u => if uses s then μ.bind fun x => L s x u else L₀ s u) p -
    wins side tab (fun s u => if uses s then μ.bind fun x => (a x).bind fun ρ => L s x (u * ρ) else L₀ s u) p| ≤
    √(Core.work (j * q) d (h + n * r : ℕ) * (n * ε))
/-- Kernels that are within η of each other at each table. -/
def Close : Prop := ∀ (G Z St Pf Ω : Type) (RG : G → Type) (V : Z → Type) [Fintype Ω] [Nonempty Ω] (side : Table RG) (tab : Ω → Table V)
  (K K' : St → Ω → PMF (Option Pf × Ω)) (p : Asker RG V St Unit Pf Prop) (n : ℕ) (η : ℝ), 0 ≤ η →
  Law.Calls (· matches .prove ..) p n →
  (∀ s u (ψ : Option Pf × Ω → ℝ≥0∞), (∀ y, ψ y ≤ 1) → mean (K s u) ψ ≤ mean (K' s u) ψ + .ofReal η) →
  |wins side tab K p - wins side tab K' p| ≤ n * η
end Vrf.Vole.Moves
