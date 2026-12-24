import ShannonKEM.Quantum.Simulation.Knowledge
import ShannonKEM.Quantum.Simulation.LookUp
/-!
# Functions that the solver can evaluate in both ways

The attacker queries the hash function classically and in superposition, so the solver needs a classical
circuit and a gadget.
-/
noncomputable section
namespace ShannonKEM.KEM.Simulation
open Classical Sum Function
variable {Ω ι κ μ : Type}

/-- Bounds the number of positions of a string. -/
macro "count_positions" : tactic =>
  `(tactic| ((try simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]) <;> omega))

/-- With the knowledge `K`, a gadget of `g` gates in `d` layers applies the sign `(-1)^⟨y, F x⟩`. A classical
program computes `F`, with 2048 steps for each layer. -/
structure Answers [Fintype κ] (R : Ω → RandomFunction) (K : Set (Item Ω)) (g d : ℕ)
    (F : Ω → Bits ι → Bits κ) : Prop where
  gadget : ∃ φ, Signs (W := BitsIn K) g d φ ∧
    ∀ ω x y, φ (R ω) (fun w => w.1 ω) (x ⧺ y) = ∑ o, y o * F ω x o
  circuit : Evaluates R K (2048 * d) F

variable {R : Ω → RandomFunction} {K : Set (Item Ω)}

theorem Gadget.mono {W : Type} {g g' d d' : ℝ} {f : RandomFunction → Bits W → Bits ι → Bits κ} {φ}
    (h : Gadget g d f φ) (gates : g ≤ g') (depth : d ≤ d') : Gadget g' d' f φ :=
  h.congr gates depth (fun _ _ _ _ => rfl) fun _ _ _ => rfl

theorem evaluates_pad [Fintype ι] [Fintype κ] (e : ι ↪ κ) :
    Evaluates R K 4096 fun _ (x : Bits ι) => extend e x (0 : Bits κ) := by
  refine fun _ _ _ hx => (hx.append (.const (0 : Bits κ))).select (by omega) fun k => ?_
  by_cases used : ∃ i, e i = k
  · obtain ⟨i, rfl⟩ := used
    exact ⟨inl i, fun _ => (e.injective.extend_apply _ _ i).symm⟩
  · exact ⟨inr k, fun _ => (extend_apply' _ (0 : Bits κ) k used).symm⟩

/-- The two constants are among the known bits. -/
def HasConstants (K : Set (Item Ω)) : Prop := ∀ b : Bit, Item.bit (fun _ => b) ∈ K

theorem HasConstants.bits (h : HasConstants K) {ι : Type} (x : Bits ι) : bitsOf (fun _ => x) ⊆ K :=
  bitsOf_subset.2 fun _ => h _

end ShannonKEM.KEM.Simulation
