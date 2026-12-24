import Mathlib
/-!
# OR circuits, labelings and searches (Section 8.3)

This is the language in which the two halves of the proof meet. A short refutation gives a search that finds a fault in
every labeling, and the liar writes a labeling in which it finds none.
-/
namespace RandomFrege
variable {V G α : Type}

/-- A constant, a variable or a gate. With the sign `false` it is negated. -/
inductive Wire (V G : Type)
  | const (b : Bool)
  | var (v : V) (sign : Bool)
  | gate (g : G) (sign : Bool)

/-- Constants and variables have level `0`, and the gate `g` has level `rank g + 1`. -/
def Wire.level (rank : G → ℕ) : Wire V G → ℕ
  | .gate g _ => rank g + 1
  | _ => 0

/-- A circuit of OR gates, each with an ordered list of inputs from lower levels. -/
structure OrCircuit (V G : Type) where
  inputs : G → List (Wire V G)
  rank : G → ℕ
  below : ∀ g, ∀ e ∈ inputs g, e.level rank ≤ rank g

/-- There are at most `N` gates, each of fan-in at most `K` and level at most `L`. -/
structure OrCircuit.Bounded [Fintype G] (Γ : OrCircuit V G) (N K L : ℕ) : Prop where
  size : Fintype.card G ≤ N
  fanIn : ∀ g, (Γ.inputs g).length ≤ K
  levels : ∀ g, Γ.rank g < L

theorem OrCircuit.Bounded.level_le [Fintype G] {Γ : OrCircuit V G} {N K L : ℕ} (h : Γ.Bounded N K L) :
    ∀ e : Wire V G, e.level Γ.rank ≤ L
  | .const _ | .var _ _ => Nat.zero_le _
  | .gate g _ => h.levels g

/-- The fan-in `K` that goes with the width `k`: the fourth root of `2ᵏ`, rounded down. -/
def fanInFor (k : ℕ) : ℕ := Nat.nthRoot 4 (2 ^ k)

theorem two_pow_le_fanInFor (k : ℕ) : 2 ^ (k / 4) ≤ fanInFor k := by
  rw [fanInFor, Nat.le_nthRoot_iff four_ne_zero, ← pow_mul]
  exact Nat.pow_le_pow_right two_pos (by omega)

theorem fanInFor_lt_two_pow (k : ℕ) : fanInFor k < 2 ^ (k / 4 + 1) := by
  rw [fanInFor, Nat.nthRoot_lt_iff four_ne_zero, ← pow_mul]
  exact Nat.pow_lt_pow_right one_lt_two (by omega)

/-- A bit for each variable and for each gate. -/
structure Labeling (V G : Type) where
  var : V → Bool
  gate : G → Bool

def Labeling.value (ℓ : Labeling V G) : Wire V G → Bool
  | .const b => b
  | .var v sign => ℓ.var v == sign
  | .gate g sign => ℓ.gate g == sign

/-- The bit of the gate is the OR of the values of its inputs. -/
def OrCircuit.Correct (Γ : OrCircuit V G) (ℓ : Labeling V G) (g : G) : Prop := ℓ.gate g = (Γ.inputs g).any ℓ.value

/-- The answer to a query: the bit of the gate, and the position of its first true input (the number of inputs if there
is none). -/
def OrCircuit.answer (Γ : OrCircuit V G) (ℓ : Labeling V G) (g : G) : Bool × ℕ := (ℓ.gate g, (Γ.inputs g).findIdx ℓ.value)

/-- A decision tree of queries, with outputs in `α`. -/
inductive Search (G α : Type)
  | output (a : α)
  | query (g : G) (next : Bool × ℕ → Search G α)

namespace Search

/-- The search makes at most `t` queries. -/
inductive Within : ℕ → Search G α → Prop
  | output {t a} : Within t (output a)
  | query {t g next} : (∀ answer, Within t (next answer)) → Within (t + 1) (query g next)

/-- The output on a labeling. -/
def run (Γ : OrCircuit V G) (ℓ : Labeling V G) : Search G α → α
  | output a => a
  | query g next => (next (Γ.answer ℓ g)).run Γ ℓ

/-- Every gate that is queried on this labeling is correct. -/
def MeetsNoLie (Γ : OrCircuit V G) (ℓ : Labeling V G) : Search G α → Prop
  | output _ => True
  | query g next => Γ.Correct ℓ g ∧ (next (Γ.answer ℓ g)).MeetsNoLie Γ ℓ

end Search
end RandomFrege
