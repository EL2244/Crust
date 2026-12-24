import TwoSource.Approximation

/-!
# Layered NOR circuits, and the hypotheses of Theorem 8.2 (Section 8.1)
-/

noncomputable section

namespace TwoSource

/-- **Definition 8.1.** A layered NOR circuit whose inputs are random variables on `Ω`. A node is an element of `V`
together with a height. -/
structure NorCircuit (V Ω : Type) where
  /-- The good nodes of each height: the good inputs at height 0, and the gates above. Any other node is a bad
  input. -/
  good : ℕ → Set V
  /-- `children i v` are the children, of height `i`, of the gate `v` of height `i + 1`. -/
  children : ℕ → V → Finset V
  /-- The event that a node has the value 1. -/
  value : ℕ → V → Ω → Prop
  nor : ∀ i, ∀ v ∈ good (i + 1), ∀ ω, value (i + 1) v ω ↔ ∀ c ∈ children i v, ¬value i c ω

variable {V Ω : Type}

/-- The events that are conjunctions of at most `w` members of `𝓛`. -/
def conjunctions (𝓛 : Set (Ω → Prop)) (w : ℕ) : Set (Ω → Prop) :=
  {E | ∃ l : List (Ω → Prop), l.length ≤ w ∧ (∀ F ∈ l, F ∈ 𝓛) ∧ ∀ ω, E ω ↔ ∀ F ∈ l, F ω}

namespace NorCircuit

variable (C : NorCircuit V Ω)

/-- The node `c` of height `i` is a child of two gates. -/
def IsShared (i : ℕ) (c : V) : Prop :=
  ∃ v ∈ C.good (i + 1), ∃ v' ∈ C.good (i + 1), v ≠ v' ∧ c ∈ C.children i v ∧ c ∈ C.children i v'

/-- A node is exceptional if it is a bad input or shared. -/
def Exceptional (i : ℕ) (c : V) : Prop := c ∉ C.good i ∨ C.IsShared i c

/-- The node has no exceptional child. -/
def Intact : ℕ → V → Prop
  | 0, _ => True
  | i + 1, v => ∀ c ∈ C.children i v, ¬C.Exceptional i c

/-- A node is clean if it is not exceptional and has no exceptional child. -/
def Clean (i : ℕ) (c : V) : Prop := ¬C.Exceptional i c ∧ C.Intact i c

/-- The literals that occur in the expansion of the gates of height at most `H`: the good inputs, and the negations of
the bad inputs. -/
def literals (H : ℕ) : Set (Ω → Prop) :=
  {E | (∃ v ∈ C.good 0, E = C.value 0 v) ∨
    ∃ i < H, ∃ v ∈ C.good (i + 1), ∃ c ∈ C.children i v, c ∉ C.good i ∧ E = fun ω => ¬C.value i c ω}

/-- The fan-ins suit inputs that are 1 with probability `p ≤ 1 / t`: a NOR of `W` independent inputs is 1 about as
rarely as they are, and a NOR of `W₀` of them is about fair. -/
structure Balanced (p : ℝ) (t W W₀ : ℕ) : Prop where
  p_pos : 0 < p
  p_le : p ≤ 1 / t
  three_le : 3 ≤ W
  fanIn_le : W₀ ≤ W
  gate_ge : p ≤ (1 - p) ^ W
  gate_le : (1 - p) ^ W ≤ (1 + 1 / t) * p
  output_ge : 1 / 2 - p ≤ (1 - p) ^ W₀
  output_le : (1 - p) ^ W₀ ≤ 1 / 2

/-- The numbers in Theorem 8.2, with its hypothesis (Parameters). -/
structure Parameters where
  /-- The depth. -/
  H : ℕ
  /-- The fan-in of a gate that is not an output. -/
  W : ℕ
  /-- The fan-in of an output. -/
  W₀ : ℕ
  /-- The factor by which the products grow at each layer. -/
  g : ℕ
  /-- The number of outputs that we may look at. -/
  M : ℕ
  /-- The number of good inputs that are almost independent. -/
  t : ℕ
  /-- The probability that a good input is 1. -/
  p : ℝ
  H_pos : 0 < H
  M_pos : 0 < M
  t_ge : M * g ^ H ≤ t
  g_ge : W ^ 16 ≤ 2 ^ g
  balanced : Balanced p t W W₀

/-- The other hypotheses of Theorem 8.2. -/
structure Admissible (μ : Law Ω) (P : Parameters) : Prop where
  card_output : ∀ i, i + 1 = P.H → ∀ v ∈ C.good (i + 1), (C.children i v).card = P.W₀
  card_gate : ∀ i, i + 1 < P.H → ∀ v ∈ C.good (i + 1), (C.children i v).card = P.W
  /-- Below the outputs, all but `W / t` of the children of a gate are clean. -/
  few_exceptional : ∀ i, i + 1 < P.H → ∀ v ∈ C.good (i + 1),
    ∃ S : Finset V, P.t * S.card ≤ P.W ∧ ∀ c ∈ C.children i v, c ∉ S → C.Clean i c
  /-- Any `t` good inputs are all 1 about as often as independent ones would be. -/
  independent : ∀ U : Finset V, (∀ v ∈ U, v ∈ C.good 0) → U.card ≤ P.t →
    |(μ.pr fun ω => ∀ v ∈ U, C.value 0 v ω) - P.p ^ U.card| ≤ 2⁻¹ ^ (P.g * P.t)

end NorCircuit

end TwoSource
