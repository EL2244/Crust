import ThreeXors.KinderWorld.Circuits

/-! # Closing the circle

The reduction wants to write down T(s) + E + τ·K, where τ is a hidden bit. The unknown term τ·K starts at an input of a circuit.
An input sends its unknown term to the outputs, and a gate sends its term down to the wires that it reads.

The terms do not go round forever, because what leaves a wire depends only on the pads and masks of that wire. So the reduction
computes what leaves each wire, adds up what arrives there, and changes that coefficient once. No unknown term is then left. -/

noncomputable section
namespace ThreeXors.KinderWorld
open Complexity Cryptography BeyondAlekhnovich

variable {V L R K I : Type} [AddCommGroup V] [Module F2 V] {k k' t : ℕ}

/-- The product of the gate pads, the circuit, and the position of the hidden bit τ. The circuit has an output for each bit of the
key of each input pad. -/
structure Garbler (V L R K I : Type) (k t : ℕ) : Type where
  mul : L × R → V
  circuit : AndCircuit K I (I × F2 × Fin k) t
  wanted : I

/-- What the reduction draws: the uniform element K, the pairs (G, Y) of two pads for each input, and a pad and two masks for each
gate. The keys of the input pads reach the circuit only in encrypted form, as some of its known bits. -/
structure Coins (V L R I : Type) (k k' t : ℕ) : Type where
  target : V
  inputTuple : I → F2 → Fin k → V
  inputValue : I → F2 → V
  gatePad : Fin t → Pad k' V (L × R)
  mask : Fin t → L × R

/-- T has an entry for each input. It has one for each gate as well, followed by the tuple of the gate's pad. -/
abbrev Entry (I : Type) (k' t : ℕ) : Type := I ⊕ Fin t × Option (Fin k')

/-- The unknown term a·A, where a is a sum of wires. A sum of unknown terms is given by its coefficient at each wire. -/
def term (a : Wire K I t → F2) (A : V) : Wire K I t → V := fun u => a u • A

variable [Fintype I]

section Values
variable [Fintype K] (w : Wire K I t → F2)

theorem value_term (a : Wire K I t → F2) (A : V) : combine (term a A) w = (a ⬝ᵥ w) • A := by
  simp only [combine, term, dotProduct, Finset.sum_smul, smul_smul, mul_comm]

theorem value_add (A B : Wire K I t → V) : combine (A + B) w = combine A w + combine B w := by
  simp only [combine, Pi.add_apply, smul_add, Finset.sum_add_distrib]

theorem value_sum {ι : Type} [Fintype ι] (A : ι → Wire K I t → V) : combine (∑ i, A i) w = ∑ i, combine (A i) w := by
  simp only [combine, Finset.sum_apply, Finset.smul_sum]
  exact Finset.sum_comm

end Values

namespace Garbler
variable [DecidableEq K] [DecidableEq I] (Γ : Garbler V L R K I k t) (ω : Coins V L R I k k' t)

/-! ## What the reduction computes -/

/-- The terms a·PR' + b·RQ, which leave the gate ab. -/
def leavesGate (g : Fin t) : Wire K I t → V :=
  term (Γ.circuit.left g) (Γ.mul ((ω.gatePad g).factors.1, (ω.mask g).2)) +
    term (Γ.circuit.right g) (Γ.mul ((ω.mask g).1, (ω.gatePad g).factors.2))

/-- The terms that leave an input are at the outputs, and their coefficients are the entries of G⁰ and G¹. -/
def leavesInput (v : I) : Wire K I t → V := ∑ β, ∑ i, term (Γ.circuit.output (v, β, i)) (ω.inputTuple v β i)

/-- The coefficient that arrives at each wire. -/
def arrives : Wire K I t → V :=
  term (Pi.single (.input Γ.wanted) 1) ω.target + ∑ v, Γ.leavesInput ω v + ∑ g, Γ.leavesGate ω g

/-- The tuple T. Its entry at a wire changes the coefficient that arrived to that of the wire's pads. -/
def entries : Entry I k' t → V
  | .inl v => Γ.arrives ω (.input v) + (ω.inputValue v 0 + ω.inputValue v 1)
  | .inr (g, none) => Γ.arrives ω (.gate g) + ((ω.gatePad g).view Γ.mul).2
  | .inr (g, some i) => (ω.gatePad g).tuple i

variable [Fintype K]

/-- The sum A₀ of all the known terms, when the known bits are x. -/
def knownPart (x : K → F2) : V := ∑ i, x i • Γ.arrives ω (.known i) + ∑ v, ω.inputValue v 0 + ∑ g, Γ.mul (ω.mask g)

/-! ## What it does not know -/

variable [AddCommGroup L] [Module F2 L] [AddCommGroup R] [Module F2 R]

/-- The bits that go into s, when the wires have the values w. -/
def flips (w : Wire K I t → F2) (pads : Fin t → Pad k' V (L × R)) : Entry I k' t → F2
  | .inl v => w (.input v)
  | .inr (g, none) => w (.gate g)
  | .inr (g, some i) => w (.gate g) * (pads g).key i

/-- The pair (aP, bQ) by which the factors that the gate ab puts into the noise differ from its masks. -/
def offset (w : Wire K I t → F2) (g : Fin t) (pad : Pad k' V (L × R)) : L × R :=
  ((Γ.circuit.left g ⬝ᵥ w) • pad.factors.1, (Γ.circuit.right g ⬝ᵥ w) • pad.factors.2)

/-! ## No unknown term is left

The circuit outputs the key ψ v of each selected pad, with zeros where the other key would be. -/

variable {Γ ω} {x : K → F2} {c : I → F2} {w : Wire K I t → F2} {ψ : I → Str k} {E : I → V}

omit [DecidableEq K] [DecidableEq I] in
theorem value_leavesGate (bilinear : IsBilinear Γ.mul) {y} (run : Γ.circuit.Runs x c w y) (g : Fin t) :
    combine (Γ.leavesGate ω g) w =
      w (.gate g) • ((ω.gatePad g).view Γ.mul).2 + w (.gate g) • combine (ω.gatePad g).tuple (ω.gatePad g).key +
        Γ.mul (ω.mask g + Γ.offset w g (ω.gatePad g)) + Γ.mul (ω.mask g) := by
  have gate : w (.gate g) • Γ.mul (ω.gatePad g).factors =
      Γ.mul (ω.mask g + Γ.offset w g (ω.gatePad g)) + Γ.mul (ω.mask g) + combine (Γ.leavesGate ω g) w := by
    rw [leavesGate, value_add, value_term, value_term, run.gate]
    exact down_through_gate bilinear _ _ _ _ _ _
  simp only [Pad.view, smul_add, gate]
  mod_two

omit [DecidableEq K] [DecidableEq I] [AddCommGroup L] [Module F2 L] [AddCommGroup R] [Module F2 R] in
theorem value_leavesInput (run : Γ.circuit.Runs x c w fun o => select c ψ 0 o.1 o.2.1 o.2.2)
    (selected : ∀ v, ω.inputValue v (c v) = combine (ω.inputTuple v (c v)) (ψ v) + E v) (v : I) :
    combine (Γ.leavesInput ω v) w = c v • (ω.inputValue v 0 + ω.inputValue v 1) + ω.inputValue v 0 + E v := by
  have decrypted : combine (Γ.leavesInput ω v) w = combine (ω.inputTuple v (c v)) (ψ v) := by
    simp only [leavesInput, value_sum, value_term, run.output]
    rw [Finset.sum_eq_single (c v) (fun β _ other => by simp [select, other]) (by simp)]
    simp [select, combine]
  rw [decrypted, leave_input, selected]
  mod_two

/-- **Closing the circle.** The known part is τ·K, up to a combination of the entries of T, the product of one pad for each input,
and one product of masked factors for each gate. -/
theorem closing_the_circle (bilinear : IsBilinear Γ.mul) (run : Γ.circuit.Runs x c w fun o => select c ψ 0 o.1 o.2.1 o.2.2)
    (selected : ∀ v, ω.inputValue v (c v) = combine (ω.inputTuple v (c v)) (ψ v) + E v) :
    Γ.knownPart ω x = combine (Γ.entries ω) (flips w ω.gatePad) +
      (∑ v, E v + ∑ g, Γ.mul (ω.mask g + Γ.offset w g (ω.gatePad g))) + c Γ.wanted • ω.target := by
  -- Add up all the terms in two ways: by the wire that they leave, and by the wire at which they arrive.
  have leaving : combine (Γ.arrives ω) w =
      c Γ.wanted • ω.target + ∑ v, combine (Γ.leavesInput ω v) w + ∑ g, combine (Γ.leavesGate ω g) w := by
    simp only [arrives, value_add, value_sum, value_term, single_dotProduct, one_mul, run.input]
  have arriving : ∑ i, x i • Γ.arrives ω (.known i) =
      combine (Γ.arrives ω) w + ∑ v, c v • Γ.arrives ω (.input v) + ∑ g, w (.gate g) • Γ.arrives ω (.gate g) := by
    simp only [combine, Fintype.sum_sum_type, ← run.known, ← run.input, Wire.known, Wire.input, Wire.gate]
    mod_two
  -- Change each coefficient that arrived.
  have at_input (v) := change_coefficient (c v) (Γ.arrives ω (.input v)) (ω.inputValue v 0 + ω.inputValue v 1)
  have at_gate (g) := change_coefficient (w (.gate g)) (Γ.arrives ω (.gate g)) ((ω.gatePad g).view Γ.mul).2
  have into_secret : combine (Γ.entries ω) (flips w ω.gatePad) =
      ∑ v, c v • (Γ.arrives ω (.input v) + (ω.inputValue v 0 + ω.inputValue v 1)) +
        ∑ g, (w (.gate g) • (Γ.arrives ω (.gate g) + ((ω.gatePad g).view Γ.mul).2) +
          w (.gate g) • combine (ω.gatePad g).tuple (ω.gatePad g).key) := by
    simp only [combine, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_option, entries, flips, run.input,
      Finset.smul_sum, smul_smul]
  -- The pads Y and the known terms Y⁰ and RR' now occur twice.
  have cancel (τK Tᵢ Tg Gψ Eᵢ Eg Yᵢ Yg Y₀ RR : V) :
      τK + (Yᵢ + Y₀ + Eᵢ) + (Yg + Gψ + Eg + RR) + (Tᵢ + Yᵢ) + (Tg + Yg) + Y₀ + RR = Tᵢ + (Tg + Gψ) + (Eᵢ + Eg) + τK := by
    rw [← add_same_left (Yᵢ + Yg + Y₀ + RR) (Tᵢ + (Tg + Gψ) + (Eᵢ + Eg) + τK)]
    abel
  rw [knownPart, arriving, leaving, into_secret]
  simp only [at_input, at_gate, value_leavesInput run selected, value_leavesGate bilinear run, Finset.sum_add_distrib]
  exact cancel ..

end Garbler
end ThreeXors.KinderWorld
