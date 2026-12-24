import PlantedXor.FreshNoise.Circuits
import PlantedXor.FreshNoise.Codewords

/-!
# Garbling the gates: the construction and its algebra (Lemma 15.3, Steps 3 and 5)

The code has a generator `Θ o` for each wire `o`. The values `x` on the wires are unknown, but we control the sum
`∑ x o • Θ o`, which is `codeword Θ x`. Each gate adds a pad to its own generator, and adds corrections along its two
factors and to the constant wire. Together they change the sum only by a codeword and by the noise of that gate.
-/

noncomputable section
namespace PlantedXor.Garbling
open Complexity Finset

/-- A list `Γ`, a word `U` and a coefficient vector, as in a decomposition `U = Γ(key) + E`. -/
abbrev Triple (K V : Type) : Type := (K → V) × V × (K → F2)

/-- What a gate draws: a triple, and its corrections `P R'`, `R Q` and `R R'`. -/
abbrev GateData (K V : Type) : Type := Triple K V × V × V × V

/-- The code has a generator for each input, for each gate, and for each entry of the list `Γ` of a gate. -/
abbrev Generator (I G K : Type) : Type := (I ⊕ G) ⊕ G × K

variable {I G K V : Type}

/-- A function on the generators, given on each of the three kinds. -/
def onGenerators (f : I → V) (h : G → V) (Γ : G → K → V) : Generator I G K → V :=
  fun k => Sum.elim (fun o => Sum.elim f h o) (fun p => Γ p.1 p.2) k

variable [Fintype I] [Fintype G] [Fintype K] [AddCommGroup V] [Module F2 V]

/-- The error of a triple. -/
def errorOf (t : Triple K V) : V := t.2.1 + codeword t.1 t.2.2

/-- What a gate adds to the sum, up to a codeword, when its two factors have the values `c`. -/
def gateNoise (c : F2 × F2) (b : GateData K V) : V :=
  (c.1 * c.2) • errorOf b.1 + (c.1 • b.2.1 + c.2 • b.2.2.1) + b.2.2.2

/-- What remains visible of a gate once its corrections are hidden: its pad `U`, its list `Γ` and its noise. -/
def gateView (c : F2 × F2) (b : GateData K V) : V × (K → V) × V := (b.1.2.1, b.1.1, gateNoise c b)

/-- The values of the two factors of a gate. -/
def factors (C : XorAnd I G) (x : Wire I G → F2) (g : G) : F2 × F2 := ((C g).1 ⬝ᵥ x, (C g).2 ⬝ᵥ x)

/-- The generators `Θ`, after every gate has added its corrections along its two factors. -/
def corrected (C : XorAnd I G) (Θ : Wire I G → V) (ω : G → GateData K V) : Wire I G → V :=
  fun o => Θ o + ∑ g, ((C g).1 o • (ω g).2.1 + (C g).2 o • (ω g).2.2.1)

/-- The output, once the gates have drawn `ω`: all generators but that of the constant wire, and the latter plus a uniform
codeword. -/
def garbled (C : XorAnd I G) (Θ : Wire I G → V) (ω : G → GateData K V) : Law ((Generator I G K → V) × V) :=
  addCodeword (onGenerators (fun i => corrected C Θ ω (some (.inl i)))
    (fun g => (ω g).1.2.1 + corrected C Θ ω (some (.inr g))) fun g => (ω g).1.1) (corrected C Θ ω none + ∑ g, (ω g).2.2.2)

/-- Adds `U i` along the affine form "input `i` plus the constant `c i`". -/
def alongInputs (G : Type) (c : I → F2) (U : I → V) : Wire I G → V := onWires (codeword U c) U fun _ => 0

/-- The values of the inputs. -/
def inputsOf (x : Wire I G → F2) : I → F2 := fun i => x (some (.inl i))

variable {C : XorAnd I G} {x : Wire I G → F2}

theorem codeword_alongInputs (one : x none = 1) (c : I → F2) (U : I → V) :
    codeword (alongInputs G c U) x = codeword U (c + inputsOf x) := by
  rw [map_add, codeword_apply, sum_wires]
  simp only [alongInputs, onWires_constant, onWires_input, onWires_gate, one, one_smul, smul_zero, sum_const_zero, add_zero]
  rfl

omit [Fintype K] in
theorem codeword_corrected (Θ : Wire I G → V) (ω : G → GateData K V) : codeword (corrected C Θ ω) x =
    codeword Θ x + ∑ g, ((factors C x g).1 • (ω g).2.1 + (factors C x g).2 • (ω g).2.2.1) := by
  have along (φ : Form I G) (v : V) : (φ ⬝ᵥ x) • v = ∑ o, x o • φ o • v := by
    rw [dotProduct, sum_smul]
    exact sum_congr rfl fun o _ => by rw [mul_comm, mul_smul]
  refine (add_codeword Θ _ x).trans (congrArg _ ?_)
  simp only [codeword_apply, factors, along, smul_sum, smul_add, ← sum_add_distrib]
  exact sum_comm

/-- Equation (15.1): up to a codeword, the word is the sum that we control plus the noise of the gates. -/
theorem garbled_eq (run : IsRun C x) (Θ : Wire I G → V) (ω : G → GateData K V) :
    garbled C Θ ω = addCodeword (onGenerators (fun i => corrected C Θ ω (some (.inl i)))
      (fun g => (ω g).1.2.1 + corrected C Θ ω (some (.inr g))) fun g => (ω g).1.1)
      (codeword Θ x + ∑ g, gateNoise (factors C x g) (ω g)) := by
  refine (addCodeword_absorbs _ (onGenerators (inputsOf x) (fun g => x (some (.inr g)))
    fun g => x (some (.inr g)) • (ω g).1.2.2) _).symm.trans (congrArg _ ?_)
  have product (g : G) : (factors C x g).1 * (factors C x g).2 = x (some (.inr g)) := (run.gate g).symm
  rw [eq_sub_of_add_eq (codeword_corrected (C := C) (x := x) Θ ω).symm]
  simp only [gateNoise, product, errorOf, codeword_apply, sum_wires, Fintype.sum_sum_type, Fintype.sum_prod_type,
    onGenerators, inputsOf, Sum.elim_inl, Sum.elim_inr, run.constant, one_smul, Pi.smul_apply, smul_eq_mul, mul_smul,
    smul_add, smul_sum, sum_add_distrib]
  abel

variable [Finite V]

/-- The output, made from the sum `v` and from what the gates show, when the generators of the inputs are uniform. -/
def fromViews (I : Type) [Fintype I] (v : V) (y : G → V × (K → V) × V) : Law ((Generator I G K → V) × V) :=
  (unif (I → V)).bind fun U =>
    addCodeword (onGenerators U (fun g => (y g).1) fun g => (y g).2.1) (v + ∑ g, (y g).2.2)

/-- Uniform pads on the inputs, along forms of value zero, hide the corrections that were added there. -/
theorem padded_garbled_eq (run : IsRun C x) (Θ : Wire I G → V) (ω : G → GateData K V) :
    ((unif (I → V)).bind fun U => garbled C (Θ + alongInputs G (inputsOf x) U) ω) = fromViews I (codeword Θ x)
      fun g => ((ω g).1.2.1 + corrected C Θ ω (some (.inr g)), (ω g).1.1, gateNoise (factors C x g) (ω g)) := by
  have value (U : I → V) : codeword (Θ + alongInputs G (inputsOf x) U) x = codeword Θ x := by
    rw [add_codeword, codeword_alongInputs run.constant, map_add, ZModModule.add_self, add_zero]
  have padded (U : I → V) (o : Wire I G) :
      corrected C (Θ + alongInputs G (inputsOf x) U) ω o = corrected C Θ ω o + alongInputs G (inputsOf x) U o :=
    add_right_comm _ _ _
  refine Law.ext' fun φ => ?_
  simp only [garbled_eq run, value, padded, fromViews, Law.ex_bind]
  refine Eq.trans (Law.ex_congr _ fun U => ?_) (ex_unif_comp (law_add_left fun i => corrected C Θ ω (some (.inl i))) _)
  simp only [alongInputs, onWires_input, onWires_gate, add_zero]
  rfl

/-- The final code: uniform generators for the wires, and a simulated list for each gate. -/
def finalCode (I G : Type) [Fintype I] [Fintype G] (simulate : Law (K → V)) : Law (Generator I G K → V) :=
  (unif (I → V)).bind fun U => ((unif V).iid G).bind fun U' => (simulate.iid G).map fun Γ => onGenerators U U' Γ

/-- The final code, and the sum of a uniform codeword, of `v`, and of fresh noise from `χ` for each gate. -/
def idealOutput (I G : Type) [Fintype I] [Fintype G] (simulate : Law (K → V)) (χ : Law V) (v : V) :
    Law ((Generator I G K → V) × V) :=
  (finalCode I G simulate).bind fun L => (χ.iid G).bind fun E => addCodeword L (v + ∑ g, E g)

theorem idealOutput_eq (simulate : Law (K → V)) (χ : Law V) (v : V) :
    idealOutput I G simulate χ v = (((unif V).prod (simulate.prod χ)).iid G).bind (fromViews I v) := by
  refine Law.ext' fun φ => ?_
  simp only [idealOutput, finalCode, fromViews, Law.iid, Law.pi_prod, Law.ex_bind, Law.ex_map, Law.ex_prod]
  rw [Law.ex_comm]
  exact Law.ex_congr _ fun _ => (Law.ex_comm _ _ _).trans (Law.ex_congr _ fun _ => Law.ex_comm _ _ _)

theorem unif_bind_idealOutput (simulate : Law (K → V)) (χ : Law V) :
    (unif V).bind (idealOutput I G simulate χ) = (finalCode I G simulate).prod (unif V) := by
  refine (Law.bind_comm (unif V) (finalCode I G simulate) _).trans (Law.bind_congr _ fun L => ?_)
  refine (Law.bind_comm (unif V) (χ.iid G) _).trans ((Law.bind_congr _ fun E => ?_).trans (Law.bind_const _ _))
  exact (congrArg (Law.bind · (addCodeword L)) (law_add_right (∑ g, E g))).trans (unif_bind_addCodeword L)

end PlantedXor.Garbling
