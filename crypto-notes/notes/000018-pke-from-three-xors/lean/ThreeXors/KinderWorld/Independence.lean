import ThreeXors.KinderWorld.Circle
import ThreeXors.KinderWorld.Hybrids

/-! # Why T looks independent

We fix K, the selected input pads and the factors in the noise, and show that T still looks uniform. The check begins at the
inputs, where the pad that is not selected hides the coefficient that arrived. It continues upward through the circuit. The pad of
a gate occurs only in the coefficients of earlier wires, which are hidden by then, so it hides what arrived at the gate. The selected
pads never have to hide anything. -/

noncomputable section
namespace ThreeXors.KinderWorld
open Complexity Cryptography BeyondAlekhnovich

variable {V L R K I : Type} [AddCommGroup V] [Module F2 V] {k k' t : ℕ}

/-- The part of the coins that is fixed. Once the factors in the noise are fixed, the masks of a gate are a function of its pad. -/
structure Fixed (V L R I : Type) (k k' t : ℕ) : Type where
  target : V
  hidden : I → F2
  selected : I → (Fin k → V) × V
  mask : Fin t → Pad k' V (L × R) → L × R

/-- The coins, given the input pads that are not selected and the gate pads. -/
def Fixed.coins (φ : Fixed V L R I k k' t) (other : I → (Fin k → V) × V) (pads : Fin t → Pad k' V (L × R)) :
    Coins V L R I k k' t where
  target := φ.target
  inputTuple := select φ.hidden (fun v => (φ.selected v).1) fun v => (other v).1
  inputValue := select φ.hidden (fun v => (φ.selected v).2) fun v => (other v).2
  gatePad := pads
  mask g := φ.mask g (pads g)

/-- T, from its entries at the inputs and at the gates. -/
def assemble (x : (I → V) × (Fin t → (Fin k' → V) × V)) : Entry I k' t → V
  | .inl v => x.1 v
  | .inr (g, none) => (x.2 g).2
  | .inr (g, some i) => (x.2 g).1 i

omit [AddCommGroup V] [Module F2 V] in
theorem assemble_bijective : Function.Bijective (assemble : _ → Entry I k' t → V) :=
  Function.bijective_iff_has_inverse.2
    ⟨fun T => (fun v => T (.inl v), fun g => (fun i => T (.inr (g, some i)), T (.inr (g, none)))), fun _ => rfl,
      fun T => funext <| by rintro (v | ⟨g, _ | i⟩) <;> rfl⟩

namespace Garbler
variable [Fintype I] [DecidableEq K] [DecidableEq I] (Γ : Garbler V L R K I k t) (φ : Fixed V L R I k k' t)

/-- The law of T, when the pairs (G, Y) of the input pads that are not selected are drawn from `views`. -/
def entriesLaw (views : Law ((Fin k → V) × V)) (gatePad : Law (Pad k' V (L × R))) : Law (Entry I k' t → V) :=
  (gatePad.iid (Fin t)).bind fun pads => (views.iid I).map fun other => Γ.entries (φ.coins other pads)

/-- The entries at the gates. Of the input pads that are not selected, they involve only the tuples G. -/
def gateEntries (G : I → Fin k → V) (pads : Fin t → Pad k' V (L × R)) (g : Fin t) : (Fin k' → V) × V :=
  (pads g).view Γ.mul + (0, Γ.arrives (φ.coins (fun v => (G v, 0)) pads) (.gate g))

/-- What arrives at a gate involves only the pads of later gates. -/
theorem arrives_from_later (other) {pads pads' : Fin t → Pad k' V (L × R)} {g : Fin t} (same : ∀ g' > g, pads g' = pads' g') :
    Γ.arrives (φ.coins other pads) (.gate g) = Γ.arrives (φ.coins other pads') (.gate g) := by
  simp only [arrives, Pi.add_apply, Finset.sum_apply]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun g' _ => ?_)
  obtain earlier | later := le_or_gt g' g
  · simp only [leavesGate, term, Pi.add_apply, Γ.circuit.acyclic g' g earlier, zero_smul]
  · simp only [leavesGate, Fixed.coins, same g' later]

variable [Finite V]

/-- **At the inputs.** If the pads that are not selected are uniform, then so are the entries at the inputs, independently of all
the other entries. -/
theorem inputs_are_hidden (gatePad : Law (Pad k' V (L × R))) :
    Γ.entriesLaw φ (unif _) gatePad = (unif (I → Fin k → V)).bind fun G =>
      ((unif (I → V)).prod ((gatePad.iid (Fin t)).map (Γ.gateEntries φ G))).map assemble := by
  have one_time_pad (G : I → Fin k → V) (pads) :
      (law fun Y : I → V => Γ.entries (φ.coins (fun v => (G v, Y v)) pads)) = law fun Z => assemble (Z, Γ.gateEntries φ G pads) := by
    let A := Γ.arrives (φ.coins (fun v => (G v, 0)) pads)
    rw [← law_comp (law_add_right fun v => A (.input v) + (φ.selected v).2) fun Z => assemble (Z, Γ.gateEntries φ G pads)]
    refine law_congr fun Y => funext ?_
    rintro (v | ⟨g, _ | i⟩)
    · let both := select φ.hidden (fun v => (φ.selected v).2) Y v
      change A (.input v) + (both 0 + both 1) = Y v + (A (.input v) + (φ.selected v).2)
      obtain h | h := zero_or_one (φ.hidden v) <;> simp [both, select, h] <;> abel
    · exact add_comm (A (.gate g)) _
    · exact (add_zero _).symm
  ext ψ
  simp only [entriesLaw, ← unif_fun, Law.ex_bind, Law.ex_map, Law.ex_prod']
  rw [Law.ex_comm (unif (I → Fin k → V))]
  refine Law.ex_congr _ fun pads => ?_
  rw [← ex_unif_equiv (Equiv.arrowProdEquivProdArrow ..).symm, ex_unif_pair]
  exact Law.ex_congr _ fun G => congrArg (·.ex ψ) (one_time_pad G pads)

variable [Bits V] [LinearBits V] {S B : ℕ} {ε : ℝ} {views : Law ((Fin k → V) × V)} {gatePad : Law (Pad k' V (L × R))}

omit [Finite V] in
/-- T is an affine function of the input pads that are not selected, so a small circuit computes it from them. -/
theorem entries_affine (pads) : IsAffine fun other => Γ.entries (φ.coins other pads) := by
  have tuples (v β i) : IsAffine fun other => (φ.coins other pads).inputTuple v β i := by
    by_cases h : β = φ.hidden v <;> simp only [Fixed.coins, select, h, ite_true, ite_false] <;> fun_prop
  have values (v β) : IsAffine fun other => (φ.coins other pads).inputValue v β := by
    by_cases h : β = φ.hidden v <;> simp only [Fixed.coins, select, h, ite_true, ite_false] <;> fun_prop
  have arriving (u) : IsAffine fun other => Γ.arrives (φ.coins other pads) u := by
    have from_inputs : IsAffine fun other => (∑ v, Γ.leavesInput (φ.coins other pads) v) u := by
      simp only [leavesInput, term, Finset.sum_apply]
      exact .sum _ fun v => .sum _ fun β => .sum _ fun i => (tuples v β i).const_smul _
    exact ((IsAffine.const (term (Pi.single (.input Γ.wanted) 1) φ.target u)).add from_inputs).add
      (.const ((∑ g, Γ.leavesGate (φ.coins 0 pads) g) u))
  refine .pi ?_
  rintro (v | ⟨g, _ | i⟩)
  · exact (arriving _).add ((values v 0).add (values v 1))
  · exact (arriving _).add (.const ((pads g).view Γ.mul).2)
  · exact .const ((pads g).tuple i)

/-- **At the gates.** Going upward, each pad hides the coefficient that arrived at its gate. -/
theorem gates_are_hidden (gate_pads : Pseudorandom (gatePad.map (Pad.view Γ.mul)) (S + 1) ε) (G : I → Fin k → V) :
    Pseudorandom ((gatePad.iid (Fin t)).map (Γ.gateEntries φ G)) S (t * ε) :=
  pseudorandom_in_turn gate_pads (fun pads g => (0, Γ.arrives (φ.coins (fun v => (G v, 0)) pads) (.gate g)))
    fun _ _ _ same => congrArg _ (Γ.arrives_from_later φ _ same)

/-- **T looks uniform,** whatever is fixed. -/
theorem entries_look_uniform (input_pads : Pseudorandom views (S + B ^ 2) ε)
    (gate_pads : Pseudorandom (gatePad.map (Pad.view Γ.mul)) (S + 1) ε)
    (short_pads : len (I → (Fin k → V) × V) < B) (short_entries : len (Entry I k' t → V) ≤ B) :
    Pseudorandom (Γ.entriesLaw φ views gatePad) S ((Fintype.card I + t) * ε) := by
  have replaced : Γ.entriesLaw φ views gatePad ≈[S, Fintype.card I * ε] Γ.entriesLaw φ (unif _) gatePad :=
    Indist.bind _ fun pads =>
      (Indist.iid input_pads I).map (hasCirc_of_affine (Γ.entries_affine φ pads) short_pads short_entries) le_rfl
  have hidden : Pseudorandom (Γ.entriesLaw φ (unif _) gatePad) S (t * ε) := by
    rw [inputs_are_hidden]
    refine pseudorandom_bind _ fun G => pseudorandom_rearrange ?_ (.pi ?_) (law_bijective assemble_bijective)
    · rw [Pseudorandom, ← unif_prod_unif]
      exact Indist.prod_right _ (Γ.gates_are_hidden φ gate_pads G)
    · rintro (v | ⟨g, _ | i⟩) <;> simp only [assemble] <;> fun_prop
  rw [add_mul]
  exact replaced.trans hidden

end Garbler
end ThreeXors.KinderWorld
