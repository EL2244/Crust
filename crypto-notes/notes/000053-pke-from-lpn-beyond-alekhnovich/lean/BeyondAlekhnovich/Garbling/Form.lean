import BeyondAlekhnovich.Garbling.Circuit

/-!
# The garbled form (Steps 1 and 2 of Lemma 10.3)

From a circuit and one pad for each gate and each value of each input, we build an affine form in the wires, with
coefficients in `V`. At the true values of the wires it is a sum of noise terms. In the coefficient of each wire there
is the `Y` of one pad that does not contribute to this noise.
-/

noncomputable section
namespace BeyondAlekhnovich
open Complexity

namespace Garbling
variable {I κ V V₁ V₂ : Type} {s : ℕ} [AddCommGroup V] [Module F2 V] [AddCommGroup V₁] [Module F2 V₁] [AddCommGroup V₂]
  [Module F2 V₂]

/-- The circuit has one output `none`, and one for each bit `i` of the secret of the pad `(v, β)`. -/
abbrev Output (I κ : Type) : Type := Option (I × F2 × κ)

/-- What the circuit outputs on the key `c`: the bit `τ`, the secrets `ψ` of the selected pads, and zeros for the other
pads. -/
def message (τ : F2) (c : I → F2) (ψ : I → κ → F2) : Output I κ → F2
  | none => τ
  | some (v, β, i) => (c v + β + 1) * ψ v i

/-- The affine function `a` of the wires, multiplied by the vector `v`. -/
def term (a : Wire I s → F2) (v : V) : Wire I s → V := fun x => a x • v

theorem affine_term {X : Type} [Bits X] [Bits V] [Finite I] {a : X → Wire I s → F2} (h : IsAffine a) (v : V) :
    IsAffine fun g => term (a g) v :=
  .pi fun x => (IsAffine.of_F2 (· • v)).comp ((IsAffine.apply x).comp h)

variable [Fintype I]

/-- The value of a form when the wires have the values `z`. -/
def value (z : Wire I s → F2) : (Wire I s → V) →ₗ[F2] V := (Fintype.bilinearCombination F2 F2).flip z

theorem value_term (z a : Wire I s → F2) (v : V) : value z (term a v) = (a ⬝ᵥ z) • v := by
  show ∑ x, z x • a x • v = (∑ x, a x * z x) • v
  simp only [Finset.sum_smul, smul_smul, mul_comm]

variable [DecidableEq I] [Fintype κ] (B : V₁ →ₗ[F2] V₂ →ₗ[F2] V) (g : AndCircuit I s (Output I κ))

theorem value_single (z : Wire I s → F2) (x : Wire I s) (v : V) : value z (Pi.single x v) = z x • v :=
  (Finset.sum_eq_single x (fun _ _ h => by rw [Pi.single_eq_of_ne h, smul_zero]) (by simp)).trans
    (by rw [Pi.single_eq_same])

/-- The form `w · Y + a · P R' + b · R Q + R R'` of the gate `w = a b`. Its pad has the factors `P`, and its masks are
`R`. -/
def gateForm (w : Fin s) (Y : V) (P R : V₁ × V₂) : Wire I s → V :=
  Pi.single (some (.inr w)) Y + term (g.1 w) (B P.1 R.2) + term (g.2.1 w) (B R.1 P.2) + Pi.single none (B R.1 R.2)

/-- The form `[c v = β] · Y + ∑ i, output (v, β, i) · G i` of the input pad `(G, Y)`. -/
def inputForm (v : I) (β : F2) (pad : (κ → V) × V) : Wire I s → V :=
  Pi.single (some (.inl v)) pad.2 + Pi.single none ((β + 1) • pad.2) + ∑ i, term (g.2.2 (some (v, β, i))) (pad.1 i)

/-- The form (10.1). The pad `selected v` belongs to the value `c v` of the input `v`, and `other v` to its negation. -/
def form (K : V) (c : I → F2) (selected other : I → (κ → V) × V) (Y : Fin s → V) (P R : Fin s → V₁ × V₂) : Wire I s → V :=
  term (g.2.2 none) K + ∑ w, gateForm B g w (Y w) (P w) (R w) +
    ∑ v, (inputForm g v (c v) (selected v) + inputForm g v (c v + 1) (other v))

variable (K : V) (c : I → F2) (selected other : I → (κ → V) × V) (Y : Fin s → V) (P R : Fin s → V₁ × V₂)

/-- The form can be written down without knowing which pads are selected. -/
theorem form_without_key (pads : I × F2 → (κ → V) × V) :
    form B g K c (fun v => pads (v, c v)) (fun v => pads (v, c v + 1)) Y P R =
      form B g K 0 (fun v => pads (v, 0)) (fun v => pads (v, 1)) Y P R := by
  rw [form, form, add_right_inj]
  refine Finset.sum_congr rfl fun v _ => ?_
  rcases F2.eq_zero_or_one (c v) with h | h
  · simp only [h, Pi.zero_apply, zero_add]
  · simp only [h, Pi.zero_apply, zero_add, show (1 + 1 : F2) = 0 from rfl]
    exact add_comm ..

theorem form_affine [Bits V] [LinearBits V] : IsAffine fun g => form B g K c selected other Y P R :=
  have out (o : Output I κ) : IsAffine fun g : AndCircuit I s (Output I κ) => g.2.2 o :=
    (IsAffine.apply o).comp IsAffine.id.snd.snd
  have input (v β) (pad : (κ → V) × V) : IsAffine fun g : AndCircuit I s (Output I κ) => inputForm g v β pad :=
    .add (.const _) (.sum _ fun _ => affine_term (out _) _)
  have gate (w) : IsAffine fun g : AndCircuit I s (Output I κ) => gateForm B g w (Y w) (P w) (R w) :=
    (((IsAffine.const _).add (affine_term ((IsAffine.apply w).comp IsAffine.id.fst) _)).add
      (affine_term ((IsAffine.apply w).comp IsAffine.id.snd.fst) _)).add (.const _)
  ((affine_term (out none) K).add (.sum _ gate)).add (.sum _ fun _ => (input _ _ _).add (input _ _ _))

/-! ## Its value -/

/-- The pair `(a P, b Q)` that the gate `w = a b` adds to its masks. -/
def shift (z : Wire I s → F2) (w : Fin s) : V₁ × V₂ := ((g.1 w ⬝ᵥ z) • (P w).1, (g.2.1 w ⬝ᵥ z) • (P w).2)

section
variable {g} {c} {τ : F2} {ψ : I → κ → F2} {z : Wire I s → F2} (run : IsRun g c (message τ c ψ) z)
include run

omit [Fintype κ] in
/-- The identity (6.1): a gate contributes `w · G(ψ)` and the product of its shifted masks. -/
theorem value_gateForm (w : Fin s) : value z (gateForm B g w (Y w) (P w) (R w)) =
    z (some (.inr w)) • (Y w - B (P w).1 (P w).2) + B ((R + shift g P z) w).1 ((R + shift g P z) w).2 := by
  simp only [gateForm, shift, map_add, value_term, value_single, run.one, run.gate, one_smul, Pi.add_apply, Prod.fst_add,
    Prod.snd_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_add, smul_sub, smul_smul,
    mul_comm (g.2.1 w ⬝ᵥ z)]
  abel

theorem value_inputForm (v : I) (β : F2) (pad : (κ → V) × V) :
    value z (inputForm g v β pad) = (c v + β + 1) • (combine pad.1 (ψ v) + pad.2) := by
  simp only [inputForm, map_add, map_sum, value_term, value_single, run.one, run.input, run.output, message, one_smul,
    mul_smul, ← Finset.smul_sum]
  rw [← add_smul, ← add_assoc, ← smul_add, add_comm pad.2]
  rfl

/-- The pads that are not selected contribute nothing. -/
theorem value_form : value z (form B g K c selected other Y P R) =
    ∑ w, z (some (.inr w)) • (Y w - B (P w).1 (P w).2) +
      (∑ v, (combine (selected v).1 (ψ v) + (selected v).2) +
        ∑ w, B ((R + shift g P z) w).1 ((R + shift g P z) w).2 + τ • K) := by
  have right (b : F2) : b + b + 1 = 1 := by rcases F2.eq_zero_or_one b with rfl | rfl <;> rfl
  have wrong (b : F2) : b + (b + 1) + 1 = 0 := by rcases F2.eq_zero_or_one b with rfl | rfl <;> rfl
  simp only [form, (value (V := V) z).map_add, map_sum (value (V := V) z), value_term, value_gateForm B Y P R run,
    value_inputForm run, run.output, message, right, wrong, one_smul, zero_smul, add_zero]
  rw [Finset.sum_add_distrib]
  abel

end

/-! ## Its coefficients -/

/-- What the gates add to the coefficient of the wire `x`. Only gates that read `x` add anything. -/
def fromGates (x : I ⊕ Fin s) : V := ∑ w, (g.1 w (some x) • B (P w).1 (R w).2 + g.2.1 w (some x) • B (R w).1 (P w).2)

/-- What `K`, the selected pads and the lists `G` of the other pads add to it. -/
def fromLists (G : I → κ → V) (x : I ⊕ Fin s) : V :=
  g.2.2 none (some x) • K + ∑ v, inputForm g v (c v) (selected v) (some x) +
    ∑ v, ∑ i, g.2.2 (some (v, c v + 1, i)) (some x) • G v i

theorem fromLists_affine [Bits V] [LinearBits V] : IsAffine (fromLists g K c selected) :=
  .pi fun _ => .add (.const _) (.sum _ fun v => .sum _ fun i => .const_smul _ ((IsAffine.apply i).comp (.apply v)))

theorem form_coefficient (x : I ⊕ Fin s) : form B g K c selected other Y P R (some x) =
    Sum.elim (fun v => (other v).2) Y x + fromGates B g P R x + fromLists g K c selected (fun v => (other v).1) x := by
  have own : Sum.elim (fun v => (other v).2) Y x = ∑ w, (Pi.single (some (.inr w)) (Y w) : Wire I s → V) (some x) +
      ∑ v, (Pi.single (some (.inl v)) (other v).2 : Wire I s → V) (some x) := by
    rcases x with v | w <;> simp [Pi.single_apply]
  have constant (v : V) : (Pi.single none v : Wire I s → V) (some x) = 0 := Pi.single_eq_of_ne (by simp) _
  simp only [own, form, gateForm, inputForm, fromGates, fromLists, Pi.add_apply, Finset.sum_apply, term, constant, add_zero,
    Finset.sum_add_distrib, Finset.sum_const_zero]
  abel

end Garbling

end BeyondAlekhnovich
