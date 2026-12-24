import AC0OfParities.Approximation.Trial

/-!
# A random polynomial for one gate

Up to negations, an AND or OR gate asks whether some argument differs from a prescribed bit. We sort its arguments into inputs of
the circuit and other gates, and answer the question with a product of `t` trials.
-/

noncomputable section

namespace AC0OfParities

open Complexity Finset

variable {Ω : Type} {A : Set (Ω → ZMod 2)} {ℓ d : ℕ}

/-- A function of one bit extends to an affine function of an integer. -/
def affineExtension (φ : Bool → Bool) (v : ℤ) : ℤ := (ofBool (φ true)).val * v + (ofBool (φ false)).val * (1 - v)

theorem val_ofBool (b : Bool) : ((ofBool b).val : ℤ) = if b then 1 else 0 := by cases b <;> rfl

theorem affineExtension_bit (φ : Bool → Bool) (b : Bool) : affineExtension φ (ofBool b).val = (ofBool (φ b)).val := by
  rw [val_ofBool b]
  cases b <;> simp [affineExtension]

theorem IsPolynomialIn.affineExtension {P : Ω → ℤ} (hP : IsPolynomialIn A P d) (φ : Bool → Bool) :
    IsPolynomialIn A (fun z => affineExtension φ (P z)) d :=
  .add (.const_mul _ hP) (.const_mul _ (.sub (.const 1) hP))

variable (C : Circuit A Unit)

/-- The value of the gate `j` at the point `z`, as an integer. -/
def gateValue (z : Ω) (j : Fin C.size) : ℤ := (ofBool (C.value (fun a => toBool (a.1 z)) j)).val

/-- `R` takes a point and integers in place of the values of the gates. If the gates that `j` reads are given as polynomials of
degree `d`, the result is a polynomial of degree `raise d`. -/
def RaisesDegree (j : Fin C.size) (R : Ω → (Fin C.size → ℤ) → ℤ) (raise : ℕ → ℕ) : Prop :=
  ∀ (P : Ω → Fin C.size → ℤ) (d : ℕ), (∀ a i, C.arg j a = .gate i → IsPolynomialIn A (P · i) d) →
    IsPolynomialIn A (fun z => R z (P z)) (raise d)

section
variable (j : Fin C.size) (s : Fin (C.gate j).arity → Bool)

/-- Whether the argument `a` of the gate `j` is an input or a constant, and differs from `s a`. -/
def inputDiffers (z : Ω) (a : Fin (C.gate j).arity) : ZMod 2 :=
  match C.arg j a with
  | .input p => p.1 z + ofBool (s a)
  | .const b => ofBool b + ofBool (s a)
  | .gate _ => 0

open Classical in
/-- Whether the value `b` of the gate `i` makes some argument `a` of the gate `j` differ from `s a`. -/
def gateDiffers (i : Fin C.size) (b : Bool) : Bool := ∃ a, C.arg j a = .gate i ∧ b ≠ s a

/-- The gates whose values at `z` make some argument differ. -/
def differingGates (z : Ω) : Finset (Fin C.size) := {i | gateDiffers C j s i (C.value (fun a => toBool (a.1 z)) i)}

theorem inputDiffers_mem (hA : SumClosed A) (a : Fin (C.gate j).arity) : (inputDiffers C j s · a) ∈ A := by
  unfold inputDiffers
  rcases C.arg j a with p | b | i
  exacts [hA.add_mem _ p.2 _ (hA.const_mem _), hA.const_mem _, hA.const_mem _]

/-- A gate does not read itself. -/
theorem card_differingGates_lt (z : Ω) : #(differingGates C j s z) < C.size := by
  refine (card_lt_card (filter_ssubset.2 ⟨j, mem_univ j, ?_⟩)).trans_eq (by simp)
  simpa [gateDiffers] using fun a e => absurd (C.acyclic j a j e) (lt_irrefl j)

theorem arguments_eq_iff (z : Ω) : (∀ a, C.wire (fun a => toBool (a.1 z)) (C.arg j a) = s a) ↔
    inputDiffers C j s z = 0 ∧ differingGates C j s z = ∅ := by
  have bit : ∀ (x : ZMod 2) (b : Bool), x + ofBool b = 0 ↔ toBool x = b := by decide
  have gates : differingGates C j s z = ∅ ↔ ∀ a i, C.arg j a = .gate i → C.value (fun a => toBool (a.1 z)) i = s a := by
    rw [forall_comm, differingGates, filter_eq_empty_iff]
    simp [gateDiffers]
  rw [gates, funext_iff, ← forall_and]
  refine forall_congr' fun a => ?_
  unfold inputDiffers
  cases C.arg j a <;> simp [bit]

end

/-- The paper's `R_g`: a random product of `t * (1 + 4ℓ)` factors. Given the true values of the other gates, it returns the value
of the gate `j`, except with probability `1 / 2 ^ t`. -/
theorem exists_gate_approximation (hA : SumClosed A) (size : C.size ≤ 2 ^ ℓ) {j : Fin C.size} (hj : GateSet.andOr (C.gate j))
    (t : ℕ) : ∃ μ : Law (Ω → (Fin C.size → ℤ) → ℤ), (∀ R ∈ μ.support, RaisesDegree C j R fun d => t * (1 + 4 * ℓ * d)) ∧
      ∀ z, (μ.pr fun R => R z (gateValue C z) ≠ gateValue C z j) ≤ 1 / 2 ^ t := by
  obtain ⟨s, b, fn_eq⟩ := GateSet.andOr_iff.1 hj
  refine ⟨((randomTrial _ _ ℓ).iid (Fin t)).map fun T z v => affineExtension (b ^^ ·)
    (∏ n, (T n).value (inputDiffers C j s z) fun i => affineExtension (gateDiffers C j s i) (v i)), ?_, fun z => ?_⟩
  · intro R hR P d hP
    obtain ⟨T, -, rfl⟩ := Law.mem_support_map.1 hR
    have literal (i) : IsPolynomialIn A (fun z => affineExtension (gateDiffers C j s i) (P z i)) d := by
      by_cases unread : ∀ a, C.arg j a ≠ .gate i
      · exact (HasDegreeLEIn.const 0).congr fun z => by simp [affineExtension, gateDiffers, unread, ofBool]
      · obtain ⟨a, read⟩ := not_forall_not.1 unread
        exact (hP a i read).affineExtension _
    refine IsPolynomialIn.affineExtension (.mono (.prod (d := fun _ => 1 + 4 * ℓ * d) fun n _ => ?_) (by simp)) _
    exact (T n).isPolynomialIn_value (hA.dotProduct_mem (inputDiffers_mem C j s hA) _) literal
  · have literal (i) : affineExtension (gateDiffers C j s i) (gateValue C z i) =
        if i ∈ differingGates C j s z then 1 else 0 := by
      rw [gateValue, affineExtension_bit, val_ofBool]
      simp [differingGates]
    have gate : gateValue C z j =
        affineExtension (b ^^ ·) (if inputDiffers C j s z = 0 ∧ differingGates C j s z = ∅ then 1 else 0) := by
      rw [gateValue, C.value_eq, fn_eq, ← affineExtension_bit (b ^^ ·), val_ofBool]
      simp only [decide_eq_true_eq, arguments_eq_iff]
    simp only [Law.pr_map, literal, gate]
    exact (Law.pr_mono _ fun T => mt (congrArg _)).trans (pr_trials_err t _ ((card_differingGates_lt C j s z).trans_le size))

end AC0OfParities
