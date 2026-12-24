import PlantedXor.FreshNoise.GateIdentity

/-!
# Garbling the inputs: the construction and its algebra (Lemma 15.3, Steps 1 to 3)

Each input draws two triples, one for each of its values, and adds their words to its generator. The word of the
*selected* triple enters the sum that we control, and the other one is a pad. The selected word has to be cancelled by
`Γ(key)`, so the plaintext has a slot for each coefficient of each triple, and the selected slots are filled. The circuit
decrypts the slots, and each entry of each list `Γ` is added along the affine form of its slot.
-/

noncomputable section
namespace PlantedXor.Garbling
open Complexity Finset

/-- The positions of the plaintext: the bit `τ`, and each coefficient of each of the two triples of each input. -/
abbrev Slot (I K : Type) : Type := Option ((I × F2) × K)

/-- A table of strings and one more string. It is a ciphertext `(H, y)`, or the affine map `z ↦ H z + y`. -/
abbrev Affine (Z S : Type) : Type := (Z → S → F2) × (S → F2)

variable {Z S I G K V : Type}

/-- A function on the slots, given by its value for `τ` and its values for the triples. -/
def onSlots (c : V) (f : I × F2 → K → V) : Slot I K → V := fun s => s.elim c fun p => f p.1 p.2

/-- The two objects of each input, given the one that the value `χ i` selects and the other one. -/
def select (χ : I → F2) (selected other : I → V) : I × F2 → V := fun p => if p.2 = χ p.1 then selected p.1 else other p.1

theorem iid_eq_select [Finite I] (μ : Law V) (χ : I → F2) :
    μ.iid (I × F2) = (μ.iid I).bind fun selected => (μ.iid I).map (select χ selected) := by
  have inj : Function.Injective (select χ (Sum.inl : I → I ⊕ I) Sum.inr) := by
    rintro ⟨i, b⟩ ⟨j, c⟩ eq
    by_cases hb : b = χ i <;> by_cases hc : c = χ j <;> simp [select, hb, hc] at eq <;> subst eq
    · rw [hb, hc]
    · rw [← F2.add_one_eq_of_ne hb, ← F2.add_one_eq_of_ne hc]
  refine (Law.pi_map_comp (fun _ : I ⊕ I => μ) inj).symm.trans ?_
  rw [Law.pi_sumElim, Law.bind_map]
  refine Law.bind_congr _ fun selected => (Law.map_map _ _ _).trans (Law.map_congr _ fun other => funext fun p => ?_)
  exact apply_ite (Sum.elim selected other) _ _ _

/-- The plaintext `ψ(z)`, when the inputs have the values `χ`: the bit `τ` and the selected coefficient vectors. -/
def plaintext (τ : F2) (χ : I → F2) (key : I × F2 → K → F2) : Slot I K → F2 :=
  onSlots τ fun p k => if p.2 = χ p.1 then key p k else 0

/-- The plaintext as an affine function of the master key. -/
def plaintextMap (parity : I → Z → F2) (τ : F2) (key : I × F2 → K → F2) : Affine Z (Slot I K) :=
  (fun π => onSlots 0 fun p k => parity p.1 π * key p k, onSlots τ fun p k => (p.2 + 1) * key p k)

variable [Fintype Z]

/-- The value of an affine map. For a ciphertext this is its decryption under the key `z`. -/
def valueAt (ψ : Affine Z S) (z : Z → F2) : S → F2 := codeword ψ.1 z + ψ.2

/-- The encryption `(H, H z + x)` of the string `x`. -/
def encrypted (H : Z → S → F2) (z : Z → F2) (x : S → F2) : Affine Z S := (H, codeword H z + x)

theorem valueAt_encrypted (H : Z → S → F2) (z : Z → F2) (x : S → F2) : valueAt (encrypted H z x) z = x :=
  add_add_cancel_left _ x

theorem valueAt_plaintextMap (parity : I → Z → F2) (τ : F2) (key : I × F2 → K → F2) (z : Z → F2) :
    valueAt (plaintextMap parity τ key) z = plaintext τ (fun i => parity i ⬝ᵥ z) key := by
  funext s
  rcases s with _ | ⟨p, k⟩
  · simp [valueAt, codeword_apply, plaintextMap, plaintext, onSlots, Finset.sum_apply]
  · have indicator : ∀ χ b c : F2, χ * c + (b + 1) * c = if b = χ then c else 0 := by decide
    refine Eq.trans (congrArg (· + (p.2 + 1) * key p k) ?_) (indicator (parity p.1 ⬝ᵥ z) p.2 (key p k))
    rw [codeword_apply, Finset.sum_apply, dotProduct, sum_mul]
    exact sum_congr rfl fun π _ => by simp only [plaintextMap, onSlots, Pi.smul_apply, Option.elim, smul_eq_mul]; ring

variable [Fintype S] [Fintype I] [Fintype G] [Fintype K] [AddCommGroup V] [Module F2 V]

/-- Adds `Δ s` along the affine form that decrypts position `s` of the ciphertext `ct`. -/
def alongSlots (output : Z → Form I G) (ct : Affine Z S) (Δ : S → V) : Wire I G → V :=
  fun o => codeword Δ (codeword ct.1 (fun π => output π o) + onWires ct.2 (fun _ => 0) (fun _ => 0) o)

theorem codeword_alongSlots {output : Z → Form I G} {x : Wire I G → F2} {z : Z → F2} (one : x none = 1)
    (decodes : ∀ π, output π ⬝ᵥ x = z π) (ct : Affine Z S) (Δ : S → V) :
    codeword (alongSlots output ct Δ) x = codeword Δ (valueAt ct z) := by
  have key : codeword (fun o π => output π o) x = z := funext fun π => by
    rw [← decodes, codeword_apply, Finset.sum_apply]
    exact sum_congr rfl fun o _ => mul_comm _ _
  refine (codeword_codeword Δ _ x).symm.trans (congrArg _ ((add_codeword _ _ x).trans ?_))
  rw [← codeword_codeword ct.1 fun o π => output π o, key, valueAt, add_right_inj, codeword_apply, sum_wires]
  simp [one]

/-- The generators after the operations (i) and (iii) of the paper. They are computed from the ciphertext alone. -/
def garbleInputs (output : Z → Form I G) (U : V) (T : I × F2 → Triple K V) (ct : Affine Z (Slot I K)) : Wire I G → V :=
  alongSlots output ct (onSlots U fun p => (T p).1) +
    (alongInputs G (fun _ => 1) (fun i => (T (i, 0)).2.1) + alongInputs G (fun _ => 0) fun i => (T (i, 1)).2.1)

/-- What is fixed in Step 5: the uniform family `U*`, the master key, the table, and the selected triples. -/
abbrev Fixed (Z I K V : Type) : Type := V × (Z → F2) × (Z → Slot I K → F2) × (I → Triple K V)

/-- The generators without the pads. Of the triples that are not selected, only the lists `Γ` occur. -/
def unpadded (output : Z → Form I G) (χ : I → F2) (τ : F2) (f : Fixed Z I K V) (Γ : I → K → V) : Wire I G → V :=
  alongSlots output (encrypted f.2.2.1 f.2.1 (plaintext τ χ fun p => (f.2.2.2 p.1).2.2))
      (onSlots f.1 (select χ (fun i => (f.2.2.2 i).1) Γ)) +
    alongInputs G (fun i => χ i + 1) fun i => (f.2.2.2 i).2.1

omit [Fintype G] in
theorem alongInputs_select (χ : I → F2) (selected other : I → V) :
    (alongInputs G (fun _ => 1) fun i => select χ selected other (i, 0)) +
      (alongInputs G (fun _ => 0) fun i => select χ selected other (i, 1)) =
    alongInputs G (fun i => χ i + 1) selected + alongInputs G χ other := by
  have two : (1 + 1 : F2) = 0 := rfl
  funext o
  rcases o with _ | i | g
  · simp only [Pi.add_apply, alongInputs, onWires_constant, codeword_apply, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    obtain h | h := F2.eq_zero_or_one (χ i) <;> simp [select, h, two]
  · obtain h | h := F2.eq_zero_or_one (χ i) <;> simp [alongInputs, select, h, add_comm]
  · rfl

omit [Fintype G] in
/-- The words of the triples that are not selected occur only as pads, along forms of value zero. -/
theorem garbleInputs_select (output : Z → Form I G) (χ : I → F2) (τ : F2) (U : V) (z : Z → F2) (H : Z → Slot I K → F2)
    (selected other : I → Triple K V) :
    garbleInputs output U (select χ selected other)
        (encrypted H z (plaintext τ χ fun p => (select χ selected other p).2.2)) =
      unpadded output χ τ (U, z, H, selected) (fun i => (other i).1) + alongInputs G χ fun i => (other i).2.1 := by
  have keys : (plaintext τ χ fun p => (select χ selected other p).2.2) = plaintext τ χ fun p => (selected p.1).2.2 := by
    refine congrArg (onSlots τ) (funext fun p => ?_)
    by_cases h : p.2 = χ p.1 <;> simp [select, h]
  have lists : (fun p => (select χ selected other p).1) = select χ (fun i => (selected i).1) fun i => (other i).1 :=
    funext fun _ => apply_ite Prod.fst _ _ _
  have words (p) : (select χ selected other p).2.1 = select χ (fun i => (selected i).2.1) (fun i => (other i).2.1) p :=
    apply_ite (fun t : Triple K V => t.2.1) _ _ _
  simp only [garbleInputs, keys, lists, words, alongInputs_select, unpadded, add_assoc]

/-- The sum that we control is `τ U*` plus the errors of the selected triples. -/
theorem codeword_unpadded {output : Z → Form I G} {x : Wire I G → F2} (one : x none = 1) (τ : F2) (f : Fixed Z I K V)
    (decodes : ∀ π, output π ⬝ᵥ x = f.2.1 π) (Γ : I → K → V) :
    codeword (unpadded output (inputsOf x) τ f Γ) x = τ • f.1 + ∑ i, errorOf (f.2.2.2 i) := by
  have odd : ∀ c : F2, c + 1 + c = 1 := by decide
  rw [unpadded, add_codeword, codeword_alongSlots one decodes, valueAt_encrypted, codeword_alongInputs one, codeword_apply,
    Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_prod_type, codeword_apply, add_assoc, ← sum_add_distrib]
  refine congrArg (τ • f.1 + ·) (sum_congr rfl fun i _ => ?_)
  rw [sum_eq_single (inputsOf x i) (fun b _ ne => by simp [plaintext, onSlots, ne]) (by simp), add_comm]
  simp [plaintext, onSlots, select, errorOf, codeword_apply, odd]

end PlantedXor.Garbling
