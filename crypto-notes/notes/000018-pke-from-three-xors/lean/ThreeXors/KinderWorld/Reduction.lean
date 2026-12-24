import ThreeXors.KinderWorld.Independence

/-! # The reduction

The reduction receives g and the labels. It encrypts the key of each input pad under its label, builds the ciphertexts into the
circuit as known bits, and outputs T and A₀ + T(s') for a uniform s'. We show that this looks like (T, T(s) + E + τ·K) with T, s, E
and K independent.

The labels are used in one place. The label that is not selected is uniform, so its ciphertext says nothing about the key under
it. Hence the values of all wires can be fixed before the pads that are not selected are drawn. -/

noncomputable section
namespace ThreeXors.KinderWorld
open Complexity Cryptography BeyondAlekhnovich

variable {V F L R K I X : Type} [AddCommGroup V] [Module F2 V] [Finite V] [AddCommGroup L] [Module F2 L] [Finite L]
  [AddCommGroup R] [Module F2 R] [Finite R] [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I] {k k' t : ℕ}

/-- **The noise:** the product of one pad for each input, and a product of uniform factors for each gate. It is drawn with neither a
circuit nor labels. -/
def leftBehind (I : Type) [Fintype I] (t : ℕ) (padProduct : Law V) (mul : L × R → V) : Law V :=
  (padProduct.iid I).bind fun E => law fun factors : Fin t → L × R => ∑ v, E v + ∑ j, mul (factors j)

/-- What the reduction sets out to write: (T, T(s) + E + τ·K). -/
def aim (κ : Type) [Fintype κ] (D : Law V) (τ : F2) : Law ((κ → V) × V) :=
  (unif V).bind fun K => (noisySample κ D).map fun x => (x.1, x.2 + τ • K)

/-- Three uniform variables stay uniform if the first two are shifted by functions of the third, and the third by a constant. -/
theorem law_translate {A B C : Type} [AddCommGroup A] [Finite A] [AddCommGroup B] [Finite B] [AddCommGroup C] [Finite C]
    (a : C → A) (b : C → B) (c : C) : (law fun u : A × B × C => (u.1 + a u.2.2, u.2.1 + b u.2.2, u.2.2 + c)) = unif _ :=
  law_bijective (Function.bijective_iff_has_inverse.2
    ⟨fun u => (u.1 - a (u.2.2 - c), u.2.1 - b (u.2.2 - c), u.2.2 - c), fun _ => by simp, fun _ => by simp⟩)

def Coins.ofPads (mul₀ : F → V) (target : V) (inputPads : I → F2 → Pad k V F) (gatePads : Fin t → Pad k' V (L × R))
    (masks : Fin t → L × R) : Coins V L R I k k' t :=
  ⟨target, fun v β => (inputPads v β).tuple, fun v β => ((inputPads v β).view mul₀).2, gatePads, masks⟩

namespace Garbler

/-! The input pads have the product `mul₀`. The map `known` lists g and the ciphertexts as the known bits of the circuit. -/
variable (Γ : Garbler V L R K I k t) (mul₀ : F → V) (known : X × (I → F2 → Str k) → K → F2)
  (inputPad : Law (Pad k V F)) (gatePad : Law (Pad k' V (L × R)))

/-- The output for fixed coins, as a function of g and the labels. -/
def output (target : V) (inputPads : I → F2 → Pad k V F) (gatePads : Fin t → Pad k' V (L × R)) (masks : Fin t → L × R)
    (s' : Entry I k' t → F2) (x : X × (I → F2 → Str k)) : (Entry I k' t → V) × V :=
  let ω := Coins.ofPads mul₀ target inputPads gatePads masks
  let ciphertexts v β := x.2 v β + (inputPads v β).key
  (Γ.entries ω, Γ.knownPart ω (known (x.1, ciphertexts)) + combine (Γ.entries ω) s')

/-- The reduction, as a random function. -/
def reduction : Law (X × (I → F2 → Str k) → (Entry I k' t → V) × V) := do
  let target ← unif V
  let inputPads ← (inputPad.iid F2).iid I
  let gatePads ← gatePad.iid (Fin t)
  let masks ← unif (Fin t → L × R)
  let s' ← unif (Entry I k' t → F2)
  pure (Γ.output mul₀ known target inputPads gatePads masks s')

/-- On the input c, the circuit decrypts the selected ciphertexts with the labels ℓ. -/
def Decrypts (g : X) (c : I → F2) (ℓ : I → Str k) : Prop :=
  ∀ ct, ∃ w, Γ.circuit.Runs (known (g, ct)) c w fun o => select c (fun v => ℓ v + ct v (c v)) 0 o.1 o.2.1 o.2.2

/-- Once the wires have the values w and the noise has the given factors, the masks of a gate follow from its pad. -/
def fix (target : V) (c : I → F2) (selected : I → Pad k V F) (w : Wire K I t → F2) (factors : Fin t → L × R) :
    Fixed V L R I k k' t :=
  ⟨target, c, fun v => (selected v).view mul₀, fun j pad => factors j + Γ.offset w j pad⟩

variable {Γ known} {g : X} {c : I → F2} {ℓ : I → Str k}

omit [Finite V] [Finite L] [Finite R] in
/-- The output, in terms of the factors in the noise, the secret s, and the ciphertexts z under the labels that are not selected. -/
theorem output_eq (bilinear : IsBilinear Γ.mul) {selected : I → Pad k V F} {z : I → Str k} {w : Wire K I t → F2}
    (run : Γ.circuit.Runs (known (g, select c (fun v => ℓ v + (selected v).key) z)) c w
      fun o => select c (fun v => (selected v).key) 0 o.1 o.2.1 o.2.2)
    (target : V) (others : I → Pad k V F) (gatePads : Fin t → Pad k' V (L × R)) (factors : Fin t → L × R)
    (s : Entry I k' t → F2) :
    Γ.output mul₀ known target (select c selected others) gatePads (factors + fun j => Γ.offset w j (gatePads j))
        (s + flips w gatePads) (g, select c ℓ (z + fun v => (others v).key)) =
      let T := Γ.entries ((Γ.fix mul₀ target c selected w factors).coins (fun v => (others v).view mul₀) gatePads)
      (T, combine T s + (∑ v, mul₀ (selected v).factors + ∑ j, Γ.mul (factors j)) + c Γ.wanted • target) := by
  generalize hω : (Γ.fix mul₀ target c selected w factors).coins (fun v => (others v).view mul₀) gatePads = ω
  have coins : Coins.ofPads mul₀ target (select c selected others) gatePads (factors + fun j => Γ.offset w j (gatePads j)) = ω := by
    rw [← hω, Coins.ofPads, Fixed.coins, Coins.mk.injEq]
    refine ⟨rfl, ?_, ?_, rfl, rfl⟩ <;> funext v β <;> by_cases h : β = c v <;> simp only [fix, select, Pad.view, h, ite_true, ite_false]
  have ciphertexts : (fun v β => select c ℓ (z + fun v => (others v).key) v β + (select c selected others v β).key) =
      select c (fun v => ℓ v + (selected v).key) z := by
    funext v β
    by_cases h : β = c v <;> simp only [select, h, ite_true, ite_false, Pi.add_apply, add_assoc, add_same, add_zero]
  have circle := closing_the_circle (ω := ω) (E := fun v => mul₀ (selected v).factors) bilinear run fun v => by
    simp only [← hω, fix, Fixed.coins, select, Pad.view, ite_true]
  have parts : ω.gatePad = gatePads ∧ ω.target = target := hω ▸ ⟨rfl, rfl⟩
  have unmasked (j : Fin t) : ω.mask j + Γ.offset w j (gatePads j) = factors j := by
    simp only [← hω, fix, Fixed.coins, add_assoc, add_same, add_zero]
  have cancel (flipped E τK Ts : V) : flipped + E + τK + (Ts + flipped) = Ts + E + τK := by mod_two
  simp only [output, coins, ciphertexts, circle, parts, unmasked, combine_add_key, cancel]

omit [Finite V] in
/-- **The secret and the noise can be drawn first.** The masks, s' and the labels that are not selected are uniform. So are their
translates: the factors in the noise, s and z. We draw these instead, independently of the pads. -/
theorem draw_noise_first (bilinear : IsBilinear Γ.mul) (decrypts : Γ.Decrypts known g c ℓ) (target : V)
    (selected : I → Pad k V F) :
    ∃ φ : (Fin t → L × R) → (I → Str k) → Fixed V L R I k k' t, ∀ others (gatePads : Fin t → Pad k' V (L × R)),
      (law fun ((masks, s', labels) : (Fin t → L × R) × (Entry I k' t → F2) × (I → Str k)) =>
        Γ.output mul₀ known target (select c selected others) gatePads masks s' (g, select c ℓ labels)) =
      law fun ((factors, s, z) : (Fin t → L × R) × (Entry I k' t → F2) × (I → Str k)) =>
        let T := Γ.entries ((φ factors z).coins (fun v => (others v).view mul₀) gatePads)
        (T, combine T s + (∑ v, mul₀ (selected v).factors + ∑ j, Γ.mul (factors j)) + c Γ.wanted • target) := by
  choose w run using fun z => decrypts (select c (fun v => ℓ v + (selected v).key) z)
  have keys (z : I → Str k) :
      (fun v => ℓ v + select c (fun v => ℓ v + (selected v).key) z v (c v)) = fun v => (selected v).key := by
    simp only [select, ite_true, add_same_left]
  simp only [keys] at run
  refine ⟨fun factors z => Γ.fix mul₀ target c selected (w z) factors, fun others gatePads => ?_⟩
  rw [← law_comp (law_translate (fun z j => Γ.offset (w z) j (gatePads j)) (fun z => flips (w z) gatePads)
    fun v => (others v).key)]
  refine law_congr ?_
  rintro ⟨factors, s, z⟩
  dsimp only
  rw [output_eq mul₀ bilinear (run z)]

variable [Bits V] [LinearBits V] {S B : ℕ} {ε : ℝ} {mul₀ inputPad gatePad}

/-- **The reduction reaches its aim,** for every g and c. -/
theorem reduction_works (bilinear : IsBilinear Γ.mul) (decrypts : Γ.Decrypts known g c ℓ)
    (input_pads : Pseudorandom (inputPad.map (Pad.view mul₀)) (S + B ^ 2 + B ^ 2) ε)
    (gate_pads : Pseudorandom (gatePad.map (Pad.view Γ.mul)) (S + B ^ 2 + 1) ε)
    (short_pads : len (I → (Fin k → V) × V) < B) (short_output : len ((Entry I k' t → V) × V) < B) :
    ((Γ.reduction mul₀ known inputPad gatePad).bind fun f => law fun labels => f (g, select c ℓ labels))
      ≈[S, (Fintype.card I + t) * ε]
    aim (Entry I k' t) (leftBehind I t (inputPad.map fun p => mul₀ p.factors) Γ.mul) (c Γ.wanted) := by
  choose φ same_law using draw_noise_first (k' := k') mul₀ bilinear decrypts
  have short_entries : len (Entry I k' t → V) < B := by rw [len_prod] at short_output; omega
  -- With everything else fixed, T looks uniform, and the output is an affine function of T.
  have fixed (φ : Fixed V L R I k k' t) (s : Entry I k' t → F2) (E K : V) :=
    Indist.map (s' := S) (Γ.entries_look_uniform φ input_pads gate_pads short_pads short_entries.le)
      (hasCirc_of_affine (f := fun T => (T, combine T s + E + K)) (by unfold combine; fun_prop) short_entries short_output.le) le_rfl
  have averaged := Indist.bind (unif V) fun target => Indist.bind (inputPad.iid I) fun selected =>
    Indist.bind (unif ((Fin t → L × R) × (Entry I k' t → F2) × (I → Str k))) fun u =>
      fixed (φ target selected u.1 u.2.2) u.2.1 (∑ v, mul₀ (selected v).factors + ∑ j, Γ.mul (u.1 j)) (c Γ.wanted • target)
  refine (congrArg₂ (Indist S _) ?_ ?_).mpr averaged <;> ext ψ
  · simp only [reduction, iid_select inputPad c, entriesLaw, Law.pi_map, Law.bind_eq, Law.pure_eq, Law.ex_bind, Law.ex_map,
      Law.ex_pure, ex_law]
    refine Law.ex_congr _ fun target => Law.ex_congr _ fun selected => ?_
    rw [Law.ex_comm (inputPad.iid I), Law.ex_comm (unif (_ × _))]
    refine Law.ex_congr _ fun gatePads => ?_
    rw [Law.ex_comm (unif (_ × _))]
    refine Law.ex_congr _ fun others => ?_
    simpa only [ex_law, ex_unif_pair] using congrArg (·.ex ψ) (same_law target selected others gatePads)
  · simp only [aim, noisySample, leftBehind, Law.pi_map, Law.ex_bind, Law.ex_map, ex_law, ex_unif_pair, Law.ex_const]

omit [Finite V] [AddCommGroup L] [Module F2 L] [Finite L] [AddCommGroup R] [Module F2 R] [Finite R] in
/-- For fixed coins the output is an affine function of g and the labels. -/
theorem output_affine [Bits X] (affine : IsAffine known) (target inputPads) (gatePads : Fin t → Pad k' V (L × R)) (masks s') :
    IsAffine (Γ.output mul₀ known target inputPads gatePads masks s') := by
  have in_known_bits (ω : Coins V L R I k k' t) : IsAffine (Γ.knownPart ω) :=
    ((IsAffine.sum _ fun i => (IsAffine.of_F2 (· • Γ.arrives ω (.known i))).comp (.apply i)).add (.const _)).add (.const _)
  have encrypt : IsAffine fun x : X × (I → F2 → Str k) => (x.1, fun v β => x.2 v β + (inputPads v β).key) := by fun_prop
  let ω := Coins.ofPads mul₀ target inputPads gatePads masks
  exact (IsAffine.const (Γ.entries ω)).prodMk
    (((in_known_bits ω).comp (affine.comp encrypt)).add (.const (combine (Γ.entries ω) s')))

end Garbler
end ThreeXors.KinderWorld
