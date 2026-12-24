import ShannonKEM.Quantum.Chain.Streams
import ShannonKEM.Quantum.Games.Hybrids
/-!
# After planting, the ciphertext fits every message equally well

A planted slot satisfies the same equation as a selected one. So the planted game can be drawn in the
opposite order: first a uniform ciphertext and a vector for every slot, then the slot strings, and only
then the message. The message enters in one place: its stream has to yield the vectors of the slots
that it selects.
-/
noncomputable section
namespace ShannonKEM.KEM.Planting
open Classical Sum Function Params Chain
variable {P : Params}

variable (P) in
/-- A component of a ciphertext, or a slot string. -/
abbrev Component : Type := Bits (Fin P.k ⊕ Fin P.ℓA)

def componentOf (s : Fin P.slots) : Fin P.ℓB := ⟨s / 2 ^ P.code.b, Nat.div_lt_of_lt_mul s.2⟩

theorem selectedSlot_div (W) (μ : Bits (Fin P.m)) (j : ℕ) :
    P.code.selectedSlot W μ j / 2 ^ P.code.b = j := by
  rw [Slots.MessageCode.selectedSlot, Slots.MessageCode.slotNumber, Nat.mul_add_div (Nat.two_pow_pos _),
    ReedSolomon.val, Nat.div_eq_of_lt (toNumber_lt ..), add_zero, Nat.div_add_mod']

/-- The slot that a message selects in each component. -/
def selected (H : P.Hash) (tag : Bits (Fin 1856)) (μ : Bits (Fin P.m)) (j : Fin P.ℓB) : Fin P.slots :=
  ⟨P.code.selectedSlot (masks H tag) μ j, by
    rw [Params.slots, mul_comm, ← Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), selectedSlot_div]
    exact j.2⟩

theorem componentOf_selected (H : P.Hash) (tag μ) : LeftInverse componentOf (selected H tag μ) :=
  fun _ => Fin.ext (selectedSlot_div ..)

/-! ## Changing the slot strings -/

/-- Add `Δ s` to the string of slot `s`. -/
def addToSlots (H : P.Hash) (pk : P.PublicKey) (Δ : Fin P.slots → Component P) : P.Hash :=
  addToRows H (pk ∘ inl) fun i => if h : P.k ≤ i ∧ i - P.k < P.slots then Δ ⟨i - P.k, h.2⟩ else 0

section
variable (H : P.Hash) (pk : P.PublicKey) (Δ Δ' : Fin P.slots → Component P)

theorem masks_addToSlots : masks (addToSlots H pk Δ) = masks H := masks_congr (agree_addToRows _ _ _ 2)

theorem mask_addToSlots : mask (addToSlots H pk Δ) = mask H := mask_congr (agree_addToRows _ _ _ 2)

theorem selected_addToSlots : selected (addToSlots H pk Δ) = selected H := by
  funext tag μ j
  simp only [selected, masks_addToSlots]

theorem row_addToSlots (size : Sizes P) (s : Fin P.slots) :
    row (addToSlots H pk Δ) (pk ∘ inl) (P.k + s) = row H (pk ∘ inl) (P.k + s) + Δ s := by
  rw [addToSlots, row_addToRows _ _ _ size.row (by have := size.row; have := size.slots; omega)]
  simp

theorem extendedMatrix_addToSlots (size : Sizes P) :
    extendedMatrix (addToSlots H pk Δ) pk = extendedMatrix H pk := by
  have : matrix (addToSlots H pk Δ) (pk ∘ inl) = matrix H (pk ∘ inl) :=
    congrArg Matrix.of <| funext fun i => by
      rw [addToSlots, row_addToRows _ _ _ size.row (by have := size.row; omega),
        dite_eq_right (by omega), add_zero]
  simp only [extendedMatrix, this]

theorem addToSlots_addToSlots : addToSlots (addToSlots H pk Δ) pk Δ' = addToSlots H pk (Δ + Δ') := by
  funext q p
  simp only [addToSlots, addToRows, Pi.add_apply, add_assoc]
  refine congrArg (H q p + ·) ?_
  split_ifs <;> (try simp only [slice, bitAt]; split_ifs) <;> rfl

theorem addToSlots_setCoins (seed x c) :
    addToSlots (setCoins seed x H c) pk Δ = setCoins seed x (addToSlots H pk Δ) c := by
  funext q
  by_cases use : useOf q = 1
  · have outside (H : P.Hash) : ¬ InStream seed x H q := fun h => absurd (use.symm.trans h.2.1) (by decide)
    simp only [addToSlots, addToRows, setCoins_of_not_inStream (outside _)]
  · have same (H : P.Hash) : addToSlots H pk Δ q = H q := agree_addToRows _ _ _ _ use q rfl
    have sum : chainSum (addToSlots H pk Δ) = chainSum H := chainSum_congr (agree_addToRows _ _ _ 6)
    funext i
    rw [same, setCoins, setCoins, sum]
    simp only [extend_def, same]

end

/-- Change all slot strings so that the components `z` leave the syndrome of `b s` in slot `s`. -/
def fitSlots (H : P.Hash) (pk : P.PublicKey) (tag : Bits (Fin 1856))
    (b : Fin P.slots → Bits (Fin (64 * P.t))) (z : Fin P.ℓB → Component P) : P.Hash :=
  addToSlots H pk fun s => z (componentOf s) + (row H (pk ∘ inl) (P.k + s) + mask H tag s) +
    syndrome (extendedMatrix H pk) (vectorOf P (b s))

/-- The components of an honest ciphertext. -/
def components (H : P.Hash) (pk : P.PublicKey) (tag : Bits (Fin 1856)) (μ : Bits (Fin P.m))
    (v : Fin P.ℓB → Bits (Fin (64 * P.t))) (j : Fin P.ℓB) : Component P :=
  syndrome (extendedMatrix H pk) (vectorOf P (v j)) +
    (row H (pk ∘ inl) (P.k + selected H tag μ j) + mask H tag (selected H tag μ j))

/-- A stream from its parts. -/
def streamOf (K : Seed) (tag : Bits (Fin 1856)) (filling : Bits (Fin P.fill))
    (v : Fin P.ℓB → Bits (Fin (64 * P.t))) : Bits (CoinPosition P) :=
  K ⧺ tag ⧺ (fun p => v p.1 p.2) ⧺ filling

variable (size : Sizes P) (pk : P.PublicKey) (x : P.Point)
include size

/-- The selected slots already fit, with the sender's own vectors. -/
theorem plant_eq (H : P.Hash) (K tag filling v) (b : Fin P.slots → Bits (Fin (64 * P.t))) :
    let H' := setCoins (pk ∘ inl) x H (streamOf K tag filling v)
    (plant H' pk x fun s => syndrome (extendedMatrix H' pk) (vectorOf P (b s))) =
      setCoins (pk ∘ inl) x (fitSlots H pk tag (extend (selected H tag (x ∘ inr)) v b)
        (components H pk tag (x ∘ inr) v)) (streamOf K tag filling v) := by
  intro H'
  have h : SameOff x H H' := sameOff_setCoins
  have ct : encrypt H' pk x = assemble (x ∘ inl) tag (components H pk tag (x ∘ inr) v) filling :=
    encrypt_setCoins size rfl
  rw [fitSlots, ← addToSlots_setCoins]
  simp only [plant, ct, remainder, masks_congr (h.agree 2), mask_congr (h.agree 2),
    row_congr (h.agree 1), extendedMatrix_congr (h.agree 1)]
  refine congrArg (addToRows H' _) (funext fun i => ?_)
  by_cases slot : P.k ≤ i ∧ i - P.k < P.slots
  swap
  · rw [dite_eq_right slot, dite_eq_right fun h => slot ⟨h.1, h.2.1⟩]
  rw [dite_eq_left slot]
  by_cases own : ∃ j, selected H tag (x ∘ inr) j = ⟨_, slot.2⟩
  · obtain ⟨j, hj⟩ := own
    have eq : i - P.k = selected H tag (x ∘ inr) j := congrArg Fin.val hj.symm
    rw [dite_eq_right fun h => h.2.2 (by simp only [eq, selected, selectedSlot_div]; rfl), ← hj]
    simp only [(componentOf_selected H tag _).injective.extend_apply, componentOf_selected H tag _ j,
      components, add_add_cancel, ZModModule.add_self]
  · rw [dite_eq_left ⟨slot.1, slot.2, fun e => own ⟨componentOf ⟨_, slot.2⟩, Fin.ext e.symm⟩⟩]
    simp only [extend_apply' _ _ _ own]
    rfl

/-- The slot strings are one-time pads for the components, and planting erases them. -/
theorem components_uniform (tag) (v : (Fin P.ℓB → Fin P.slots) → Fin P.ℓB → Bits (Fin (64 * P.t)))
    (b) (Φ : P.Hash → ℝ) :
    (unif P.Hash).ex (fun H => Φ (fitSlots H pk tag b
      (components H pk tag (x ∘ inr) (v (selected H tag (x ∘ inr)))))) =
    (unif _).ex fun z => (unif P.Hash).ex fun H => Φ (fitSlots H pk tag b z) := by
  let z (H) := components H pk tag (x ∘ inr) (v (selected H tag (x ∘ inr)))
  have shift (d : Fin P.ℓB → Component P) : (unif P.Hash).ex (fun H => Φ (fitSlots H pk tag b (z H))) =
      (unif P.Hash).ex fun H => Φ (fitSlots H pk tag b (z H + d)) := by
    let T (H) := addToSlots H pk fun s => d (componentOf s)
    have twice (H) : T (T H) = H := addToRows_addToRows ..
    refine (ex_unif_equiv ⟨T, T, twice, twice⟩ _).symm.trans
      (Law.ex_congr _ fun H => congrArg Φ ?_)
    show fitSlots (T H) pk tag b (z (T H)) = _
    simp only [T, fitSlots, addToSlots_addToSlots]
    refine congrArg (addToSlots H pk) (funext fun s => ?_)
    simp only [z, components, Pi.add_apply, selected_addToSlots, row_addToSlots _ _ _ size,
      mask_addToSlots, extendedMatrix_addToSlots _ _ _ size, componentOf_selected H tag _ _]
    have cancel : ∀ d a b c e f g : Bit,
        d + (a + (b + d + c) + (e + d + f) + g) = a + (b + c) + d + (e + f) + g := by decide
    exact funext fun r => cancel ..
  rw [Law.ex_comm, ← Law.ex_congr _ fun H => ex_unif_comp (law_add_left (z H)) _, Law.ex_comm,
    ← Law.ex_congr _ shift, Law.ex_const]

omit size in
variable (P) in
/-- What is drawn before the message: the tag, the filling, bits for every slot, and the components. -/
abbrev Shape : Type := Bits (Fin 1856) × Bits (Fin P.fill) ×
  (Fin P.slots → Bits (Fin (64 * P.t))) × (Fin P.ℓB → Component P)

def Shape.hash (σ : Shape P) (H : P.Hash) : P.Hash := fitSlots H pk σ.1 σ.2.2.1 σ.2.2.2

omit size in
theorem Shape.agree (σ : Shape P) (H : P.Hash) (use : ℕ) (h : use ≠ 1 := by decide) :
    Agree use (σ.hash pk H) H := by
  rw [Shape.hash, fitSlots, addToSlots]
  exact agree_addToRows H _ _ use h

def Shape.ciphertext (σ : Shape P) (salt : Bits (Fin 256)) : P.Ciphertext :=
  assemble salt σ.1 σ.2.2.2 σ.2.1

/-- Give the point `x` the stream that encrypts it to this ciphertext, with the pre-key `K`. -/
def Shape.opened (σ : Shape P) (K : Seed) (H : P.Hash) : P.Hash :=
  setCoins (pk ∘ inl) x H (streamOf K σ.1 σ.2.1 fun j => σ.2.2.1 (selected H σ.1 (x ∘ inr) j))

theorem encrypt_opened (σ : Shape P) (K H) :
    encrypt (σ.opened pk x K (σ.hash pk H)) pk x = σ.ciphertext (x ∘ inl) := by
  suffices fits : components (σ.hash pk H) pk σ.1 (x ∘ inr)
      (fun j => σ.2.2.1 (selected (σ.hash pk H) σ.1 (x ∘ inr) j)) = σ.2.2.2 by
    rw [Shape.ciphertext, ← fits]
    exact encrypt_setCoins size rfl
  funext j
  simp only [components, Shape.hash, fitSlots, selected_addToSlots, row_addToSlots _ _ _ size,
    mask_addToSlots, extendedMatrix_addToSlots _ _ _ size, componentOf_selected H σ.1 _ _]
  have cancel : ∀ s r z m : Bit, s + (r + (z + (r + m) + s) + m) = z := by decide
  exact funext fun r => cancel ..

/-- **The planted hash function, drawn in the opposite order.** -/
theorem planted_eq (Φ : P.Hash → ℝ) :
    (unif P.Hash).ex (fun H => P.slotVectors.ex fun e =>
      Φ (plant H pk x fun s => syndrome (extendedMatrix H pk) (e s))) =
    (unif Seed).ex fun K => (unif (Shape P)).ex fun σ => (unif P.Hash).ex fun H =>
      Φ (σ.opened pk x K (σ.hash pk H)) := by
  have slots (φ) : P.slotVectors.ex φ =
      (unif (Fin P.slots → Bits (Fin (64 * P.t)))).ex fun b => φ fun s => vectorOf P (b s) := by
    rw [← ex_unif_comp (law_curried (law_restrict (Ω := Bit)
      (e := fun p : Fin P.slots × Fin (64 * P.t) => Fin.mk _ (index_lt p.1 p.2))
      fun _ _ e => index_injective (Fin.mk.inj e)))]
    exact Law.ex_congr _ fun b => congrArg φ (funext (sampleVectors_eq size.weight b))
  have parts (φ) : (unif (Bits (CoinPosition P))).ex φ = (unif _).ex fun K => (unif _).ex fun tag =>
      (unif _).ex fun filling => (unif _).ex fun v => φ (streamOf K tag filling v) := by
    rw [← ex_unif_equiv ⟨fun p : _ × _ × _ × _ => streamOf p.1 p.2.1 p.2.2.1 p.2.2.2,
      fun c => (c ∘ inl, c ∘ inr ∘ inl, c ∘ inr ∘ inr ∘ inr, fun j p => c (inr (inr (inl (j, p))))),
      fun _ => rfl, fun _ => funext (by rintro (_ | _ | _ | _) <;> rfl)⟩]
    simp only [ex_unif_pair]
    rfl
  rw [ex_redraw (isPart_coins size (pk ∘ inl) x), parts]
  simp only [slots, ex_unif_pair]
  refine Law.ex_congr _ fun K => Law.ex_congr _ fun tag => Law.ex_congr _ fun filling => ?_
  let Ψ (H v b) := Φ (setCoins (pk ∘ inl) x (fitSlots H pk tag b (components H pk tag (x ∘ inr) v))
    (streamOf K tag filling v))
  calc _ = (unif P.Hash).ex fun H => (unif _).ex fun b =>
        Ψ H (fun j => b (selected H tag (x ∘ inr) j)) b := by
        -- The sender's bits and those of the other slots together are uniform.
        rw [Law.ex_comm]
        refine Law.ex_congr _ fun H => ?_
        have inj := (componentOf_selected H tag (x ∘ inr)).injective
        refine Eq.trans ?_ (ex_redraw (isPart_extend inj) _).symm
        simp only [inj.extend_apply]
        exact Law.ex_congr _ fun v => Law.ex_congr _ fun b => congrArg Φ (plant_eq size ..)
    _ = _ := by
        rw [Law.ex_comm]
        refine Law.ex_congr _ fun b => Eq.trans (Law.ex_congr _ fun H => ?_)
          (components_uniform size pk x tag (fun s j => b (s j)) b fun G => Φ (setCoins (pk ∘ inl) x G
            (streamOf K tag filling fun j => b (selected G tag (x ∘ inr) j))))
        simp only [Ψ, fitSlots, selected_addToSlots]

end ShannonKEM.KEM.Planting
