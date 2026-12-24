import OneWayToHiding.Memory.Registers

/-! # Operations chosen by an address

Each is one use of the pattern "fetch, apply, put back". A condition on the address is a table that fetches a one. -/

noncomputable section
namespace OneWayToHiding.Memory
open Matrix Shared.Quantum Function
variable {a b m : ℕ} {Q α ι : Type} (address : Address (Control m) α)

/-! ## Two kinds of table -/

/-- Fetch a one to the places `i` with `φ A i`. -/
def fetchOnes (place : ι → Place a b m) (injective : Injective place) (φ : α → ι → Bool) : Fetch Q (Control m) (Place a b m) α ι :=
  ⟨address, place, fun A i => bif φ A i then .one else .stay, injective, fun A i j q => by cases h : φ A i <;> simp [h]⟩

/-- Fetch one of her registers, if the address names one. -/
def fetchRegister (place : ι → Place a b m) (injective : Injective place) (register : α → Option (ι ↪ Q)) :
    Fetch Q (Control m) (Place a b m) α ι :=
  ⟨address, place, fun A i => (register A).elim .stay fun w => .hers (w i), injective, fun A i j q => by
    show (register A).elim _ _ = _ → (register A).elim _ _ = _ → _
    rcases register A with _ | w
    · exact nofun
    · exact fun hi hj => w.injective (Source.hers.inj (hi.trans hj.symm))⟩

/-- Add `v` to one of her registers, if there is one. -/
def addTo (register : Option (ι ↪ Q)) (v : ι → Bool) (z : Q → Bool) : Q → Bool := register.elim z fun w => addInto w v z

/-- The content of one of her registers, or zero. -/
def content (register : Option (ι ↪ Q)) (z : Q → Bool) : ι → Bool := register.elim (fun _ => false) fun w => z ∘ w

theorem selects_fetchOnes {place : ι → Place a b m} {injective : Injective place} {φ : α → ι → Bool} {A : α} {r : Registers a m}
    (same : φ (address.read r.control) = φ A) (ψ : Ket (Q → Bool)) (y : Bits b) :
    (fetchOnes address place injective φ).Selects A (withAncilla ψ (r.ancillas y)) :=
  Fetch.selects_withAncilla _ ψ (congrArg (fun (c : ι → Bool) i => bif c i then (.one : Source Q) else .stay) same)

variable [DecidableEq Q]

theorem fetchOnes_value [Fintype ι] {place : ι → Place a b m} (injective : Injective place) (φ : α → ι → Bool) (A : α)
    (i : ι) (z : Q → Bool) {r : Registers a m} {y : Bits b} (rests : r.ancillas y (.bench (place i)) = false) :
    Sum.elim z (r.ancillas y) ((fetchOnes address place injective φ).swaps A (.inr (.bench (place i)))) = φ A i := by
  refine (congrArg (Sum.elim z (r.ancillas y)) ((fetchOnes address place injective φ).swaps_bench A i)).trans ?_
  simp only [Fetch.entry, fetchOnes]
  cases φ A i
  exacts [rests, rfl]

variable [Fintype Q] (O side : Oracle a b) (S : Set (Bits a)) (r : Registers a m) (ψ : Ket (Q → Bool))

/-! ## An operator on a control qubit, under a condition -/

def applyIf (φ : α → Bool) (t : Control m) (M : Op Bool) : Program a b (Q ⊕ Work a b m) :=
  (fetchOnes address (fun _ : Unit => .gate .turn) (fun _ _ _ => rfl) fun A _ => φ A).around
    [.gate (controlledOn (.inr (.control t)) (· (.inr (.bench (.gate .turn)))) M)]

theorem applyIf_held {φ : α → Bool} {t : Control m} {M : Op Bool} (hM : IsUnitary M)
    (ignores : ∀ v, φ (address.read (r.set t v).control) = φ (address.read r.control)) :
    (applyIf address φ t M).op O side S *ᵥ held b r ψ =
      if φ (address.read r.control) then ∑ v, M v (r.control t) • held b (r.set t v) ψ else held b r ψ := by
  set N := if φ (address.read r.control) then M else 1 with hN
  have each (y : Bits b) : (applyIf address φ t M).op O side S *ᵥ withAncilla ψ (r.ancillas y) =
      ∑ v, N v (r.control t) • withAncilla ψ ((r.set t v).ancillas y) := by
    refine Fetch.around_mulVec _ (address.read r.control) (Fetch.selects_withAncilla _ ψ rfl) (fun x hx => ?_) ?_
    · rw [Finset.sum_apply]
      exact Finset.sum_eq_zero fun v _ =>
        mul_eq_zero_of_right _ (selects_fetchOnes address (φ := fun A (_ : Unit) => φ A) (funext fun _ => ignores v) ψ y x hx)
    · rw [Program.op_cons, Program.op_nil, one_mul,
        (isGate_controlledOn (q := .inr (.bench (.gate .turn))) (by simp) (by simp) (fun c _ => c) hM).op_gate,
        onWires_controlledOn, Equiv.coe_toEmbedding, Fetch.swaps_control, controlledOn, onQubit_withAncilla (M := N)]
      · simp only [Registers.update_ancillas]; rfl
      · intro z v
        rw [Registers.update_ancillas]
        exact congrArg (fun c : Bool => if c then M else 1)
          (fetchOnes_value address (place := fun _ : Unit => .gate .turn) _ (fun A _ => φ A) _ () z (r := r.set t v) (y := y) rfl)
  split_ifs at hN ⊢
  · simp only [held, mulVec_smul, mulVec_sum, each, hN, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]; simp only [mul_comm]
  · refine mulVec_held fun y => ?_
    have same : (r.set t (r.control t)).ancillas y = r.ancillas y := (r.update_ancillas y t _).symm.trans (update_eq_self _ _)
    rw [each, hN, ← same]
    cases r.control t <;> simp [-Registers.set]

/-! ## Changing the sign by one of her qubits, under a condition -/

def signIf (φ : α → Bool) (q : Q) : Program a b (Q ⊕ Work a b m) :=
  Fetch.around ⟨address, fun _ : Unit => .gate .target, fun A _ => bif φ A then .hers q else .stay, fun _ _ _ => rfl,
    fun _ _ _ _ _ _ => rfl⟩ [.gate (signFlip (.inr (.bench (.gate .target))))]

theorem signIf_held (φ : α → Bool) (q : Q) :
    (signIf address φ q).op O side S *ᵥ held b r ψ = held b r (if φ (address.read r.control) then signFlip q *ᵥ ψ else ψ) := by
  refine mulVec_held fun y => Fetch.around_mulVec _ (address.read r.control) (Fetch.selects_withAncilla _ _ rfl)
    (Fetch.selects_withAncilla _ _ rfl) ?_
  have renamed (F : Fetch Q (Control m) (Place a b m) α Unit) (A : α) (h : F.place () = .gate .target) :
      onWires (F.swaps A).toEmbedding (signFlip (.inr (.bench (.gate .target)))) = signFlip (F.entry A ()) := by
    rw [← F.swaps_bench, ← h]; exact onWires_diagonal ..
  rw [Program.op_cons, Program.op_nil, one_mul, (isGate_signFlip _).op_gate, renamed _ _ rfl]
  refine ext_elim fun z c => ?_
  simp only [Fetch.entry, signFlip, mulVec_diagonal, withAncilla_elim]
  by_cases h : c = r.ancillas y <;> by_cases hφ : φ (address.read r.control) = true <;>
    simp [h, hφ, Source.wire, Registers.ancillas, mulVec_diagonal]

/-! ## Flipping bits of the clock -/

/-- Add the carry register to the clock. -/
def addCarries (L : List (Fin m)) : Program a b (Q ⊕ Work a b m) :=
  L.map fun k => .gate (basisMap (flipIf (.inr (.control (.clock k))) (· (.inr (.bench (.carry k))))))

theorem op_addCarries {L : List (Fin m)} (nodup : L.Nodup) : (addCarries (Q := Q) L).op O side S =
    basisMap fun x => addInto (fun k => .inr (.control (.clock k)))
      (fun k => decide (k ∈ L) && x (.inr (.bench (.carry k)))) x := by
  induction L with
  | nil => exact basisMap_id.symm.trans (congrArg basisMap (by ext; simp [addInto]))
  | cons j L ih =>
    obtain ⟨fresh, nodup⟩ := List.nodup_cons.1 nodup
    rw [addCarries, List.map_cons, Program.op_cons, ← addCarries, ih nodup,
      (isGate_flipIf [.inr (.bench (.carry j))] (by simp) (by simp) (by simp)).op_gate, basisMap_mul_basisMap]
    refine congrArg basisMap ?_
    ext x (_ | (k | _ | _ | _) | _ | _) <;> simp [addInto, flipIf, update_apply]
    by_cases e : k = j <;> simp [e, fresh]
    cases x (.inr (.bench (.carry j))) <;> simp

def flipClock (mask : α → Bits m) : Program a b (Q ⊕ Work a b m) :=
  (fetchOnes address .carry (fun _ _ => Place.carry.inj) mask).around (addCarries (List.finRange m))

/-- The new address must give the same mask, so that the second look-ups clear the carries. -/
theorem flipClock_held {mask : α → Bits m} {clock : Bits m}
    (flipped : ∀ k, xor (r.clock k) (mask (address.read r.control) k) = clock k)
    (same : mask (address.read { r with clock := clock }.control) = mask (address.read r.control)) :
    (flipClock address mask).op O side S *ᵥ held b r ψ = held b { r with clock := clock } ψ := by
  refine mulVec_held fun y => Fetch.around_mulVec _ (address.read r.control) (Fetch.selects_withAncilla _ _ rfl)
    (selects_fetchOnes address same ψ y) ?_
  rw [op_addCarries O side S (List.nodup_finRange m)]
  refine (onWires_basisMap_withAncilla ψ _ (g := id) (c' := { r with clock := clock }.ancillas y) fun z => ?_).trans (by simp)
  have value (k : Fin m) := fetchOnes_value address (place := .carry) (fun _ _ => Place.carry.inj) mask
    (address.read r.control) k z (r := r) (y := y) rfl
  rw [addInto_comp (Equiv.injective _)]
  simp only [Function.comp_apply, value, Fetch.swaps_control, List.mem_finRange, decide_true, Bool.true_and, addInto_inr]
  congr 2
  ext ((k | _ | _ | _) | (_ | _ | _ | _) | _) <;> simp [addInto, Registers.ancillas]
  rw [← flipped]; cases mask (address.read r.control) k <;> simp

/-! ## Tests and queries -/

/-- Fetch the input register that the address names. -/
def fetchInput (register : α → Option (Fin a ↪ Q)) : Fetch Q (Control m) (Place a b m) α (Fin a) :=
  fetchRegister address .input (fun _ _ => Place.input.inj) register

omit [Fintype Q] in
/-- It moves the content of her register to the bench, and leaves zeros behind. -/
theorem fetchInput_apply (register : α → Option (Fin a ↪ Q)) (clear : r.input = fun _ => false) (y : Bits b) (z : Q → Bool)
    {w : Option (Fin a ↪ Q)} (named : register (address.read r.control) = w) :
    (fetchInput address register).apply (Sum.elim z (r.ancillas y)) =
      Sum.elim (addTo w (content w z) z) ({ r with input := content w z }.ancillas y) := by
  refine Fetch.comp_swaps _ (address.read r.control) (fun i => ?_) fun q => ?_ <;>
    simp only [Fetch.entry, Fetch.bench, fetchInput, fetchRegister, named] <;> rcases w with _ | w
  · simp [Source.wire, Registers.ancillas, content, clear]
  · simp [Source.wire, Registers.ancillas, content, clear, addTo, addInto_apply w.injective]
  all_goals rcases q with q | (_ | _ | _ | _) | (_ | i | _ | _) | _ <;> intro h <;>
    first | rfl | exact ((h i).1 rfl).elim | exact (addInto_of_ne _ z fun i e => (h i).2 (congrArg Sum.inl e.symm)).symm

/-- Test the input register on the bench. -/
def testInput : Program a b (Q ⊕ Work a b m) :=
  [.test ⟨Sum.elim (fun i => .inr (.bench (.input i))) fun _ => .inr (.control .crucial), by rintro (i | i) (j | j) <;> simp⟩]

open Classical in
theorem testInput_held :
    testInput.op O side S *ᵥ held b r ψ = held b { r with crucial := xor r.crucial (decide (r.input ∈ S)) } ψ := by
  refine mulVec_held fun y => ?_
  rw [testInput, Program.op_cons, Program.op_nil, one_mul, Instruction.op, onWires_xorOracle_eq]
  refine (basisMap_withAncilla ψ (g := id) (c' := Registers.ancillas _ y) fun z => ?_).trans (by rw [basisMap_id, one_mulVec])
  rw [answer_eq_addInto]
  refine (addInto_inr (fun _ => .control .crucial) (fun _ => decide (r.input ∈ S)) z (r.ancillas y)).trans (congrArg _ ?_)
  ext ((_ | _ | _ | _) | (_ | _ | _ | _) | _) <;> by_cases h : r.input ∈ S <;> simp [addInto, Registers.ancillas, h]

def benchWires : Fin a ⊕ Fin b ↪ Q ⊕ Work a b m :=
  ⟨fun i => .inr (.bench (i.elim .input .answer)), by rintro (i | i) (j | j) <;> simp⟩

/-- Query the input on the bench, and add the answer to the register of hers that the address names, if any. -/
def ask (isSide : Bool) (register : α → Option (Fin b ↪ Q)) : Program a b (Q ⊕ Work a b m) :=
  (fetchRegister address .answer (fun _ _ => Place.answer.inj) register).around
    [.apply (bif isSide then .sideQuery benchWires else .query benchWires)]

theorem ask_held (isSide : Bool) (register : α → Option (Fin b ↪ Q)) : (ask address isSide register).op O side S *ᵥ held b r ψ =
    held b r (basisMap (addTo (register (address.read r.control)) ((bif isSide then side else O) r.input)) *ᵥ ψ) := by
  set f := bif isSide then side else O with hf
  set F := fetchRegister (a := a) address .answer (fun _ _ => Place.answer.inj) register with hF
  -- The answer is added to whatever has been fetched.
  have each {y y' : Bits b} {g : (Q → Bool) → Q → Bool}
      (h : ∀ z, addInto (fun i => F.entry (address.read r.control) i) (f r.input) (Sum.elim z (r.ancillas y)) =
        Sum.elim (g z) (r.ancillas y')) :
      (ask address isSide register).op O side S *ᵥ withAncilla ψ (r.ancillas y) =
        withAncilla (basisMap g *ᵥ ψ) (r.ancillas y') := by
    refine F.around_mulVec (address.read r.control) (F.selects_withAncilla _ rfl) (F.selects_withAncilla _ rfl) ?_
    have query : (Instruction.apply (bif isSide then .sideQuery benchWires else .query benchWires)).op O side S =
        basisMap (answer (benchWires (Q := Q) (m := m)) f) := by
      rw [hf]; cases isSide <;> exact onWires_xorOracle_eq ..
    rw [Program.op_cons, Program.op_nil, one_mul, query]
    refine onWires_basisMap_withAncilla ψ _ fun z => ?_
    have asked : input benchWires (Sum.elim z (r.ancillas y) ∘ F.swaps (address.read r.control)) = r.input :=
      funext fun i => congrArg (Sum.elim z (r.ancillas y)) (F.swaps_elsewhere _ (k := .input i) fun _ => nofun)
    rw [answer_eq_addInto, asked, addInto_comp (Equiv.injective _), ← h]
    simp only [← Fetch.swaps_bench]; rfl
  simp only [hF, Fetch.entry, fetchRegister] at each
  generalize register (address.read r.control) = w at each
  rcases w with _ | w
  · -- Nothing has been fetched, so the answer permutes the terms of the uniform superposition.
    have shift : Involutive fun (y : Bits b) i => xor (y i) (f r.input i) := fun y => by simp
    rw [held, held, mulVec_smul, mulVec_sum]
    refine congrArg _ (Fintype.sum_equiv (shift.toPerm _) _ _ fun y => each fun z => ?_)
    refine (addInto_inr (fun i => .bench (.answer i)) _ z (r.ancillas y)).trans (congrArg _ ?_)
    ext (_ | (_ | _ | i | _) | _) <;> simp [addInto, Registers.ancillas, Involutive.toPerm, -Registers.control]
    cases f r.input i <;> simp
  · exact mulVec_held fun y => each fun z => addInto_inl w _ z _

end OneWayToHiding.Memory
