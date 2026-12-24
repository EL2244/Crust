import OneWayToHiding.Memory.HerGates
import OneWayToHiding.Memory.Registers

/-! # One of her gates, chosen by an address

Four look-ups fetch the qubits of the gate. The bench then applies all three shapes in turn, and what has been fetched
switches off two of them. With the four look-ups that put the qubits back, this makes eleven gates.

The paper has thirteen, because it looks up separately whether the gate is a memory access. Here an access is signalled by
fetching ones as both the second control and the control of the reflection, which no other gate does. -/

noncomputable section
namespace OneWayToHiding.Memory
open Matrix Shared.Quantum Function
variable {a b m : ℕ} {I Q α : Type}

/-! ## An access under a condition -/

/-- The access with `g` as one more address bit. Where that is 0, the entry is the data qubit itself. -/
def guarded (array : Access I) (g : I) : Access I :=
  ⟨array.bits + 1, fun A => bif A 0 then array.array fun i => A i.succ else array.data, Fin.cons g array.address, array.data⟩

theorem apply_guarded [DecidableEq I] {array : Access I} {g : I} (data : g ≠ array.data) (entries : ∀ A, g ≠ array.array A)
    (x : I → Bool) : (guarded array g).apply x = bif x g then array.apply x else x := by
  show (let y := x ∘ Equiv.swap array.data (bif x g then array.array (x ∘ array.address) else array.data)
    if y ∘ (Fin.cons g array.address : Fin (array.bits + 1) → I) = x ∘ Fin.cons g array.address then y else x) = _
  cases x g
  · simp
  · simp only [Fin.comp_cons, Fin.cons_inj, Bool.cond_true, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne data (entries _), true_and,
      Access.apply]

abbrev Role.qubit (role : Role) : Q ⊕ Work a b m := .inr (.bench (.gate role))

def herAccess (a b m : ℕ) (array : Access Q) : Access (Q ⊕ Work a b m) :=
  guarded (guarded (array.map Embedding.inl) Role.second.qubit) Role.turn.qubit

theorem apply_herAccess [DecidableEq Q] (array : Access Q) (x : Q ⊕ Work a b m → Bool) : (herAccess a b m array).apply x =
    bif x Role.turn.qubit && x Role.second.qubit then Sum.elim (array.apply (x ∘ Sum.inl)) (x ∘ Sum.inr) else x := by
  have entries (A : Bits (array.bits + 1)) :
      (Role.turn.qubit : Q ⊕ Work a b m) ≠ bif A 0 then .inl (array.array fun i => A i.succ) else .inl array.data := by
    cases A 0 <;> exact Sum.inr_ne_inl
  rw [herAccess, apply_guarded (array := guarded (array.map Embedding.inl) _) Sum.inr_ne_inl entries,
    apply_guarded (array := array.map Embedding.inl) Sum.inr_ne_inl fun _ => Sum.inr_ne_inl, Access.apply_map, overwrite_inl]
  cases x Role.turn.qubit <;> rfl

/-! ## The bench -/

variable [Fintype Q] [DecidableEq Q] (u : ℝ) (array : Access Q)

/-- Apply `M` to the target, under a condition on two other places. -/
def benchGate (i j : Role) (g : Bool → Bool → Bool) (M : Op Bool) : Op (Q ⊕ Work a b m → Bool) :=
  controlledOn Role.target.qubit (fun x => g (x i.qubit) (x j.qubit)) M

def allShapes : Program a b (Q ⊕ Work a b m) :=
  [.gate (benchGate .first .second and (basisMap not)), .gate (benchGate .second .turn (!· && ·) (reflection u)),
    .apply (.access (herAccess a b m array))]

/-- The renaming `π` brings the row to the bench, and leaves her other qubits in place. -/
structure Brings (π : Equiv.Perm (Q ⊕ Work a b m)) (row : Role → Source Q) : Prop where
  bench : ∀ role, π role.qubit = (row role).wire (.gate role)
  others : ∀ q, (∀ role, row role ≠ .hers q) → π (.inl q) = .inl q

namespace Brings
variable {π : Equiv.Perm (Q ⊕ Work a b m)} {row : Role → Source Q} (h : Brings π row) (r : Registers a m) (y : Bits b)
include h

omit [Fintype Q] [DecidableEq Q] in
theorem value (z : Q → Bool) (role : Role) : Sum.elim z (r.ancillas y) (π role.qubit) = (row role).value z := by
  rw [h.bench]; cases row role <;> rfl

theorem gate_off {i j : Role} (hi : i ≠ .target) (hj : j ≠ .target) {g : Bool → Bool → Bool}
    (off : ∀ z, g ((row i).value z) ((row j).value z) = false) (M : Op Bool) (ψ : Ket (Q → Bool)) :
    onWires π.toEmbedding (benchGate i j g M) *ᵥ withAncilla ψ (r.ancillas y) = withAncilla ψ (r.ancillas y) := by
  rw [benchGate, onWires_controlledOn]
  refine controlledOn_idle (fun x v => by simp [update_apply, hi, hj]) M fun x fires => ?_
  rw [← Sum.elim_comp_inl_inr x] at fires ⊢
  refine (withAncilla_elim ..).trans (ite_eq_right fun e => ?_)
  simp only [e, Function.comp_apply, Equiv.coe_toEmbedding, h.value, off, Bool.false_eq_true] at fires

theorem gate_on {t : Q} (target : row .target = .hers t) (i j : Role) (g : Bool → Bool → Bool) (M : Op Bool) (ψ : Ket (Q → Bool)) :
    onWires π.toEmbedding (benchGate i j g M) *ᵥ withAncilla ψ (r.ancillas y) =
      withAncilla (controlledOn t (fun z => g ((row i).value z) ((row j).value z)) M *ᵥ ψ) (r.ancillas y) := by
  rw [benchGate, onWires_controlledOn, Equiv.coe_toEmbedding, h.bench .target, target, Source.wire, controlledOn_withAncilla]
  simp only [Function.comp_apply, h.value]

theorem access_off (off : ∀ z, ((row .turn).value z && (row .second).value z) = false) (ψ : Ket (Q → Bool)) :
    onWires π.toEmbedding (basisMap (herAccess a b m array).apply) *ᵥ withAncilla ψ (r.ancillas y) =
      withAncilla ψ (r.ancillas y) := by
  refine (onWires_basisMap_withAncilla ψ π (g := id) (c' := r.ancillas y) fun z => ?_).trans (by simp)
  simp only [apply_herAccess, Function.comp_apply, h.value, off, Bool.cond_false, id]

theorem access_on (turn : row .turn = .one) (second : row .second = .one) (none : ∀ q role, row role ≠ .hers q)
    (ψ : Ket (Q → Bool)) :
    onWires π.toEmbedding (basisMap (herAccess a b m array).apply) *ᵥ withAncilla ψ (r.ancillas y) =
      withAncilla (basisMap array.apply *ᵥ ψ) (r.ancillas y) := by
  have fixed (q : Q) := h.others q (none q)
  refine onWires_basisMap_withAncilla ψ π fun z => ?_
  simp only [apply_herAccess, Function.comp_apply, h.value, turn, second, Source.value, Bool.and_self, Bool.cond_true]
  ext (q | w)
  · simp [comp_def, fixed]
  · rcases hw : π (.inr w) with q | w'
    · cases π.injective (hw.trans (fixed q).symm)
    · simp [hw]

end Brings

/-- Every shape is performed by some row. -/
theorem exists_row (a b m : ℕ) (U : Op (Q → Bool)) : ∃ row : Role → Source Q, Distinct row ∧ (Shape u array U →
    ∀ (π : Equiv.Perm (Q ⊕ Work a b m)), Brings π row → ∀ (O side : Oracle a b) S (r : Registers a m) y ψ,
      onWires π.toEmbedding ((allShapes u array).op O side S) *ᵥ withAncilla ψ (r.ancillas y) =
        withAncilla (U *ᵥ ψ) (r.ancillas y)) := by
  by_cases shape : Shape u array U
  swap
  · exact ⟨fun _ => .stay, nofun, fun h => (shape h).elim⟩
  have toffoli : IsGate (benchGate .first .second and (basisMap not) : Op (Q ⊕ Work a b m → Bool)) :=
    isGate_controlledOn (by simp) (by simp) _ isUnitary_not
  have turn : IsGate (benchGate .second .turn (!· && ·) (reflection u) : Op (Q ⊕ Work a b m → Bool)) :=
    isGate_controlledOn (by simp) (by simp) (!· && ·) (isUnitary_reflection u)
  simp only [allShapes, Program.op_cons, Program.op_nil, one_mul, toffoli.op_gate, turn.op_gate]
  simp only [Instruction.op, Operation.op, onWires_mul, ← mulVec_mulVec]
  cases shape with
  | idle =>
    refine ⟨fun _ => .stay, nofun, fun _ π h _ _ _ r y ψ => ?_⟩
    rw [h.gate_off r y (i := .first) (j := .second) nofun nofun fun _ => rfl,
      h.gate_off r y (i := .second) (j := .turn) nofun nofun fun _ => rfl, h.access_off array r y fun _ => rfl, one_mulVec]
  | toffoli t c₁ c₂ h₁ h₂ h₃ =>
    refine ⟨fun | .target => .hers t | .first => c₁ | .second => c₂ | .turn => .stay, ?_, fun _ π h _ _ _ r y ψ => ?_⟩
    · intro i j q; cases i <;> cases j <;> grind
    · rw [h.gate_on r y rfl, h.gate_off r y (i := .second) (j := .turn) (g := (!· && ·)) nofun nofun fun _ => Bool.and_false _,
        h.access_off array r y fun _ => rfl]
  | turn t c hc =>
    refine ⟨fun | .target => .hers t | .first | .second => .stay | .turn => c, ?_, fun _ π h _ _ _ r y ψ => ?_⟩
    · intro i j q; cases i <;> cases j <;> grind
    · rw [h.gate_off r y (i := .first) (j := .second) nofun nofun fun _ => rfl, h.gate_on r y rfl,
        h.access_off array r y fun _ => Bool.and_false _]
      rfl
  | access =>
    refine ⟨fun | .target | .first => .stay | .second | .turn => .one, ?_, fun _ π h _ _ _ r y ψ => ?_⟩
    · intro i j q; cases i <;> simp
    · rw [h.gate_off r y (i := .first) (j := .second) nofun nofun fun _ => rfl,
        h.gate_off r y (i := .second) (j := .turn) nofun nofun fun _ => rfl,
        h.access_on array r y rfl rfl fun q role => by cases role <;> simp]

/-! ## The eleven gates -/

variable (address : Address (Control m) α)

def chosenGate (U : α → Op (Q → Bool)) : Program a b (Q ⊕ Work a b m) :=
  Fetch.around ⟨address, .gate, fun A => (exists_row u array a b m (U A)).choose, fun _ _ => Place.gate.inj,
    fun A => (exists_row u array a b m (U A)).choose_spec.1⟩ (allShapes u array)

variable {u array} (O side : Oracle a b) (S : Set (Bits a)) (r : Registers a m) (ψ : Ket (Q → Bool))

theorem chosenGate_held (U : α → Op (Q → Bool)) (shape : Shape u array (U (address.read r.control))) :
    (chosenGate u array address U).op O side S *ᵥ held b r ψ = held b r (U (address.read r.control) *ᵥ ψ) := by
  refine mulVec_held fun y => Fetch.around_mulVec _ (address.read r.control) (Fetch.selects_withAncilla _ _ rfl)
    (Fetch.selects_withAncilla _ _ rfl) ?_
  refine (exists_row u array a b m _).choose_spec.2 shape _ ⟨fun role => ?_, fun q h => ?_⟩ O side S r y ψ
  exacts [Fetch.swaps_bench _ _ role, Fetch.swaps_hers _ _ h]

end OneWayToHiding.Memory
