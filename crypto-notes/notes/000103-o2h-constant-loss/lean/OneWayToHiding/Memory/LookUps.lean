import OneWayToHiding.Memory.Relabelling

/-! # Fetch, apply, put back

The circuit for the walk is made of one pattern. An address in superposition selects a row of a table, which names a few
qubits. Look-ups swap these onto a *bench* of ancillas, a fixed program acts on the bench, and the same look-ups put them
back. The effect is that of the program on the qubits that the row names (`Fetch.around_mulVec`). -/

noncomputable section
namespace OneWayToHiding.Memory
open Matrix Shared.Quantum Function
variable {a b : ℕ} {I Q C K α ι : Type}

/-! ## Disjoint swaps -/

section Exchange
variable [DecidableEq I] (left right : ι → I)

def exchange (L : List ι) : Equiv.Perm I := (L.map fun i => Equiv.swap (left i) (right i)).prod

variable {left right}

theorem exchange_cons (i : ι) (L : List ι) (q : I) :
    exchange left right (i :: L) q = Equiv.swap (left i) (right i) (exchange left right L q) := rfl

theorem exchange_of_ne {L : List ι} {q : I} (h : ∀ i ∈ L, q ≠ left i ∧ q ≠ right i) : exchange left right L q = q := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    rw [exchange_cons, ih fun j hj => h j (.tail _ hj)]
    exact Equiv.swap_apply_of_ne_of_ne (h i (.head _)).1 (h i (.head _)).2

theorem exchange_pair (disjoint : ∀ i j, i ≠ j → left i ≠ left j ∧ left i ≠ right j ∧ right i ≠ right j) {L : List ι}
    (nodup : L.Nodup) {i : ι} (hi : i ∈ L) :
    exchange left right L (left i) = right i ∧ exchange left right L (right i) = left i := by
  have apart {j : ι} (h : i ≠ j) : (left i ≠ left j ∧ left i ≠ right j) ∧ right i ≠ left j ∧ right i ≠ right j :=
    ⟨⟨(disjoint i j h).1, (disjoint i j h).2.1⟩, (disjoint j i h.symm).2.1.symm, (disjoint i j h).2.2⟩
  induction L with
  | nil => cases hi
  | cons j L ih =>
    obtain ⟨fresh, nodup⟩ := List.nodup_cons.1 nodup
    simp only [exchange_cons]
    by_cases e : i = j
    · have ne {k : ι} (hk : k ∈ L) : i ≠ k := fun h => fresh (by rwa [← e, h])
      rw [exchange_of_ne fun k hk => (apart (ne hk)).1, exchange_of_ne fun k hk => (apart (ne hk)).2, e]
      exact ⟨Equiv.swap_apply_left .., Equiv.swap_apply_right ..⟩
    · obtain ⟨there, back⟩ := ih nodup ((List.mem_cons.1 hi).resolve_left e)
      rw [there, back]
      exact ⟨Equiv.swap_apply_of_ne_of_ne (apart e).2.1 (apart e).2.2, Equiv.swap_apply_of_ne_of_ne (apart e).1.1 (apart e).1.2⟩

end Exchange

/-! ## Tables -/

/-- The extractor's qubits. Addresses are made of *control* qubits. Each qubit of the bench has a partner that holds 1. -/
inductive Ancilla (C K : Type)
  | control (t : C)
  | bench (k : K)
  | one (k : K)
  deriving DecidableEq, Fintype

/-- What a look-up brings to a place on the bench: nothing, a one, or one of her qubits. -/
inductive Source (Q : Type)
  | stay
  | one
  | hers (q : Q)

def Source.wire (k : K) : Source Q → Q ⊕ Ancilla C K
  | .stay => .inr (.bench k)
  | .one => .inr (.one k)
  | .hers q => .inl q

/-- No qubit of hers occurs twice in the row. -/
def Distinct (row : ι → Source Q) : Prop := ∀ i j q, row i = .hers q → row j = .hers q → i = j

/-- A register of control qubits, whose content stands for an element of `α`. -/
structure Address (C α : Type) where
  bits : ℕ
  qubit : Fin bits → C
  decode : Bits bits → α

def Address.read (r : Address C α) (c : C → Bool) : α := r.decode fun i => c (r.qubit i)

/-- The same address with one more qubit. -/
def Address.extend (r : Address C α) (t : C) : Address C (α × Bool) :=
  ⟨r.bits + 1, Fin.cons t r.qubit, fun x => (r.decode fun i => x i.succ, x 0)⟩

/-- One look-up for each of some places on the bench, all with the same address. -/
structure Fetch (Q C K α ι : Type) where
  address : Address C α
  place : ι → K
  table : α → ι → Source Q
  place_injective : Injective place
  distinct : ∀ A, Distinct (table A)

namespace Fetch
variable (F : Fetch Q C K α ι)

def bench (i : ι) : Q ⊕ Ancilla C K := .inr (.bench (F.place i))

def entry (A : α) (i : ι) : Q ⊕ Ancilla C K := (F.table A i).wire (F.place i)

def lookUp (i : ι) : Access (Q ⊕ Ancilla C K) :=
  ⟨F.address.bits, fun x => F.entry (F.address.decode x) i, fun k => .inr (.control (F.address.qubit k)), F.bench i⟩

def program [Fintype ι] : Program a b (Q ⊕ Ancilla C K) := Finset.univ.toList.map fun i => .apply (.access (F.lookUp i))

/-- Fetch, run `body`, and put back. -/
def around [Fintype ι] (body : Program a b (Q ⊕ Ancilla C K)) : Program a b (Q ⊕ Ancilla C K) := F.program ++ body ++ F.program

/-- The address in a basis state. -/
def reads (x : Q ⊕ Ancilla C K → Bool) : α := F.address.read fun t => x (.inr (.control t))

theorem control_ne (A : α) (t : C) (i : ι) : .inr (.control t) ≠ F.bench i ∧ .inr (.control t) ≠ F.entry A i := by
  rw [entry]; cases F.table A i <;> simp [bench, Source.wire]

theorem disjoint (A : α) (i j : ι) (h : i ≠ j) : F.bench i ≠ F.bench j ∧ F.bench i ≠ F.entry A j ∧ F.entry A i ≠ F.entry A j := by
  have places : F.place i ≠ F.place j := fun e => h (F.place_injective e)
  unfold entry
  cases hi : F.table A i <;> cases hj : F.table A j <;> simp [bench, Source.wire, places]
  exact fun e => h (F.distinct A i j _ hi (e ▸ hj))

/-! ## For a given address, the look-ups rename the qubits -/

variable [Fintype ι] [DecidableEq Q] [DecidableEq C] [DecidableEq K]

def swaps (A : α) : Equiv.Perm (Q ⊕ Ancilla C K) := exchange F.bench (F.entry A) Finset.univ.toList

theorem swaps_bench (A : α) (i : ι) : F.swaps A (F.bench i) = F.entry A i :=
  (exchange_pair (F.disjoint A) (Finset.nodup_toList _) (Finset.mem_toList.2 (Finset.mem_univ i))).1

theorem swaps_entry (A : α) (i : ι) : F.swaps A (F.entry A i) = F.bench i :=
  (exchange_pair (F.disjoint A) (Finset.nodup_toList _) (Finset.mem_toList.2 (Finset.mem_univ i))).2

theorem swaps_of_ne (A : α) {q : Q ⊕ Ancilla C K} (h : ∀ i, q ≠ F.bench i ∧ q ≠ F.entry A i) : F.swaps A q = q :=
  exchange_of_ne fun i _ => h i

theorem swaps_control (A : α) (t : C) : F.swaps A (.inr (.control t)) = .inr (.control t) := F.swaps_of_ne A (F.control_ne A t)

theorem swaps_hers (A : α) {q : Q} (h : ∀ i, F.table A i ≠ .hers q) : F.swaps A (.inl q) = .inl q :=
  F.swaps_of_ne A fun i => by
    rw [entry]; cases hi : F.table A i <;> simp [bench, Source.wire]
    exact fun e => h i (e ▸ hi)

theorem swaps_elsewhere (A : α) {k : K} (h : ∀ i, k ≠ F.place i) : F.swaps A (.inr (.bench k)) = .inr (.bench k) :=
  F.swaps_of_ne A fun i => by rw [entry]; cases F.table A i <;> simp [bench, Source.wire, h i]

theorem comp_swaps {β : Type} (A : α) {x y : Q ⊕ Ancilla C K → β}
    (swapped : ∀ i, x (F.entry A i) = y (F.bench i) ∧ x (F.bench i) = y (F.entry A i))
    (others : ∀ q, (∀ i, q ≠ F.bench i ∧ q ≠ F.entry A i) → x q = y q) : x ∘ F.swaps A = y := funext fun q => by
  by_cases h : ∃ i, q = F.bench i ∨ q = F.entry A i
  · obtain ⟨i, rfl | rfl⟩ := h
    · rw [Function.comp_apply, swaps_bench, (swapped i).1]
    · rw [Function.comp_apply, swaps_entry, (swapped i).2]
  · have apart (i : ι) := not_or.1 (not_exists.1 h i)
    rw [Function.comp_apply, F.swaps_of_ne A apart, others q apart]

theorem swaps_twice (A : α) (x : Q ⊕ Ancilla C K → Bool) : (x ∘ F.swaps A) ∘ F.swaps A = x :=
  F.comp_swaps A (fun i => ⟨congrArg x (F.swaps_entry A i), congrArg x (F.swaps_bench A i)⟩)
    fun _ h => congrArg x (F.swaps_of_ne A h)

theorem reads_swaps (A : α) (x : Q ⊕ Ancilla C K → Bool) : F.reads (x ∘ F.swaps A) = F.reads x := by
  simp only [reads, Function.comp_apply, swaps_control]

/-- What the look-ups do to a basis state. -/
def apply (x : Q ⊕ Ancilla C K → Bool) : Q ⊕ Ancilla C K → Bool := x ∘ F.swaps (F.reads x)

theorem apply_involutive : Involutive F.apply := fun x => by simp only [apply, reads_swaps, swaps_twice]

variable [Fintype Q] [Fintype C] [Fintype K] {O side : Oracle a b} {S : Set (Bits a)}

theorem op_program : Program.op O side S F.program = basisMap F.apply := by
  suffices h : ∀ L : List ι, Program.op O side S (L.map fun i => .apply (.access (F.lookUp i))) =
    basisMap fun x => x ∘ exchange F.bench (F.entry (F.reads x)) L from h _
  intro L
  induction L with
  | nil => exact basisMap_id.symm
  | cons i L ih =>
    rw [List.map_cons, Program.op_cons, ih, Instruction.op, Operation.op, basisMap_mul_basisMap]
    refine congrArg basisMap (funext fun x => ?_)
    have keeps (t : C) : x (Equiv.swap (F.bench i) (F.entry (F.reads x) i) (.inr (.control t))) = x (.inr (.control t)) :=
      congrArg x (Equiv.swap_apply_of_ne_of_ne (F.control_ne (F.reads x) t i).1 (F.control_ne _ t i).2)
    have once : (F.lookUp i).apply x = x ∘ Equiv.swap (F.bench i) (F.entry (F.reads x) i) := ite_eq_left (funext fun _ => keeps _)
    have same : F.reads (x ∘ Equiv.swap (F.bench i) (F.entry (F.reads x) i)) = F.reads x :=
      congrArg F.address.read (funext keeps)
    rw [Function.comp_apply, once, same]; rfl

/-! ## The whole pattern -/

variable {body : Program a b (Q ⊕ Ancilla C K)} {Ψ Φ : Ket (Q ⊕ Ancilla C K → Bool)}

theorem around_of_fetched (h : body.op O side S *ᵥ basisMap F.apply *ᵥ Ψ = basisMap F.apply *ᵥ Φ) :
    (F.around body).op O side S *ᵥ Ψ = Φ := by
  simp only [around, Program.op_append, op_program, ← mulVec_mulVec, h]
  simp only [basisMap_mulVec_of_involutive F.apply_involutive]
  exact funext fun x => congrArg Φ (F.apply_involutive x)

/-- All the basis states of `Ψ` select the same row as the address `A`. -/
def Selects (A : α) (Ψ : Ket (Q ⊕ Ancilla C K → Bool)) : Prop := ∀ x, F.table (F.reads x) ≠ F.table A → Ψ x = 0

omit [Fintype ι] [DecidableEq Q] [DecidableEq C] [DecidableEq K] [Fintype Q] in
theorem selects_withAncilla {A : α} (ψ : Ket (Q → Bool)) {c : Ancilla C K → Bool}
    (h : F.table (F.address.read fun t => c (.control t)) = F.table A) : F.Selects A (withAncilla ψ c) := fun x hx => by
  have ne : x ∘ Sum.inr ≠ c := fun e => hx (by subst e; exact h)
  rw [withAncilla, sideBySide, ket_of_ne ne, mul_zero]

/-- **Fetching, running a program and putting back** is running it on the qubits that the address selects. The program may
change the address, as long as the new one selects the same row. -/
theorem around_mulVec (A : α) (before : F.Selects A Ψ) (after : F.Selects A Φ)
    (h : onWires (F.swaps A).toEmbedding (body.op O side S) *ᵥ Ψ = Φ) : (F.around body).op O side S *ᵥ Ψ = Φ := by
  have fetched {Ψ : Ket (Q ⊕ Ancilla C K → Bool)} (selects : F.Selects A Ψ) :
      basisMap F.apply *ᵥ Ψ = fun x => Ψ (x ∘ F.swaps A) := funext fun x => by
    rw [basisMap_mulVec_of_involutive F.apply_involutive, Function.comp_apply, apply]
    by_cases e : F.table (F.reads x) = F.table A
    · rw [swaps, swaps, show F.entry (F.reads x) = F.entry A from funext fun i => by rw [entry, entry, e]]
    · rw [selects _ (by rwa [reads_swaps]), selects _ (by rwa [reads_swaps])]
  have all (v y : Q ⊕ Ancilla C K → Bool) : overwrite (F.swaps A).toEmbedding v y = v ∘ F.swaps A :=
    Eq.symm ((eq_overwrite_iff (F.swaps A).toEmbedding _ _ _).2
      ⟨fun i hi => (hi ((F.swaps A).surjective i)).elim, F.swaps_twice A v⟩)
  refine F.around_of_fetched ?_
  rw [fetched before, fetched after, ← h]
  ext x
  simp only [onWires_mulVec, all, Equiv.coe_toEmbedding, swaps_twice]

end Fetch
end OneWayToHiding.Memory
