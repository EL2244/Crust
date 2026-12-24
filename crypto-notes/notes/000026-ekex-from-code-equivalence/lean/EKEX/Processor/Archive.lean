import EKEX.Processor.Stages
import EKEX.Processor.Classical

/-! # Keeping the banks in an archive

For eKEX the visit to the sessions is most of the cost of a step, so it must take little more than one gate for each bit. The machine therefore
never changes the sessions. It keeps them in a read-only *archive*, and each cell of a bank has a place in the memory that holds its
*difference* from the archived value. At the start all differences are zero. An access reads one cell of the archive, by one sweep, and then
goes to the memory.

The address is classical, so the cell that was read need not be erased by a second sweep. -/

noncomputable section
namespace EKEX.Unrolling
open Complexity Function Matrix Shared.Quantum
open Fintype (card)
variable {G : EKEX.GateSet} {n k k' L : ℕ} {I W Γ Y : Type} [Bits Γ] [Fintype Y] [Fintype W]

/-! ## The sweep -/

/-- The sum of the marked cells. -/
def readMarked (marks : Y → Bool) (cells : Y → Cell) : Cell := fun b => F2.toBool (∑ y, F2.ofBool (marks y && cells y b))

theorem readMarked_none {marks : Y → Bool} (h : ∀ y, marks y = false) (cells : Y → Cell) : readMarked marks cells = fun _ => false := by
  ext b
  rw [readMarked, Finset.sum_eq_zero fun y _ => by rw [h]; rfl]; rfl

theorem readMarked_single {marks : Y → Bool} (y : Y) (h : ∀ y', marks y' ↔ y' = y) (cells : Y → Cell) : readMarked marks cells = cells y := by
  ext b
  rw [readMarked, Fintype.sum_eq_single y fun y' ne => by rw [Bool.eq_false_of_ne_true (mt (h y').1 ne)]; rfl, (h y).2 rfl]
  exact F2.toBool_ofBool _

/-- Two Boolean gates for each bit. -/
theorem hasCirc_readMarked : HasCirc (fun x : (Y → Bool) × (Y → Cell) => readMarked x.1 x.2) (128 * card Y) := by
  have wire (i : Idx ((Y → Bool) × (Y → Cell))) : HasCirc (bit i) 0 := (IsProj.id.bit i).hasCirc
  have sums := Circuit.table (fun (x : (Y → Bool) × (Y → Cell)) b => ∑ y, F2.ofBool (x.1 y && x.2 y b)) (Fintype.card_fin 64).le fun b =>
    Circuit.sum (HasCirc.op (· + ·) Circuit.fst Circuit.snd) Finset.card_univ.le fun y =>
      (HasCirc.op (· * ·) (wire (.inl ⟨y, ()⟩)) (wire (.inr ⟨y, b, ()⟩))).congr fun x =>
        (by decide : ∀ u v, F2.ofBool (u && v) = F2.ofBool u * F2.ofBool v) (x.1 y) (x.2 y b)
  exact Circuit.recode (sums.mono (by omega)) fun j => ⟨j, fun _ => F2.ofBool_toBool _⟩

/-- One Toffoli gate for each bit. -/
theorem rewrites_readMarked [Model] (marks : I → Y → Bool) (cells : I → Y → Cell) :
    Rewrites (64 * card Y + 64 : ℕ) (fun p => (marks p, cells p)) fun p => ((marks p, cells p), readMarked (marks p) (cells p)) := by
  classical
  suffices part : ∀ T : Finset Y, Rewrites (64 * T.card + 64 : ℕ) (fun p => (marks p, cells p))
      fun p => ((marks p, cells p), fun b : Fin 64 => F2.toBool (∑ y ∈ T, F2.ofBool (marks p y && cells p y b))) from part .univ
  intro T
  induction T using Finset.induction_on with
  | empty => exact (Rewrites.append (Circuit.const fun _ : Fin 64 => false) _).mono (by simp [len_fun, len_bool])
  | insert y T new ih =>
    have : Nontrivial (Idx ((Y → Bool) × (Y → Cell))) := ⟨.inl ⟨y, ()⟩, .inr ⟨y, 0, ()⟩, Sum.inl_ne_inr⟩
    have add (v : I → Cell) : Rewrites 64 (fun p => ((marks p, cells p), v p))
        fun p => ((marks p, cells p), fun b => v p b ^^ (marks p y && cells p y b)) := by
      have bits (z : Cell) : qubits z = fun j => z j.1 := funext fun _ => F2.toBool_ofBool _
      have gates := Recodes.xorInto (fun p => qubits (marks p, cells p)) (fun p => qubits (v p)) (fun p j => marks p y && cells p y j.1)
        fun j => ⟨.inl ⟨y, ()⟩, .inr ⟨y, j⟩, and, fun _ => (congrArg₂ and (F2.toBool_ofBool _) (F2.toBool_ofBool _)).symm⟩
      simp only [Rewrites, qubits_pair (β := Cell), bits] at gates ⊢
      exact gates.mono (by simp [card_idx, len_fun, len_bool])
    refine ((ih.trans (add _)).mono (by simp [new]; linarith)).congr fun p => congrArg _ (funext fun b => ?_)
    rw [Finset.sum_insert new]
    exact (by decide : ∀ (s : F2) u, (F2.toBool s ^^ u) = F2.toBool (F2.ofBool u + s)) _ _

/-! ## Differences -/

/-- An archive has the cells `Y` and a catalogue of the type `Γ`. -/
structure Archive (n k L k' : ℕ) (Γ Y : Type) : Type where
  file : (Fin n → Delivery L) → Γ × (Y → Cell)
  present : Γ → Fin n × Fin L → Bool
  /-- The machine's address for each cell of the processor's memory and of the banks. -/
  place : Address k ⊕ Fin n × Fin L ↪ Address k'
  /-- The cell of the archive that belongs to an address of the machine. -/
  marks : Γ → Address k' → Y → Bool
  marks_inl : ∀ γ a y, marks γ (place (.inl a)) y = false
  /-- The machine reads this empty cell when no access is due. -/
  unused : Address k'
  unused_ne : ∀ x, place x ≠ unused
  marks_unused : ∀ γ y, marks γ unused y = false

@[simp] theorem addCells_zero (v : Cell) : addCells v (fun _ => false) = v := funext fun _ => Bool.xor_false _

theorem addCells_assoc (u v v' : Cell) : addCells (addCells u v) v' = addCells u (addCells v v') := funext fun _ => Bool.xor_assoc ..

theorem access_portOf (m : Memory k) (a : Address k) (e : Bool) (v τ : Cell) : m.access (portOf a e (if e then addCells v τ else v)) =
    (if e then m a else addCells v (m a), if e then update m a (addCells v τ) else m) := by cases e <;> rfl

namespace Archive
variable (A : Archive n k L k' Γ Y) (port : Port k ↪ W) (filed : Γ × (Y → Cell)) (c : Control n k)

def lookup (a : Address k') : Cell := readMarked (A.marks filed.1 a) filed.2

def differences (store : Store k (Fin n × Fin L)) : Memory k' :=
  extend A.place (fun x => addCells (store x) (A.lookup filed (A.place x))) fun _ _ => false

omit [Bits Γ] in
theorem differences_place (store x) : A.differences filed store (A.place x) = addCells (store x) (A.lookup filed (A.place x)) :=
  A.place.injective.extend_apply ..

@[reducible] def keeper : Keeper n k L k' (Γ × (Y → Cell)) (Γ × (Y → Cell)) where
  present filed := A.present filed.1
  wires filed _ := filed
  memory := A.differences
  faithful filed store store' e := funext fun x => by
    simpa only [differences_place, addCells_addCells] using congrArg (fun y => addCells (y.2 (A.place x)) (A.lookup filed (A.place x))) e
  file := A.file
  banks d x := A.lookup (A.file d) (A.place (.inr x))
  table m := extend A.place (Sum.elim m fun _ _ => false) fun _ _ => false
  memory_start d m := congrArg (extend A.place · _) <| funext fun
    | .inl a => by simp [lookup, readMarked_none (A.marks_inl _ a)]
    | .inr _ => funext fun _ => Bool.xor_self _

theorem used_table (m : Memory k) : (A.keeper.table m).used ≤ m.used := by
  refine (Finset.card_le_card fun b used => ?_).trans (Finset.card_image_le (f := fun a => A.place (.inl a)))
  replace used := (Finset.mem_filter.1 used).2
  dsimp only at used
  obtain ⟨x, rfl⟩ : ∃ x, A.place x = b := by_contra fun no => used (by rw [extend_apply' _ _ _ no])
  rw [A.place.injective.extend_apply] at used
  rcases x with a | x
  exacts [Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ a, used⟩), (used rfl).elim]

/-- The address of the machine's access. -/
def target (γ : Γ) (c : Control n k) (a : Address k) : Address k' := if c.1 then A.place (home (A.present γ) c.2.2.2 a) else A.unused

/-- What the processor's access does, if one is due. -/
abbrev effect (s : (W → Bool) × Store k (Fin n × Fin L)) : (W → Bool) × Store k (Fin n × Fin L) :=
  (if c.1 then accessVia port (home (A.present filed.1) c.2.2.2) else id) s

omit [Bits Γ] [Fintype W] in
/-- **One access to the differences** does the processor's access. The archived cell `τ` is added to the data register after it, and for an
exchange also before. -/
theorem access_differences (s : (W → Bool) × Store k (Fin n × Fin L)) {a τ e} (ha : a = A.target filed.1 c (addressOf port s.1))
    (hτ : τ = A.lookup filed a) (he : e = (c.1 && exchanges port s.1)) :
    (if e then A.differences filed s.2 a else addCells (dataOf port s.1) (A.differences filed s.2 a)) =
        addCells (dataOf port (A.effect port filed c s).1) τ ∧
      (if e then update (A.differences filed s.2) a (addCells (dataOf port s.1) τ) else A.differences filed s.2) =
        A.differences filed (A.effect port filed c s).2 ∧
      ∃ v, (A.effect port filed c s).1 = setData port s.1 v := by
  subst hτ he ha
  have written (x v) : update (A.differences filed s.2) (A.place x) (addCells v (A.lookup filed (A.place x))) =
      A.differences filed (update s.2 x v) := funext fun b => by
    by_cases h : ∃ x', A.place x' = b
    · obtain ⟨x', rfl⟩ := h
      by_cases same : x' = x <;> simp [differences_place, same]
    · rw [update_of_ne fun e => h ⟨x, e.symm⟩, differences, differences, extend_apply' _ _ _ h, extend_apply' _ _ _ h]
  unfold effect target
  cases c.1
  · have empty : A.differences filed s.2 A.unused = fun _ => false := extend_apply' _ _ _ (not_exists.2 A.unused_ne)
    exact ⟨by simp [empty, lookup, readMarked_none (A.marks_unused _)], rfl, _, (setData_dataOf ..).symm⟩
  · cases kind : exchanges port s.1 <;> simp [accessVia, work, kind, differences_place, addCells_assoc, written]

/-- The gate counts for finding a cell. -/
structure Cheap : Prop where
  finds : HasCirc (fun y : Γ × Starts n k × Address k => A.place (home (A.present y.1) y.2.1 y.2.2)) (2 ^ 68 - 2 ^ 20)
  marks : HasCirc (fun y : Γ × Address k' => A.marks y.1 y.2) (card Y + 2 ^ 62)
  catalogue : len Γ ≤ 2 ^ 60
  short : k ≤ 261 ∧ k' ≤ 261

variable {A} (cheap : A.Cheap) (few : card W ≤ 2 ^ 40)

include cheap in
theorem Cheap.aims : HasCirc (fun y : Γ × Control n k × Address k => A.target y.1 y.2.1 y.2.2) (2 ^ 68) := by
  obtain ⟨finds, -, -, -, _⟩ := cheap
  have all := IsProj.id (α := Γ × Control n k × Address k)
  exact (Circuit.ite (P := fun y : Γ × Control n k × Address k => y.2.1.1) (s := 100) (l := 261) (by circuit)
    (finds.comp_proj (all.fst.prodMk (all.snd.fst.snd.snd.snd.prodMk all.snd.snd))) (Circuit.const A.unused) (by circuit)).mono (by decide)

/-! ## A classical access -/

include cheap few in
theorem Cheap.answers : A.keeper.Answers port (129 * card Y + 2 ^ 69) := by
  rintro a q g V ⟨r, decides, same⟩
  have aims := cheap.aims
  obtain ⟨-, marks, -, short, short'⟩ := cheap
  have all := IsProj.id (α := (Control n k × (W → Bool)) × Γ × (Y → Cell))
  have aimed := IsProj.id (α := ((Control n k × (W → Bool)) × Γ × (Y → Cell)) × Address k')
  have reads := Circuit.share _ _ (aims.comp_proj (all.snd.fst.prodMk (all.fst.fst.prodMk (g := fun x => addressOf port x.1.2)
    (by unfold addressOf; fun_prop)))) (Circuit.pair Circuit.input (Circuit.after hasCirc_readMarked _
      (Circuit.pair (marks.comp_proj (aimed.fst.snd.fst.prodMk aimed.snd)) (aimed.fst.snd.snd.hasCirc (s := 0)))))
  have data (z) : dataOf port z = fun i => z (dataWires port i) := rfl
  have adds (v v' : Cell) : addCells v v' = fun i => v i ^^ v' i := rfl
  have sets := hasCirc_setData port
  have asks : HasCirc (fun y : (((Control n k × (W → Bool)) × Γ × (Y → Cell)) × Address k') × Cell =>
    let z := y.1.1.1.2
    let e := y.1.1.1.1.1 && exchanges port z
    (y, portOf y.1.2 e (if e then addCells (dataOf port z) y.2 else dataOf port z))) (2 ^ 20) := by
    circuit [portOf, exchanges, data, adds]
  have after : HasCirc (fun y : (((((Control n k × (W → Bool)) × Γ × (Y → Cell)) × Address k') × Cell) × (Port k' → Bool)) × Cell =>
    ((y.1.1.1.1.1.1, setData port y.1.1.1.1.1.2 (addCells y.2 y.1.1.2)), y.1.1.1.1.2)) (2 ^ 20) := by circuit [adds]
  refine ⟨_, ((((decides.circuit after).access IsProj.id.snd).circuit asks).circuit reads).mono (by omega), fun H ⟨filed, c⟩ s => ?_⟩
  obtain ⟨result, memory, v, registers⟩ := A.access_differences port filed c s
    (τ := readMarked (A.marks filed.1 (A.target filed.1 c (addressOf port s.1))) filed.2) rfl rfl rfl
  refine Eq.trans ?_ ((same H (filed, c) (A.effect port filed c s)).trans (congrArg _ (ite_apply ..)))
  simp only [access_portOf, result, memory, addCells_addCells, registers, dataOf_setData]

end Archive
end EKEX.Unrolling
