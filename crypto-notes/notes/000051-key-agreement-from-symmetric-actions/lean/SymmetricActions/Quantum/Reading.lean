import SymmetricActions.Quantum.Subsets

/-! # Leaving garbage, and reading a value without disturbing the state

A circuit that finds a value may destroy its input and leave garbage, since it can be run backwards once the value has been
copied (Lemma 12.3). -/

noncomputable section
namespace SymmetricActions.Quantum
open Function Complexity

variable {I J X Y Z V : Type}

/-- The set whose superposition is `K` copies of that of `S`. -/
def copies (K : ℕ) (S : Set X) : Set (Fin K → X) := Set.univ.pi fun _ => S

variable [Bits X] [Bits Y] [Bits Z] [Bits V]

/-- One circuit turns `S i` into `T i` and some garbage that is not entangled with it. -/
def Yields (p s : ℕ) (S : I → Set X) (T : I → Set Y) : Prop :=
  ∃ (W : Type) (_ : Bits W) (_ : Faithful W) (_ : Fintype W) (garbage : I → Set W), Turns p s S fun i => T i ×ˢ garbage i

/-- One circuit finds `v i` from the superposition over `S i`, and hands that state back. -/
def Reads (p s : ℕ) (S : I → Set X) (v : I → V) : Prop := Turns p s S fun i => S i ×ˢ {v i}

variable {p s t : ℕ} {S : I → Set X} {T : I → Set Y} {U : I → Set Z} {v : I → V}

theorem Yields.mono (h : Yields p s S T) (le : s ≤ t) : Yields p t S T :=
  let ⟨W, _, _, _, garbage, h⟩ := h
  ⟨W, ‹_›, ‹_›, ‹_›, garbage, h.mono le⟩

theorem Yields.comp (h : Yields p s S T) (f : J → I) : Yields p s (fun j => S (f j)) fun j => T (f j) :=
  let ⟨W, _, _, _, _, h⟩ := h
  ⟨W, ‹_›, ‹_›, ‹_›, _, h.comp f⟩

theorem Reads.mono (h : Reads p s S v) (le : s ≤ t) : Reads p t S v := Turns.mono h le

theorem Reads.comp (h : Reads p s S v) (f : J → I) : Reads p s (fun j => S (f j)) fun j => v (f j) := Turns.comp h f

variable [Faithful X] [Faithful Y] [Faithful Z] [Faithful V] [Fintype X] [Fintype Y] [Fintype Z] [Fintype V]

theorem Turns.unit : Turns p 0 S fun i => S i ×ˢ (Set.univ : Set Unit) :=
  .rename .withUnit fun _ _ => (and_iff_left trivial).symm

theorem Turns.yields (h : Turns p s S T) : Yields p s S T :=
  ⟨Unit, inferInstance, inferInstance, inferInstance, _, h.trans .unit⟩

namespace Yields

theorem trans (h : Yields p s S T) (h' : Yields p t T U) : Yields p (s + t) S U :=
  let ⟨W, _, _, _, _, h⟩ := h
  let ⟨W', _, _, _, _, h'⟩ := h'
  ⟨W' × W, inferInstance, inferInstance, inferInstance, _, (h.trans h'.left).trans .assoc⟩

theorem snd : Yields p 0 (fun i => S i ×ˢ T i) T := ⟨X, ‹_›, ‹_›, ‹_›, S, .swap⟩

theorem fst : Yields p 0 (fun i => S i ×ˢ T i) S := Turns.swap.yields.trans snd

theorem right (h : Yields p s S T) : Yields p s (fun i => U i ×ˢ S i) fun i => U i ×ˢ T i :=
  let ⟨W, _, _, _, _, h⟩ := h
  ⟨W, ‹_›, ‹_›, ‹_›, _, h.right.trans Turns.assoc.symm⟩

theorem left (h : Yields p s S T) : Yields p s (fun i => S i ×ˢ U i) fun i => T i ×ˢ U i :=
  ((Turns.swap.yields.trans h.right).trans Turns.swap.yields).mono (by omega)

/-- Two circuits side by side. -/
theorem prod {U' : I → Set V} (h : Yields p s S T) (h' : Yields p t U U') :
    Yields p (s + t) (fun i => S i ×ˢ U i) fun i => T i ×ˢ U' i := h.left.trans h'.right

/-- A classical computation on a classical value. -/
theorem map {f : V → Y} (h : HasCirc f s) : Yields p (8 * s + len Y) (fun i => {v i}) fun i => {f (v i)} :=
  ((Turns.graph h).congr (T' := fun i => {v i} ×ˢ {f (v i)}) (fun _ => rfl) fun _ => by simp).yields.trans snd

end Yields

/-- Setting one copy aside. -/
theorem Turns.uncons (K : ℕ) : Turns p 0 (fun i => copies (K + 1) (S i)) fun i => S i ×ˢ copies K (S i) :=
  .rename .uncons fun _ _ => by simp [copies, Fin.forall_fin_succ, Fin.tail]

theorem Turns.no_copies : Turns p 0 (fun _ => (Set.univ : Set Unit)) fun i => copies 0 (S i) :=
  .rename (e := .ofUnique _ _) ⟨⟨Empty.elim, (·.1.elim0), (Empty.elim ·), (·.1.elim0)⟩, (Empty.elim ·)⟩
    fun _ _ => ⟨fun _ k => k.elim0, fun _ => trivial⟩

/-- Dividing the copies into two groups. -/
theorem Turns.split (K : ℕ) : ∀ L, Turns p 0 (fun i => copies (K + L) (S i)) fun i => copies L (S i) ×ˢ copies K (S i)
  | 0 => (Turns.unit.trans Turns.no_copies.right).trans .swap
  | L + 1 => (((uncons _).trans (split K L).right).trans assoc.symm).trans (uncons L).symm.left

/-- The same circuit on each of `K` groups of copies. -/
theorem Yields.each {L : ℕ} (h : Yields p s (fun i => copies L (S i)) T) :
    ∀ K, Yields p (K * s) (fun i => copies (L * K) (S i)) fun i => copies K (T i)
  | 0 => (Turns.no_copies.symm.trans .no_copies).yields.mono (Nat.zero_le _)
  | K + 1 => (((Turns.split (L * K) L).yields.trans (h.prod (h.each K))).trans (Turns.uncons K).symm.yields).mono (by linarith)

/-- Spare copies can be ignored. -/
theorem Yields.fewer {K K' : ℕ} (le : K ≤ K') : Yields p 0 (fun i => copies K' (S i)) fun i => copies K (S i) := by
  induction le with
  | refl => exact Turns.unit.yields.trans fst
  | step _ ih => exact ((Turns.uncons _).yields.trans snd).trans ih

namespace Reads

theorem const (c : V) : Reads p (len V) S fun _ => c :=
  ((Turns.graph (s := 0) (IsProj.const c).hasCirc).congr (fun _ => rfl) fun _ => Set.prod_singleton.symm).mono (by omega)

theorem yields (h : Reads p s S v) : Yields p s S fun i => {v i} := (Turns.yields h).trans .snd

theorem right (h : Reads p s S v) : Reads p s (fun i => T i ×ˢ S i) v := (Turns.right h).trans Turns.assoc.symm

/-- Run a circuit, read, and run it backwards. -/
theorem of_turns (h : Turns p s S T) (read : Reads p t T v) : Reads p (2 * s + t) S v :=
  ((h.trans read).trans h.symm.left).mono (by omega)

theorem of_yields (h : Yields p s S T) (read : Reads p t T v) : Reads p (2 * s + t) S v :=
  let ⟨_, _, _, _, _, h⟩ := h
  of_turns (h.trans .swap) read.right

theorem left (h : Reads p s S v) : Reads p s (fun i => S i ×ˢ T i) v := (of_yields .fst h).mono (by omega)

/-- A value can be read from an entangled register if it is the same in every branch. -/
theorem branchwise (h : Reads p s S v) {R : J → Set (X × Z)} {u : J → V}
    (branch : ∀ j z, ∃ (i : I) (occurs : Prop), v i = u j ∧ ∀ x, (x, z) ∈ R j ↔ occurs ∧ x ∈ S i) : Reads p s R u := by
  choose input C value mem using branch
  have read := Turns.superpose (Turns.trans h .swap) (by simp [Set.ncard_prod]) input fun j => {z | C j z}
  refine (read.congr (fun j => Set.ext fun q => (mem j q.2 q.1).symm) fun _ => rfl).trans (t := 0) (.trans (s := 0) ?_ .swap)
  refine .rename .assoc ?_
  rintro j ⟨⟨y, x⟩, z⟩
  change C j z ∧ y = v _ ∧ _ ↔ y = u j ∧ (x, z) ∈ R j
  rw [mem, value, and_left_comm]

end Reads

/-- **Clearing** (Lemma 12.3). -/
theorem Yields.reads (h : Yields p s S fun i => {v i}) : Reads p (2 * s + len V) S v := by
  refine .of_yields h (((Turns.graph (s := 0) IsProj.id.hasCirc).congr (fun _ => rfl) fun _ => ?_).mono (by omega))
  simp

end SymmetricActions.Quantum
