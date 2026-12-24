import EitherKEM.Programs.Steps
import Shared.Cryptography.Spaces
/-!
# Tables in memory, and routines as classical steps

Each table of a routine gets a memory of its own. An address that was never written reads as zeros, and these are the
bits of `none`. So one memory access carries out a look-up.
-/
noncomputable section
namespace EitherKEM
open Classical Function Sum ShannonKEM.KEM
open ShannonKEM (Bit Bits)
open Complexity (IsProj Faithful Idx bits len)
variable {I : QuantumInterface} {Ω V W ι S X Y : Type} [Wired S] [Wired X] [Wired Y] {c : Cost}

/-! ## Storing tables -/

/-- A list of addresses with words. Their bits are given by names from `V`. -/
abbrev Table (V : Type) : Type := List (List V × List V)

/-- The cost of storing a table. -/
def Table.size (T : Table V) : ℕ := (T.map fun entry => entry.1.length + entry.2.length + 1).sum

/-- The word at an address, given the values of the names. -/
def Table.read (value : Bits V) (address : List Bit) : Table V → List Bit
  | [] => []
  | entry :: T => if address = entry.1.map value then entry.2.map value else Table.read value address T

/-- The memories after some tables have been stored. The memory `[1, k]` holds table number `k`, from the end. -/
def memoryOf (value : Bits V) : List (Table V) → List ℕ × List Bit → List Bit
  | [], _ => []
  | T :: rest, p => if p.1 = [1, rest.length] then T.read value p.2 else memoryOf value rest p

theorem memoryOf_unused (value : Bits V) (tables : List (Table V)) {name : List ℕ}
    (unused : ∀ k < tables.length, name ≠ [1, k]) (address) : memoryOf value tables (name, address) = [] := by
  induction tables with
  | nil => rfl
  | cons T rest fewer =>
    exact (ite_eq_right (unused _ (Nat.lt_succ_self _))).trans (fewer fun k lt => unused k (Nat.lt_succ_of_lt lt))

theorem exists_memory_of_mem {tables : List (Table V)} {T : Table V} (mem : T ∈ tables) :
    ∃ k < tables.length, ∀ value address, memoryOf value tables ([1, k], address) = T.read value address := by
  induction mem with
  | head rest => exact ⟨rest.length, Nat.lt_succ_self _, fun _ _ => ite_eq_left rfl⟩
  | tail _ _ later =>
    obtain ⟨k, lt, reads⟩ := later
    exact ⟨k, Nat.lt_succ_of_lt lt, fun _ _ => (ite_eq_right (by simp [lt.ne])).trans (reads ..)⟩

/-- The entries of a table are stored from the last to the first, so that the first match is the one that stays. -/
theorem exists_store (I : QuantumInterface) (wire : V → W) (tables : List (Table V)) :
    ∃ l : Steps I W, stepsCost l ≤ .gates (tables.map Table.size).sum ∧
      ∀ O wires, runSteps O l ⟨wires, fun _ => []⟩ = ⟨wires, memoryOf (wires ∘ wire) tables⟩ := by
  induction tables with
  | nil => exact ⟨[], le_rfl, fun _ _ => rfl⟩
  | cons T rest others =>
    induction T with
    | nil =>
      obtain ⟨l, cost, stores⟩ := others
      refine ⟨l, cost.trans (by simp), fun O wires => (stores O wires).trans (congrArg _ (funext fun p => ?_))⟩
      obtain ⟨name, address⟩ := p
      by_cases new : name = [1, rest.length]
      · exact (memoryOf_unused _ _ (fun k lt => by simp [new, lt.ne']) _).trans (ite_eq_left new).symm
      · exact (ite_eq_right new).symm
    | cons entry T later =>
      obtain ⟨l, cost, stores⟩ := later
      refine ⟨l ++ [.store [1, rest.length] (entry.1.map wire) (entry.2.map wire)],
        (stepsCost_append_le cost le_rfl).trans (by simp [stepsCost, Step.cost, Table.size]; omega), fun O wires => ?_⟩
      rw [runSteps_append, stores]
      refine congrArg (State.mk _) (funext fun ⟨name, address⟩ => ?_)
      by_cases here : name = [1, rest.length] <;> simp [update_apply, memoryOf, Table.read, here]

/-! ## Looking up -/

/-- The bits of a value, in a fixed order. -/
def bitList (x : X) : List Bit := .ofFn fun k => bits x ((Finite.equivFin (Idx X)).symm k)

theorem bitList_injective [Faithful X] : Injective (bitList : X → List Bit) := fun _ _ same =>
  Faithful.inj ((Finite.equivFin (Idx X)).symm.surjective.injective_comp_right (List.ofFn_injective same))

/-- The names of the bits of a state, and of the two constants. -/
abbrev StateBit (S : Type) [Wired S] : Type := Idx S ⊕ Bit

def stateBits (s : S) : Bits (StateBit S) := bits s ⧺ id

theorem carries_stateBits {K : (Ω → Bit) → Prop} {s : Ω → S} : Carries K s ↔ ∀ i, K fun ω => stateBits (s ω) i :=
  ⟨fun h => fun | inl j => h.bits j | inr b => h.const b, fun h => ⟨fun b => h (inr b), fun j => h (inl j)⟩⟩

theorem exists_names {f : S → X} (wired : IsProj f) :
    ∃ name : Idx X → StateBit S, ∀ s, stateBits s ∘ name = bits (f s) := by
  choose name same using fun j => Complexity.mem_inputs_iff.1 (wired j)
  exact ⟨name, fun s => funext fun j => congrFun (same j) s⟩

theorem exists_table [Faithful X] (entries : List ι) {address : S → ι → X} {word : S → ι → Y}
    (addresses : ∀ i, IsProj (address · i)) (words : ∀ i, IsProj (word · i)) :
    ∃ T : Table (StateBit S), T.size = entries.length * (len X + len Y + 2) ∧
      ∀ s x (k : Fin (len (Option Y))), (T.read (stateBits s) (bitList x)).getD k 0 =
        bits (lookup entries (address s) (word s) x) ((Finite.equivFin (Idx (Option Y))).symm k) := by
  have names {Z : Type} [Wired Z] {f : S → Z} (wired : IsProj f) :
      ∃ l : List (StateBit S), l.length = len Z ∧ ∀ s, l.map (stateBits s) = bitList (f s) := by
    obtain ⟨name, same⟩ := exists_names wired
    exact ⟨.ofFn fun k => name ((Finite.equivFin (Idx Z)).symm k), List.length_ofFn, fun s => by
      rw [List.map_ofFn, bitList, ← same]; rfl⟩
  have present : IsProj (some : Y → Option Y) :=
    fun | inl _ => Complexity.const_mem_inputs 1 | inr j => Complexity.bit_mem_inputs j
  induction entries with
  | nil => exact ⟨[], by simp [Table.size], fun _ _ _ => rfl⟩
  | cons i entries later =>
    obtain ⟨T, size, reads⟩ := later
    obtain ⟨u, short, hu⟩ := names (addresses i)
    obtain ⟨v, short', hv⟩ := names (present.comp (words i))
    refine ⟨(u, v) :: T, ?_, fun s x k => ?_⟩
    · show u.length + v.length + 1 + T.size = _
      rw [short, short', size, Cryptography.len_option, List.length_cons, Nat.succ_mul]
      omega
    · rw [Table.read, lookup_cons, hu, hv]
      by_cases found : address s i = x
      · rw [ite_eq_left found, ite_eq_left (congrArg _ found.symm), List.getD_eq_getElem?_getD, bitList, List.getElem?_ofFn]
        exact congrArg (Option.getD · 0) (dite_eq_left k.2)
      · rw [ite_eq_right found, ite_eq_right fun same => found (bitList_injective same).symm, reads]

/-! ## Routines -/

/-- Each of the tables is in some memory, for the state `s`. -/
def Bench.Stores (a : Bench Ω W) (tables : List (Table (StateBit S))) (s : Ω → S) : Prop :=
  ∀ T ∈ tables, ∃ name, ∀ ω address, (a.state ω).memory (name, address) = T.read (stateBits (s ω)) address

theorem Leads.stores {O : Ω → I.Oracles} {a b : Bench Ω W} (h : Leads O c a b) {tables} {s : Ω → S}
    (stores : a.Stores tables s) : b.Stores tables s := by simpa only [Bench.Stores, h.memory] using stores

/-- **A routine is a list of classical steps**, once its tables are in memory. -/
theorem Routine.exists_steps {f : I.Oracles → S → X → Y} (h : Routine I f c) :
    ∃ tables : List (Table (StateBit S)), (tables.map Table.size).sum ≤ c.stored ∧
      ∀ {Ω W : Type} (O : Ω → I.Oracles) {a : Bench Ω W} {s : Ω → S} {x : Ω → X}, a.Stores tables s →
        Carries a.Has s → Carries a.Has x → ∃ b, Leads O c a b ∧ Carries b.Has fun ω => f (O ω) (s ω) (x ω) := by
  induction h with
  | circuit h => exact ⟨[], le_rfl, fun O _ _ _ _ hs hx => Bench.exists_circuit O h (hs.prodMk hx)⟩
  | query k => exact ⟨[], Nat.zero_le _, fun O _ _ _ _ _ hx => Bench.exists_query O k hx⟩
  | @table ι X Y _ _ _ entries address word addresses words =>
    obtain ⟨T, size, reads⟩ := exists_table entries addresses words
    refine ⟨[T], by simp [size], fun O a s x stores _ hx => ?_⟩
    obtain ⟨name, stored⟩ := stores T (List.mem_singleton_self T)
    choose wire _ holds using hx.bits
    let query := List.ofFn fun k => wire ((Finite.equivFin (Idx X)).symm k)
    have asked (ω) : query.map (a.state ω).wires = bitList (x ω) := by
      simp only [query, List.map_ofFn, bitList, bits, comp_def, holds]
    let order := Finite.equivFin (Idx (Option Y))
    obtain ⟨b, leads, has⟩ := a.exists_write O (c := .table entries.length (len X + len Y))
      (fun ω (k : Fin (len (Option Y))) => bits (lookup entries (address (s ω)) (word (s ω)) (x ω)) (order.symm k))
      fun w => ⟨[.load name query w],
        by simp [stepsCost, Step.cost, show query.length = len X from List.length_ofFn]; omega,
        fun ω => congrArg ((a.state ω).write w) (funext fun k => by rw [asked, stored, reads])⟩
    exact ⟨b, leads, fun v => leads.has (hx.const v), order.symm.surjective.forall.2 has⟩
  | comp _ _ second first =>
    obtain ⟨tables, size, first⟩ := first
    obtain ⟨tables', size', second⟩ := second
    refine ⟨tables ++ tables', by simpa using Nat.add_le_add size size', fun O a s x stores hs hx => ?_⟩
    obtain ⟨stores, stores'⟩ := List.forall_mem_append.1 stores
    obtain ⟨b, leads, hy⟩ := first O stores hs hx
    obtain ⟨b', leads', hz⟩ := second O (leads.stores stores') (hs.mono leads.has) hy
    exact ⟨b', leads.trans leads', hz⟩
  | prodMk _ _ first second =>
    obtain ⟨tables, size, first⟩ := first
    obtain ⟨tables', size', second⟩ := second
    refine ⟨tables ++ tables', by simpa using Nat.add_le_add size size', fun O a s x stores hs hx => ?_⟩
    obtain ⟨stores, stores'⟩ := List.forall_mem_append.1 stores
    obtain ⟨b, leads, hy⟩ := first O stores hs hx
    obtain ⟨b', leads', hz⟩ := second O (leads.stores stores') (hs.mono leads.has) (hx.mono leads.has)
    exact ⟨b', leads.trans leads', (hy.mono leads'.has).prodMk hz⟩
  | mono _ le h =>
    obtain ⟨tables, size, steps⟩ := h
    exact ⟨tables, size.trans le.2.2.2, fun O _ _ _ stores hs hx =>
      (steps O stores hs hx).imp fun _ => .imp_left (·.mono le)⟩

end EitherKEM
