import ConstantNoise.Programming.Relocation
import ConstantNoise.RunCost.Programs
import ConstantNoise.Simulation.Simulator

/-! # The table of hash blocks

A block is kept under the string that the attacker writes for it: the input, followed by the digits of the block's
number. So a long query can serve as an address where it lies, without being copied. Each of its bits is then paid for
twice, once for reading the entry and once for writing it, while the attacker is charged four times. -/

noncomputable section
namespace ConstantNoise
open Complexity
variable {σ α β : Type} [Store σ] [Bits α] [Bits β] {l d n : ℕ}

/-! ## Where a block is kept -/

/-- The function, the input, and the number of the block, counted from 0. -/
abbrev HashKey : Type := Shake × List F2 × ℕ

/-- The attacker counts the blocks from 1, and writes the binary digits after the leading one. This is their number. -/
def HashKey.digits (key : HashKey) : ℕ := (key.2.2 + 1).log2

def HashKey.address (key : HashKey) : List F2 := key.2.1 ++ List.ofFn (bin key.digits (key.2.2 + 1))

/-- An entry has 1345 bits. Its offset tells the function and the number of digits. -/
def hashOffset (f : Shake) (d : ℕ) : ℕ := 1345 * (2 * d + if f = .shake128 then 0 else 1)

theorem HashKey.number_eq (key : HashKey) : key.2.2 + 1 = 2 ^ key.digits + num (bin key.digits (key.2.2 + 1)) := by
  have lo : 2 ^ key.digits ≤ key.2.2 + 1 := Nat.log2_self_le (by omega)
  have hi : key.2.2 + 1 < 2 ^ (key.digits + 1) := Nat.lt_log2_self
  rw [num_bin_eq_mod, Nat.mod_eq_sub_mod lo, Nat.mod_eq_of_lt (by omega)]
  omega

/-- The entries of different keys do not overlap. -/
theorem HashKey.eq_of_overlap {key key' : HashKey} {i : ℕ} (lt : i < 1345) (address : key.address = key'.address)
    (lo : hashOffset key'.1 key'.digits ≤ hashOffset key.1 key.digits + i)
    (hi : hashOffset key.1 key.digits + i < hashOffset key'.1 key'.digits + 1345) : key = key' := by
  obtain ⟨shake, digits⟩ : key.1 = key'.1 ∧ key.digits = key'.digits := by
    revert lo hi
    cases key.1 <;> cases key'.1 <;> simp [hashOffset] <;> omega
  rw [HashKey.address, HashKey.address, digits] at address
  obtain ⟨input, low⟩ := List.append_inj' address (by simp)
  have number := key.number_eq
  rw [digits, List.ofFn_injective low, ← key'.number_eq] at number
  exact Prod.ext shake (Prod.ext input (by omega))

/-- The key is for the function `f`, its number has `d` digits, and it is kept under the address `x`. -/
def HashKey.HasForm (key : HashKey) (f : Shake) (d : ℕ) (x : List F2) : Prop := key.1 = f ∧ key.digits = d ∧ key.address = x

/-- The key of block number 2^d + `digits`, counted from 1. -/
def hashKey (f : Shake) (x : List F2) (digits : Str d) : HashKey := (f, x, 2 ^ d + num digits - 1)

theorem hashKey_hasForm (f : Shake) (x : List F2) (digits : Str d) :
    (hashKey f x digits).HasForm f d (x ++ List.ofFn digits) := by
  have := num_lt digits
  have number : (hashKey f x digits).2.2 + 1 = 2 ^ d + num digits := Nat.sub_add_cancel (by omega)
  have count : (hashKey f x digits).digits = d := by
    rw [HashKey.digits, number, Nat.log2_eq_iff (by omega)]
    omega
  refine ⟨rfl, count, ?_⟩
  rw [HashKey.address, count, number, ← bin_mod, Nat.add_mod_left, bin_mod, bin_num]
  rfl

/-- An entry is a bit 1 and the block, or zeros. -/
def hashEntry (block : Option Tape) : Str 1345 := block.elim 0 fun b => Fin.cons 1 (b.take 1344)

instance : Store HashTable where
  Slot := Unit
  cells _ _ _ := True
  Holds _ M table :=
    ∀ key : HashKey, ((M () key.address).drop (hashOffset key.1 key.digits)).take 1345 = hashEntry (table key)

instance : Blank HashTable := ⟨fun _ => none, 1, ⟨fun _ => 0, fun _ _ _ => rfl, fun _ => Nat.one_pos⟩, fun _ _ => rfl⟩

/-! ## Blocks and addresses on wires -/

theorem Shake.blockLength_le (f : Shake) : f.blockLength ≤ 1344 := by cases f <;> decide

instance : ZeroBits (Clipped l) := ⟨clip l 0, fun _ => rfl⟩

/-- The bits of a clipped tape that lie on wires. -/
def Clipped.visible (s : Clipped l) : Str l := Tape.take s l

@[fun_prop] theorem isProj_visible {s : α → Clipped l} (h : IsProj s) : IsProj fun a => (s a).visible := h

theorem isProj_clip {s : α → Tape} (h : IsProj fun a => (s a).take l) : IsProj fun a => clip l (s a) := h

theorem isProj_clip_shorter (le : d ≤ l) : IsProj fun s : Clipped l => clip d s :=
  isProj_clip (.pi fun i => (isProj_visible IsProj.id).at (i.castLE le))

/-- A block that lies on wires as its entry. -/
structure AsEntry (f : Shake) where
  block : Str f.blockLength

instance {f : Shake} : Bits (AsEntry f) := ⟨Idx (Str 1345), fun j e => hashEntry (some (tape e.block)) j.1⟩

@[fun_prop] theorem isProj_asEntry {f : Shake} {block : α → Str f.blockLength} (h : IsProj block) :
    IsProj fun a => AsEntry.mk (block a) :=
  (IsProj.const (1 : F2)).cons (h.wiredTape.take 1344)

/-- The wires of a value can be put in the order of its string. -/
theorem exists_shows_string (σ K : Type) [Store σ] [Bits K] [Format K] [Wired K] :
    ∃ order : Idx K ≃ Fin (bitLength K), Place.Shows (.input 0) order fun (_ : σ) key => (tape key).take (bitLength K) := by
  obtain ⟨order, bits⟩ := Wired.order (α := K)
  refine ⟨order, fun _ _ _ key x _ input => funext fun i => ?_⟩
  obtain ⟨j, rfl⟩ := order.surjective i
  simp only [Place.read, Tape.drop_zero, Tape.take_apply, input, bits]

theorem Place.Shows.fst {m : ℕ} {p : Place (Slot σ)} {order : Idx α ≃ Fin n} {v : σ → α → Str l} (h : p.Shows order v)
    (order' : Idx β ≃ Fin m) : p.Shows (pairOrder order order') fun s q => v s q.1 :=
  fun src M s q x holds input => h src M s q.1 x holds fun j => input (.inl j)

/-! ## Reading and writing

The table is a part of the state, and the address of the key is the `string` at the place `p`. -/

variable {get : σ → HashTable} {set : σ → HashTable → σ} (part : IsPart get set) {order : Idx α ≃ Fin n}
  {p : Place (Slot σ)} {string : σ → α → Str l} (shows : p.Shows order string) {f : Shake} {key : σ → α → HashKey}
  (form : ∀ s a, (key s a).HasForm f d (List.ofFn (string s a)))
include part shows form

theorem routine_readEntry :
    Routine (fun s a => .pure (s, (get s (key s a)).map (clip 1344))) ⟨n + l + p.cost + 1346, n + 1, n + 1345, 0⟩ := by
  obtain ⟨slot, -, -, holds⟩ := part
  have entry : (Place.computed (slot ()) (hashOffset f d) p l).Shows order fun s a => hashEntry (get s (key s a)) := by
    intro src M s a x now input
    obtain ⟨shake, digits, address⟩ := form s a
    rw [Place.read, shows src M s a x now input, ← address, ← shake, ← digits]
    exact (holds src M s now).1 _
  refine (Routine.reinterpret (g := fun s a => (s, (get s (key s a)).map (clip 1344))) (RoutineOn.load entry).of_consecutive
    (fun | Sum.inl _ => ⟨0, ()⟩ | Sum.inr j => ⟨j.1.succ, ()⟩) fun s a j => ?_).mono ?_
  · dsimp only
    cases get s (key s a) <;> cases j <;> rfl
  · unfold_costs
    rw [Place.cost]
    omega

theorem routine_writeEntry :
    Routine (fun s (q : α × Str f.blockLength) => .pure (set s (Function.update (get s) (key s q.1) (some (tape q.2))), ()))
      ⟨n + l + p.cost + 2691, n + 1346, n + 1345, 0⟩ := by
  obtain ⟨slot, -, cells, holds⟩ := part
  have entry : (Place.input n).Shows (pairOrder (β := AsEntry f) order (stringOrder 1345))
      fun (_ : σ) q => hashEntry (some (tape q.2.block)) :=
    fun _ _ _ _ _ _ input => funext fun i => input (.inr ⟨i, ()⟩)
  refine .of_program ((RoutineOn.store (slot ()) (hashOffset f d) (shows.fst _) entry
    (fun s q => set s (Function.update (get s) (key s q.1) (some (tape q.2.block)))) (fun _ _ _ => cells () _ _ trivial)
    fun src M s q now => ?written).of_consecutive.comp_proj (.of fun q => (q.1, ⟨q.2⟩))) ?cost
  case cost =>
    unfold_costs
    rw [Place.cost]
    omega
  obtain ⟨shake, digits, address⟩ := form s q.1
  refine (holds src M s now).2 _ _ (fun z other => funext₂ fun _ _ => ite_eq_right fun h => other () h.1.symm)
    fun other => funext fun i => ?_
  rcases eq_or_ne other (key s q.1) with rfl | ne
  · rw [Function.update_self, shake, digits]
    exact (ite_eq_left ⟨rfl, address, by omega, by omega⟩).trans (by rw [Nat.add_sub_cancel_left, tape_str_val])
  · rw [Function.update_of_ne ne, ← (holds src M s now).1 other]
    exact ite_eq_right fun ⟨_, same, lo, hi⟩ =>
      ne (HashKey.eq_of_overlap i.2 (same.trans address.symm) (by rwa [shake, digits]) (by rwa [shake, digits]))

/-- Look a block up, and draw it if it is new. The first `bits` bits of the block are handed on. -/
theorem routine_block (same : ∀ s, set s (get s) = s) (bits : ℕ) :
    Routine (fun s a => (Lazy.block (key s a) (get s)).map fun r => (set s r.1, clip bits r.2))
      ⟨2 * (n + l + p.cost) + 6730, 2 * n + 4100, 2 * n + 5400, 0⟩ := by
  have stored := (isProj_clip_shorter f.blockLength_le).comp (isProj_getD (IsProj.id (α := α × Option (Clipped 1344))).snd)
  have old := Routine.wiring (σ := σ) (isProj_visible stored)
  have new := (Routine.draw (σ := σ) (α := α × Option (Clipped 1344)) f.blockLength).bind
    (((routine_writeEntry part shows form).comp_proj (.of fun ((a, _), block) => (a, block))).map_proj IsProj.id.fst.snd)
  have either := Routine.ite old new (IsProj.id.snd.bit (Sum.inl ())) fun q => isSome_iff_bit q.2
  refine .of_program ((routine_readEntry part shows form).bind
    (either.map_proj (isProj_clip (IsProj.id.snd.wiredTape.take bits)))) ?_ fun s a => ?_
  · have := f.blockLength_le
    unfold_costs
    count_bits
    omega
  · obtain rfl := (form s a).1
    rw [Lazy.block, Law.pure_bind]
    cases get s (key s a)
    exacts [rfl, congrArg (fun s => Law.pure (s, _)) (same s)]

end ConstantNoise
