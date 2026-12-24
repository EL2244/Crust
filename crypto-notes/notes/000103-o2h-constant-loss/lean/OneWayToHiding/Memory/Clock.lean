import OneWayToHiding.Definitions.Walk
import OneWayToHiding.Memory.Gadgets

/-! # The clock, and a state of the walk in qubits

Since every function of the clock is looked up in a table, any encoding of the clock will do. -/

noncomputable section
namespace OneWayToHiding.Memory
open Matrix Shared.Quantum Function
variable {a b m n : ℕ} {Q : Type}

open Classical in
/-- The values of the clock for `n` blocks. -/
def clocks (n : ℕ) : Finset Clock := (Finset.range n).image .startOf ∪ (Finset.range n).image .endOf

@[simp] theorem startOf_mem_clocks {i : ℕ} : .startOf i ∈ clocks n ↔ i < n := by simp [clocks]
@[simp] theorem endOf_mem_clocks {i : ℕ} : .endOf i ∈ clocks n ↔ i < n := by simp [clocks]

theorem sum_clocks {M : Type} [AddCommMonoid M] (f : Clock → M) :
    ∑ c ∈ clocks n, f c = ∑ i ∈ Finset.range n, f (.startOf i) + ∑ i ∈ Finset.range n, f (.endOf i) := by
  classical
  rw [clocks, Finset.sum_union (by simp [Finset.disjoint_left]), Finset.sum_image fun _ _ _ _ => Clock.startOf.inj,
    Finset.sum_image fun _ _ _ _ => Clock.endOf.inj]

/-- `g` exchanges values of the clock in pairs. Each part of a step moves the clock in this way. -/
def Pairs (n : ℕ) (g : Clock → Clock) : Prop := ∀ c ∈ clocks n, g c ∈ clocks n ∧ g (g c) = c

structure ClockCode (n m : ℕ) where
  encode : Clock → Bits m
  decode : Bits m → Clock
  decode_encode : ∀ c ∈ clocks n, decode (encode c) = c

theorem exists_clockCode {l : ℕ} (pos : 0 < n) (le : n ≤ 2 ^ l) : ∃ m, m ≤ l + 1 ∧ 2 ^ m ≤ 4 * n ∧ Nonempty (ClockCode n m) := by
  refine ⟨Nat.clog 2 n + 1, Nat.succ_le_succ (Nat.clog_le_of_le_pow le), ?_, ?_⟩
  · rcases h : Nat.clog 2 n with _ | k
    · omega
    · have : ¬n ≤ 2 ^ k := fun le => by have := Nat.clog_le_of_le_pow le; omega
      omega
  · obtain ⟨e⟩ : Nonempty ({c // c ∈ clocks n} ↪ Bits (Nat.clog 2 n + 1)) := Embedding.nonempty_of_card_le (by
      have count : (clocks n).card = n + n := by
        rw [Finset.card_eq_sum_ones, sum_clocks, ← Finset.card_eq_sum_ones, Finset.card_range]
      have := Nat.le_pow_clog one_lt_two n
      simp only [Fintype.card_coe, count, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; omega)
    refine ⟨extend Subtype.val e fun _ _ => false, extend e Subtype.val fun _ => .startOf 0, fun c hc => ?_⟩
    exact (congrArg _ (Subtype.val_injective.extend_apply e _ ⟨c, hc⟩)).trans (e.injective.extend_apply ..)

namespace ClockCode
variable (code : ClockCode n m)

/-- The address (clock, inactive). -/
def short : Address (Control m) (Clock × Bool) := Address.extend ⟨m, .clock, code.decode⟩ .inactive

/-- The address (clock, inactive, result of the test). -/
def long : Address (Control m) ((Clock × Bool) × Bool) := code.short.extend .crucial

theorem read_short (r : Registers a m) : code.short.read r.control = (code.decode r.clock, r.inactive) := rfl

theorem read_long (r : Registers a m) : code.long.read r.control = ((code.decode r.clock, r.inactive), r.crucial) := rfl

/-- The registers between two parts of a step. -/
abbrev registers (a : ℕ) (c : Clock) (x : Bool × Bool) : Registers a m := ⟨code.encode c, x.1, x.2, false, fun _ => false⟩

/-- The part of a state of the walk that belongs to one value of the clock. -/
def storedAt (a b : ℕ) (c : Clock) (φ : Bool × Bool → Ket (Q → Bool)) : Ket (Q ⊕ Work a b m → Bool) :=
  ∑ x, held b (code.registers a c x) (φ x)

/-- A state of the walk, as a state of the qubits. -/
def stored (a b : ℕ) (Ψ : WalkState (Q → Bool)) : Ket (Q ⊕ Work a b m → Bool) := ∑ c ∈ clocks n, code.storedAt a b c (Ψ c)

theorem storedAt_add (c : Clock) (φ χ : Bool × Bool → Ket (Q → Bool)) :
    code.storedAt a b c (φ + χ) = code.storedAt a b c φ + code.storedAt a b c χ := by
  simp only [storedAt, Pi.add_apply, held_add, Finset.sum_add_distrib]

variable [Fintype Q] [DecidableEq Q]

/-- To see what an operator does to a stored state, it suffices to see, for each value of the clock, what stays there and what
moves to its partner. -/
theorem mulVec_stored {M : Op (Q ⊕ Work a b m → Bool)} {g : Clock → Clock} (pairs : Pairs n g) {Ψ Φ : WalkState (Q → Bool)}
    (stays moves : WalkState (Q → Bool))
    (each : ∀ c ∈ clocks n, M *ᵥ code.storedAt a b c (Ψ c) = code.storedAt a b c (stays c) + code.storedAt a b (g c) (moves c))
    (total : ∀ c ∈ clocks n, Φ c = stays c + moves (g c)) : M *ᵥ code.stored a b Ψ = code.stored a b Φ := by
  have reorder : ∑ c ∈ clocks n, code.storedAt a b (g c) (moves c) = ∑ c ∈ clocks n, code.storedAt a b c (moves (g c)) :=
    Finset.sum_nbij' g g (fun c hc => (pairs c hc).1) (fun c hc => (pairs c hc).1) (fun c hc => (pairs c hc).2)
      (fun c hc => (pairs c hc).2) fun c hc => by rw [(pairs c hc).2]
  rw [stored, mulVec_sum, Finset.sum_congr rfl each, Finset.sum_add_distrib, reorder, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c hc => by rw [total c hc, storedAt_add]

/-- Move the clock to its partner, under a condition. -/
def moveIf (φ : (Clock × Bool) × Bool → Bool) (g : Clock → Clock) : Program a b (Q ⊕ Work a b m) :=
  flipClock code.long fun A k => φ A && xor (code.encode A.1.1 k) (code.encode (g A.1.1) k)

theorem moveIf_held {φ : (Clock × Bool) × Bool → Bool} {g : Clock → Clock} (pairs : Pairs n g) {c : Clock} (hc : c ∈ clocks n)
    (same : ∀ z χ, φ ((g c, z), χ) = φ ((c, z), χ)) (O side : Oracle a b) (S : Set (Bits a)) (z f χ : Bool) (x : Bits a)
    (ψ : Ket (Q → Bool)) : (code.moveIf φ g).op O side S *ᵥ held b ⟨code.encode c, z, f, χ, x⟩ ψ =
      held b ⟨code.encode (if φ ((c, z), χ) then g c else c), z, f, χ, x⟩ ψ := by
  refine flipClock_held code.long O side S ⟨code.encode c, z, f, χ, x⟩ ψ (fun k => ?_) ?_ <;>
    cases h : φ ((c, z), χ) <;>
    simp [read_long, code.decode_encode c hc, code.decode_encode _ (pairs c hc).1, (pairs c hc).2, same, h]
  exact funext fun _ => Bool.xor_comm ..

end ClockCode
end OneWayToHiding.Memory
