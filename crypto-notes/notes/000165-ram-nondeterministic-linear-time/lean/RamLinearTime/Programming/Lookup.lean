import RamLinearTime.Background.Digits
import RamLinearTime.Programming.Loops

/-! # Going through an array, and looking things up in it

A word RAM has a cell for every word, so a dictionary is just an array indexed by the keys. -/

namespace RamLinearTime

/-- Among the members of `l`, the key determines the value. -/
def Determines {β : Type} (l : List β) (key : β → ℕ × ℕ) (value : β → ℕ) : Prop :=
  ∀ e ∈ l, ∀ e' ∈ l, key e = key e' → value e = value e'

variable {α : Type} {input : α → List ℕ} {T N B : α → ℕ} (hN : Computed input T N) (time : Affords T N)
include hN time

theorem decided_forall (P : α → ℕ → Prop) (test : (within input T).Test fun q => P q.1 q.2) :
    Decided input T fun a => ∀ i < N a, P a i := by
  classical
  obtain ⟨fails, hfails, zero⟩ : ∃ F : α → ℕ → ℕ, ((within input T).Array fun q => F q.1) ∧ ∀ a i, F a i = 0 ↔ P a i :=
    ⟨fun a i => if P a i then 0 else 1, within_array (F := fun a i => if P a i then 0 else 1) (by const_time), by grind⟩
  let A (a : α) : Automaton := ⟨fun _ _ => 0, fun _ _ _ => 0, fun i s _ => min (s + fails a i) 1⟩
  have state (a k) : (A a).state k = 0 ↔ ∀ i < k, P a i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.forall_lt_succ_right, ← ih, ← zero]
      change min ((A a).state k + fails a k) 1 = 0 ↔ _
      omega
  exact ((computed_run (A := A) (N := fun _ => 2) (by constructor <;> simp only [A] <;> const_time) (ConstTime.const _ 2)
    (fun a => by constructor <;> simp [A]) hN time).1.eq (ConstTime.const _ 0)).congr fun q => (state ..).symm

/-- **A dictionary.** From a key we find in constant time an index that has this key. -/
theorem exists_lookup (key : α → ℕ → ℕ) (hkey : (within input T).Array fun q => key q.1) (hB : Computed input T B)
    (small : ∀ a, ∀ i < N a, key a i ≤ B a) : ∃ find : α → ℕ → ℕ, ((within input T).Array fun q => find q.1) ∧
      ∀ a, ∀ i < N a, find a (key a i) < N a ∧ key a (find a (key a i)) = key a i := by
  let A (a : α) : Automaton := ⟨fun i _ => min (key a i) (B a), fun i _ _ => min i (N a), fun _ _ _ => 0⟩
  have finds (a k) (le : k ≤ N a) : ∀ i < k, (A a).memory k (key a i) < k ∧ key a ((A a).memory k (key a i)) = key a i := by
    induction k with
    | zero => nofun
    | succ k ih =>
      replace ih := ih (by omega)
      rw [Automaton.memory_succ, show (A a).cell k = key a k from min_eq_left (small a k le),
        show (A a).left k = k from min_eq_left (Nat.le_of_succ_le le)]
      generalize (A a).memory k = memory at ih
      clear * - ih
      grind [Function.update_apply]
  exact ⟨fun a => (A a).memory (N a), (computed_run (A := A) (N := fun a => B a + N a + 1)
    (by constructor <;> simp only [A] <;> const_time) (by const_time) (fun a => by constructor <;> simp only [A] <;> omega) hN time).2,
    fun a => finds a _ le_rfl⟩

theorem decided_determines {β : Type} (item : α → ℕ → β) (key key' value : α → β → ℕ) (hB : Computed input T B)
    (small : ∀ a, ∀ i < N a, key a (item a i) < B a ∧ key' a (item a i) < B a)
    (hkey : (within input T).Array fun q i => key q.1 (item q.1 i))
    (hkey' : (within input T).Array fun q i => key' q.1 (item q.1 i))
    (hvalue : (within input T).Array fun q i => value q.1 (item q.1 i)) :
    Decided input T fun a => Determines ((List.range (N a)).map (item a)) (fun e => (key a e, key' a e)) (value a) := by
  let both (a : α) (i : ℕ) := key a (item a i) + B a * key' a (item a i)
  obtain ⟨find, hfind, finds⟩ := exists_lookup hN time (B := fun a => B a * B a) both (by dsimp only [both]; const_time) (hB.mul hB)
    fun a i lt => (Nat.add_mul_lt_mul_of_lt_of_lt (small a i lt).1 (small a i lt).2).le
  have same {a i j} (hi : i < N a) (hj : j < N a) :
      both a i = both a j ↔ key a (item a i) = key a (item a j) ∧ key' a (item a i) = key' a (item a j) := by
    refine ⟨fun eq => ⟨?_, ?_⟩, fun eq => by simp only [both, eq]⟩
    · simpa only [both, two_digits_mod (small a i hi).1, two_digits_mod (small a j hj).1] using congrArg (· % B a) eq
    · simpa only [both, two_digits_div (small a i hi).1, two_digits_div (small a j hj).1] using congrArg (· / B a) eq
  refine (decided_forall hN time (fun a i => value a (item a (find a (both a i))) = value a (item a i))
    ((hvalue (hfind ((hkey within_index).add (hB.mul (hkey' within_index))))).eq (hvalue within_index))).congr fun ⟨a, _⟩ => ?_
  simp only [Determines, List.forall_mem_map, List.mem_range, Prod.mk.injEq]
  exact ⟨fun h i lt => h _ (finds a i lt).1 i lt ((same (finds a i lt).1 lt).1 (finds a i lt).2),
    fun h i hi j hj eq => by rw [← h i hi, ← h j hj, (same hi hj).2 eq]⟩

end RamLinearTime
