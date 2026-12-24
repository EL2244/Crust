import ShannonKEM.Quantum.Simulation.Network.Switches
/-!
# The keys of a table, as an increasing list of numbers
-/
noncomputable section
namespace ShannonKEM.KEM.Simulation.Network
open Sum Function Finset
variable {Key : Type} [Fintype Key] {κ : ℕ}

theorem exists_number (n : ℕ) (x : Bits (Fin n)) : ∃ m < 2 ^ n, ∀ i : Fin n, digit m i = x i := by
  induction n with
  | zero => exact ⟨0, Nat.one_pos, (·.elim0)⟩
  | succ n ih =>
    obtain ⟨m, small, same⟩ := ih (x ·.succ)
    have := (x 0).val_lt
    refine ⟨2 * m + (x 0).val, by omega, Fin.cases ?_ fun i => ?_⟩
    · have bit : truth ((x 0).val = 1) = x 0 := by
        rcases (by decide : ∀ b : Bit, b = 0 ∨ b = 1) (x 0) with h | h <;> rw [h]
        exacts [truth_neg (by decide), truth_pos rfl]
      refine (truth_congr ?_).trans bit
      rw [Fin.val_zero, pow_zero]
      omega
    · rw [← same, digit, Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul,
        show (2 * m + (x 0).val) / 2 = m by omega, digit]

/-- Keys are read as odd numbers. An entry takes the even number below, so that there are no ties. -/
theorem exists_numbering (keys : Fintype.card Key = κ) :
    ∃ (place : Unit ⊕ Key ≃ Fin (κ + 1)) (number : Bits Key → ℕ), ∀ x,
      number x < 2 ^ (κ + 1) ∧ number x % 2 = 1 ∧ ∀ i, digit (number x) (place i) =
        ((fun _ => 1) ⧺ x) i := by
  obtain ⟨e⟩ : Nonempty (Unit ⊕ Key ≃ Fin (κ + 1)) := ⟨Fintype.equivOfCardEq (by simp [keys, add_comm])⟩
  obtain ⟨place, lowest⟩ : ∃ place : Unit ⊕ Key ≃ Fin (κ + 1), place (inl ()) = 0 :=
    ⟨e.trans (Equiv.swap (e (inl ())) 0), Equiv.swap_apply_left ..⟩
  choose number small same using fun x : Bits Key => exists_number _ (((fun _ => 1) ⧺ x) ∘ place.symm)
  replace same (x i) : digit (number x) (place i) = ((fun _ => 1) ⧺ x) i := by simp [same]
  exact ⟨place, number, fun x => ⟨small x, by simpa [digit, lowest] using same x (inl ()), same x⟩⟩

/-- List the keys `D` in increasing order, after a zero. The differences of any function along this list,
up to `q`, add up to one of its values, and to the value at `q` if that is a key. -/
theorem exists_listing (D : Finset ℕ) {total : ℕ} (room : D.card < total) :
    ∃ key : ℕ → ℕ, Monotone key ∧ (∀ n, key n = 0 ∨ key n ∈ D) ∧ ∀ q, ∃ p,
      (q ∈ D → p = q) ∧ ∀ V : ℕ → Bit,
      ∑ n ∈ range total, (if key n ≤ q then
        (if n = 0 then 0 else V (key (n - 1))) + V (key n) else 0) = V p := by
  obtain ⟨key, sorted, first, member, onto⟩ : ∃ key : ℕ → ℕ, Monotone key ∧ key 0 = 0 ∧
      (∀ n, key n = 0 ∨ key n ∈ D) ∧ ∀ q ∈ D, ∃ n ≤ D.card, key n = q := by
    clear room
    induction D using Finset.induction_on_max with
    | empty => exact ⟨0, monotone_const, by simp⟩
    | insert q D largest ih =>
      obtain ⟨key, sorted, first, member, onto⟩ := ih
      have below (n) : key n ≤ q := (member n).elim (by omega) fun h => (largest _ h).le
      rw [card_insert_of_notMem fun h => (largest q h).false]
      refine ⟨fun n => if n ≤ D.card then key n else q, fun m n h => ?_, by simpa using first, by grind,
        (forall_mem_insert ..).2 ⟨⟨_, le_rfl, by simp⟩, fun p hp => (onto p hp).imp (by grind)⟩⟩
      have := sorted h
      grind
  refine ⟨key, sorted, member, fun q => ?_⟩
  have last (t : ℕ) : ∃ m, key m ≤ q ∧ (∀ n ≤ t, key n ≤ q → n ≤ m) ∧ m ≤ t ∧ ∀ V : ℕ → Bit,
      ∑ n ∈ range (t + 1), (if key n ≤ q then (if n = 0 then 0 else V (key (n - 1))) + V (key n) else 0) =
        V (key m) := by
    induction t with
    | zero => exact ⟨0, by simp [first]⟩
    | succ t ih =>
      obtain ⟨m, below, greatest, le, sums⟩ := ih
      by_cases h : key (t + 1) ≤ q
      · obtain rfl : m = t := le_antisymm le (greatest t le_rfl ((sorted t.le_succ).trans h))
        refine ⟨m + 1, h, fun _ h _ => h, le_rfl, fun V => ?_⟩
        rw [sum_range_succ, sums, ite_eq_left h, ite_eq_right m.succ_ne_zero]
        exact (by decide : ∀ a b : Bit, a + (a + b) = b) _ _
      · exact ⟨m, below, by grind, by omega, fun V => by rw [sum_range_succ, sums, ite_eq_right h, add_zero]⟩
  obtain ⟨t, rfl⟩ : ∃ t, total = t + 1 := ⟨total - 1, by omega⟩
  obtain ⟨m, below, greatest, -, sums⟩ := last t
  refine ⟨key m, fun present => ?_, sums⟩
  obtain ⟨n, _, rfl⟩ := onto q present
  exact le_antisymm below (sorted (greatest n (by omega) le_rfl))

end ShannonKEM.KEM.Simulation.Network
