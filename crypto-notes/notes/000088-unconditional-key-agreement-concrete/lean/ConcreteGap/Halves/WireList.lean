import Mathlib
import Shared.Complexity.Definitions.Bits

/-!
# Drawing a circuit with forks

We list the wires of the circuit, and put copies of its two arguments before each gate. A copy is a fork. It reads the
latest earlier wire with the same value, so no wire is read by two forks.
The extra inputs `p` of the circuit go into the functions at the gates.
-/

noncomputable section
namespace ConcreteGap
open Complexity Finset Classical

variable {α P : Type}

/-- A list of `n` wires, of which the first `q` are inputs. A gate reads the two wires before it, and every other wire is a
copy. The wires depend on the parameter `p`, and so may the functions at the gates. -/
structure IsWireList (q n : ℕ) (gates : Finset ℕ) (wire : ℕ → P → α → F2) : Prop where
  le : q ≤ n
  gate : ∀ g ∈ gates, (q + 2 ≤ g ∧ g < n ∧ g - 1 ∉ gates ∧ g - 2 ∉ gates) ∧
    ∃ op : P → F2 → F2 → F2, ∀ p x, wire g p x = op p (wire (g - 2) p x) (wire (g - 1) p x)
  copy : ∀ v, q ≤ v → v < n → v ∉ gates → ∃ u < v, wire u = wire v

/-- Appending a gate, with the copies of its arguments. -/
theorem IsWireList.add_gate {q n a b : ℕ} {gates : Finset ℕ} {wire : ℕ → P → α → F2} (list : IsWireList q n gates wire)
    (ha : a < n) (hb : b < n) (op : P → F2 → F2 → F2) :
    ∃ wire', IsWireList q (n + 3) (insert (n + 2) gates) wire' ∧ (∀ u < n, wire' u = wire u) ∧
      ∀ p x, wire' (n + 2) p x = op p (wire a p x) (wire b p x) := by
  obtain ⟨wire', old, left, right, new⟩ : ∃ wire' : ℕ → P → α → F2, (∀ u < n, wire' u = wire u) ∧ wire' n = wire a ∧
      wire' (n + 1) = wire b ∧ ∀ p x, wire' (n + 2) p x = op p (wire a p x) (wire b p x) :=
    ⟨fun u => if u < n then wire u else if u = n then wire a else if u = n + 1 then wire b else
      fun p x => op p (wire a p x) (wire b p x), fun u hu => ite_eq_left hu, by simp, by simp, by simp⟩
  have le := list.le
  have below (g : ℕ) (hg : g ∈ gates) : g < n := (list.gate g hg).1.2.1
  refine ⟨wire', ⟨by omega, fun g hg => ?_, fun v hq hn fork => ?_⟩, old, new⟩
  · rcases mem_insert.1 hg with rfl | hg
    · exact ⟨by grind, op, fun p x => by simp [new, left, right]⟩
    · obtain ⟨place, op', hop⟩ := list.gate g hg
      exact ⟨by grind, op', by rwa [old g (by omega), old (g - 2) (by omega), old (g - 1) (by omega)]⟩
  · obtain lt | rfl | rfl : v < n ∨ v = n ∨ v = n + 1 := by grind
    · obtain ⟨u, hu, same⟩ := list.copy v hq lt (by grind)
      exact ⟨u, hu, by rw [old u (by omega), old v lt, same]⟩
    · exact ⟨a, ha, by rw [old a ha, left]⟩
    · exact ⟨b, by omega, by rw [old b hb, right]⟩

/-- Every circuit can be written as such a list. Here `A` are the input wires of the circuit, each of which is a function of
`p` and of one of the `q` inputs. -/
theorem exists_wireList {β : Type} (pair : P → α → β) {q s : ℕ} (input : ℕ → α → F2) {A S : Set (β → F2)}
    (hA : ∀ f ∈ A, ∃ u < q, ∃ φ : P → F2 → F2, ∀ p x, f (pair p x) = φ p (input u x)) (circuit : AddGates A s S) :
    ∃ n gates wire, IsWireList q n gates wire ∧ #gates ≤ s ∧ (∀ u < q, ∀ p, wire u p = input u) ∧
      ∀ f ∈ S, ∃ u < n, ∃ φ : P → F2 → F2, ∀ p x, f (pair p x) = φ p (wire u p x) := by
  induction circuit with
  | start => exact ⟨q, ∅, fun u _ => input u, ⟨le_rfl, by simp, by omega⟩, le_rfl, fun _ _ _ => rfl, hA⟩
  | @gate s S f f' op _ hf hf' ih =>
    obtain ⟨n, gates, wire, list, few, inputs, found⟩ := ih
    obtain ⟨a, ha, φ, hφ⟩ := found f hf
    obtain ⟨b, hb, ψ, hψ⟩ := found f' hf'
    obtain ⟨wire', list', old, new⟩ := list.add_gate ha hb fun p u v => op (φ p u) (ψ p v)
    refine ⟨n + 3, _, wire', list', (card_insert_le _ _).trans (by omega), fun u hu => ?_, ?_⟩
    · rw [old u (hu.trans_le list.le)]
      exact inputs u hu
    · rintro g (rfl | hg)
      · exact ⟨n + 2, by omega, fun _ b => b, fun p x => by simp only [new, hφ, hψ]⟩
      · obtain ⟨u, hu, χ, hχ⟩ := found g hg
        exact ⟨u, by omega, χ, old u hu ▸ hχ⟩

namespace IsWireList
variable {q n : ℕ} {gates : Finset ℕ} {wire : ℕ → P → α → F2}

/-- The latest earlier wire that is equal to the wire `v`. -/
def original (wire : ℕ → P → α → F2) (v : ℕ) : ℕ := Nat.findGreatest (fun u => wire u = wire v) (v - 1)

/-- The arguments of each wire in the list. -/
def args (q n : ℕ) (gates : Finset ℕ) (wire : ℕ → P → α → F2) (v : ℕ) : Finset ℕ :=
  if v ∈ gates then {v - 2, v - 1} else if q ≤ v ∧ v < n then {original wire v} else ∅

variable (list : IsWireList q n gates wire)
include list

theorem original_spec {v : ℕ} (h : q ≤ v ∧ v < n) (fork : v ∉ gates) :
    original wire v < v ∧ wire (original wire v) = wire v := by
  obtain ⟨u, lt, same⟩ := list.copy v h.1 h.2 fork
  exact ⟨(Nat.findGreatest_le _).trans_lt (by omega),
    Nat.findGreatest_spec (P := fun u => wire u = wire v) (by omega : u ≤ v - 1) same⟩

theorem args_lt (v : ℕ) : ∀ u ∈ args q n gates wire v, u < v := by
  unfold args
  split_ifs with gate fork
  · have := (list.gate v gate).1
    grind
  · simpa using (list.original_spec fork gate).1
  · simp

/-- A wire is read by at most one gate and at most one fork. -/
theorem reader_unique {u v w : ℕ} (hv : u ∈ args q n gates wire v) (hw : u ∈ args q n gates wire w)
    (alike : v ∈ gates ↔ w ∈ gates) : v = w := by
  wlog lt : v < w generalizing v w
  · exact (not_lt.1 lt).eq_or_lt.elim Eq.symm fun lt => (this hw hv alike.symm lt).symm
  unfold args at hv hw
  by_cases gate : v ∈ gates
  · rw [ite_eq_left gate] at hv
    rw [ite_eq_left (alike.1 gate)] at hw
    have := (list.gate v gate).1
    exact absurd (by convert gate; grind) (list.gate w (alike.1 gate)).1.2.2.1
  · obtain ⟨forkv, rfl⟩ : (q ≤ v ∧ v < n) ∧ u = original wire v := by grind
    obtain ⟨forkw, same⟩ : (q ≤ w ∧ w < n) ∧ original wire v = original wire w := by grind
    obtain ⟨earlier, hv⟩ := list.original_spec forkv gate
    have : v ≤ original wire w :=
      Nat.le_findGreatest (by omega) (by rw [← hv, same, (list.original_spec forkw (mt alike.2 gate)).2])
    omega

theorem degree_le (V : Finset ℕ) (v : ℕ) : #(args q n gates wire v) + #{w ∈ V | v ∈ args q n gates wire w} ≤ 3 := by
  by_cases gate : v ∈ gates
  · have forks {w : ℕ} (h : v ∈ args q n gates wire w) : w ∉ gates := fun hw => by
      have := (list.gate w hw).1
      grind [args]
    have : #{w ∈ V | v ∈ args q n gates wire w} ≤ 1 := card_le_one.2 fun a ha b hb =>
      list.reader_unique (mem_filter.1 ha).2 (mem_filter.1 hb).2 (by grind)
    have : #(args q n gates wire v) ≤ 2 := by rw [args, ite_eq_left gate]; exact card_le_two
    omega
  · have : #{w ∈ V | v ∈ args q n gates wire w} ≤ 2 :=
      card_le_card_of_injOn (t := (univ : Finset Bool)) (fun w => decide (w ∈ gates)) (fun _ _ => mem_univ _)
        fun a ha b hb h => list.reader_unique (mem_filter.1 ha).2 (mem_filter.1 hb).2 (by simpa using h)
    have : #(args q n gates wire v) ≤ 1 := by rw [args, ite_eq_right gate]; split_ifs <;> simp
    omega

end IsWireList
end ConcreteGap
