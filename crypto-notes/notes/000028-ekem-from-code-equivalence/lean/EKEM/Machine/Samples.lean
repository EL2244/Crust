import EKEM.Machine.Classical
import Shared.Probability.Expectation
import Shared.Quantum.Vectors

/-! # Subroutines with random results

A subroutine may use coins and qubits. It has arrays and qubits of its own, which are 0 when it starts and are never
used again, so nothing has to be reset and different calls are independent. It can be put anywhere in a larger
program. -/

noncomputable section
namespace EKEM
open Complexity Shared.Quantum

variable {X Y Array Qubit Own Mine κ κ' α β γ : Type} [Bits α] [Bits β] [Bits γ]

namespace Machine

/-- The qubits in `Z` are 0. -/
def Clean (Z : Set Qubit) (ψ : Ket (Qubit → Bool)) : Prop := ∀ z, ∀ q ∈ Z, z q = true → ψ z = 0

theorem Clean.mono {Z Z' : Set Qubit} {ψ : Ket (Qubit → Bool)} (h : Clean Z ψ) (sub : Z' ⊆ Z) : Clean Z' ψ :=
  fun z q hq => h z q (sub hq)

/-- The rest of the run succeeds with conditional probability `r`, as long as the qubits `Z` are still 0. -/
def Claim.Worth [Fintype Qubit] [DecidableEq Qubit] (V : Claim Array Qubit) (Z : Set Qubit) (M : Memory Array)
    (r : ℝ) : Prop :=
  ∀ ψ, Clean Z ψ → V.yields M ψ (r * normSq ψ)

/-- Where a subroutine finds its argument, its tables, and its own arrays and qubits. -/
structure Layout (α κ Own Mine Array Qubit : Type) [Bits α] where
  arg : Idx α → Cell Array
  place : κ → Option Array
  own : Own ↪ Array
  mine : Mine ↪ Qubit
  arg_apart : ∀ j, arg j ∉ cells own
  place_apart : ∀ k o, place k ≠ some (own o)

namespace Layout
variable (L : Layout α κ Own Mine Array Qubit)

def Blank (M : Memory Array) : Prop := ∀ o i, M (L.own o, i) = false

/-- The argument and the tables are in place. -/
def Given (a : α) (T : κ → ℕ → Bool) (input : ℕ → Bool) (M : Memory Array) : Prop :=
  Keeps L.arg a M ∧ ∀ k, contents (L.place k) input M = T k

variable {L} in
theorem Given.changes {a T input M M'} (h : L.Given a T input M) (ch : Changes (cells L.own) M M') :
    L.Given a T input M' :=
  ⟨fun j => (ch _ (L.arg_apart j)).trans (h.1 j), fun k => (ch.contents (L.place_apart k) input).trans (h.2 k)⟩

def Halts (time : ℕ) (V₀ V₁ : Claim Array Qubit) : Prop :=
  ∀ M u, L.Blank M → (∀ M', Changes (cells L.own) M M' → V₁.halts M' u) → V₀.halts M (time + u)

/-- On the way from `V₀` to `V₁`, a sample of `μ` is put in the cells `result`. -/
def Draws [Fintype Qubit] [DecidableEq Qubit] (result : Idx β → Cell Own) (μ : Law β) (V₀ V₁ : Claim Array Qubit)
    (M : Memory Array) : Prop :=
  ∀ (Z : Set Qubit) (g : β → ℝ), (∀ q, L.mine q ∉ Z) →
    (∀ y M', Changes (cells L.own) M M' → Keeps (fun j => (L.own (result j).1, (result j).2)) y M' →
      V₁.Worth Z M' (g y)) → V₀.Worth (Z ∪ Set.range L.mine) M (μ.ex g)

end Layout
end Machine

open Machine

/-- In the situation `x`, a subroutine with the argument `u x` draws a sample of `f x`. Its description and its run take
at most `t` steps together. -/
def Samples (c : Computer) (hash : X → Hash) (table : κ → X → ℕ → Bool) (u : X → α) (f : X → Law β) (t : ℕ) : Prop :=
  ∃ (Own Mine : Type) (_ : Fintype Mine) (result : Idx β → Cell Own) (size time : ℕ),
    size + time ≤ t ∧ (c = .classical → IsEmpty Mine) ∧
    ∀ (Array Qubit : Type) [Fintype Qubit] [DecidableEq Qubit] (L : Layout α κ Own Mine Array Qubit),
      HasChart size fun H input V₀ V => L.Halts time V₀ (V ()) ∧
        ∀ x M, hash x = H → L.Blank M → L.Given (u x) (table · x) input M → L.Draws result (f x) V₀ (V ()) M

namespace Samples
variable {c : Computer} {hash : X → Hash} {table : κ → X → ℕ → Bool} {u : X → α} {f f' : X → Law β} {s t : ℕ}

theorem mono (h : Samples c hash table u f s) (le : s ≤ t) : Samples c hash table u f t :=
  let ⟨Own, Mine, fin, result, size, time, cost, rest⟩ := h
  ⟨Own, Mine, fin, result, size, time, cost.trans le, rest⟩

theorem congr (h : Samples c hash table u f t) (eq : ∀ x, f x = f' x) : Samples c hash table u f' t := funext eq ▸ h

/-- Call the subroutine in other situations, with a part of a larger argument and some of the tables. -/
theorem call (h : Samples c hash table u f t) (π : Y → X) {table' : κ' → Y → ℕ → Bool} {u' : Y → γ}
    (part : Idx α → Idx γ) (which : κ → κ') (hu : ∀ y j, bit (part j) (u' y) = bit j (u (π y)))
    (htable : ∀ y k, table' (which k) y = table k (π y)) :
    Samples c (fun y => hash (π y)) table' u' (fun y => f (π y)) t := by
  obtain ⟨Own, Mine, fin, result, size, time, cost, classical, chart⟩ := h
  refine ⟨Own, Mine, fin, result, size, time, cost, classical, fun Array Qubit _ _ L => ?_⟩
  exact (chart Array Qubit ⟨L.arg ∘ part, L.place ∘ which, L.own, L.mine, fun _ => L.arg_apart _,
    fun _ => L.place_apart _⟩).mono le_rfl fun H input V₀ V h => ⟨h.1, fun y M eq blank given =>
      h.2 (π y) M eq blank ⟨fun j => hu y j ▸ given.1 (part j), fun k => (given.2 (which k)).trans (htable y k)⟩⟩

theorem of_computes {v : X → β} (h : Computes ⟨.classical, hash, Set.range table⟩ (wires u) v t) :
    Samples c hash table u (fun x => .pure (v x)) (2 * (t + 2 * len α + len β + 3)) := by
  refine ⟨ℕ ⊕ Idx β, Empty, inferInstance, fun j => (.inr j, 0), _, _, (Nat.two_mul _).ge, fun _ => inferInstance,
    fun Array Qubit _ _ L => ?_⟩
  obtain ⟨act, block, run⟩ := h.block (Qubit := Qubit) (.trans .inl L.own) L.arg (fun j => (L.own (.inr j), 0)) L.place
    (fun _ _ => by simp) (fun j ⟨i, eq⟩ => L.arg_apart j ⟨_, eq⟩) (by simp [cells]) fun k _ => L.place_apart k _
  replace block := block.mono le_rfl (D' := cells L.own) <| by
    rintro _ (⟨i, eq⟩ | ⟨j, rfl⟩)
    exacts [⟨_, eq⟩, ⟨_, rfl⟩]
  refine block.chart.mono le_rfl fun H input V₀ V h => ⟨fun M u _ => h.1 M u, ?_⟩
  rintro x M rfl - given Z g - rest ψ clean
  exact h.2 _ _ _ (rest _ _ (block.changes _ _ _) (run x input M given.1 given.2) ψ (clean.mono Set.subset_union_left))

theorem bind {g : X × β → Law γ} (hf : Samples c hash table u f s)
    (hg : Samples c (fun p : X × β => hash p.1) (fun k p => table k p.1) (fun p => (u p.1, p.2)) g t) :
    Samples c hash table u (fun x => (f x).bind fun y => g (x, y)) (s + t) := by
  obtain ⟨Own₁, Mine₁, _, result₁, size₁, time₁, cost₁, classical₁, chart₁⟩ := hf
  obtain ⟨Own₂, Mine₂, _, result₂, size₂, time₂, cost₂, classical₂, chart₂⟩ := hg
  refine ⟨Own₁ ⊕ Own₂, Mine₁ ⊕ Mine₂, inferInstance, fun j => (.inr (result₂ j).1, (result₂ j).2), size₁ + size₂,
    time₁ + time₂, by omega, fun h => ⟨Sum.elim (classical₁ h).1 (classical₂ h).1⟩, fun Array Qubit _ _ L => ?_⟩
  let L₁ : Layout α κ Own₁ Mine₁ Array Qubit := ⟨L.arg, L.place, .trans .inl L.own, .trans .inl L.mine,
    fun j ⟨_, eq⟩ => L.arg_apart j ⟨_, eq⟩, fun k _ => L.place_apart k _⟩
  let L₂ : Layout (α × β) κ Own₂ Mine₂ Array Qubit :=
    ⟨Sum.elim L.arg fun j => (L₁.own (result₁ j).1, (result₁ j).2), L.place, .trans .inr L.own, .trans .inr L.mine,
      Sum.rec (fun j ⟨_, eq⟩ => L.arg_apart j ⟨_, eq⟩) fun _ ⟨_, eq⟩ => Sum.inr_ne_inl (L.own.injective eq),
      fun k _ => L.place_apart k _⟩
  have sub₁ : cells L₁.own ⊆ cells L.own := fun _ ⟨_, eq⟩ => ⟨_, eq⟩
  have sub₂ : cells L₂.own ⊆ cells L.own := fun _ ⟨_, eq⟩ => ⟨_, eq⟩
  have still {M M'} (blank : L.Blank M) (ch : Changes (cells L₁.own) M M') : L₂.Blank M' := fun o i =>
    (ch _ fun ⟨_, eq⟩ => Sum.inl_ne_inr (L.own.injective eq)).trans (blank _ i)
  refine ((chart₁ _ _ L₁).seq (fun _ => none) (chart₂ _ _ L₂)).mono le_rfl ?_
  rintro H input V₀ V ⟨V₁, first, second⟩
  refine ⟨fun M u blank rest => ?_, fun x M eq blank given Z φ apart rest ψ clean => ?_⟩
  · rw [Nat.add_assoc]
    exact first.1 M _ (fun _ => blank _) fun M' ch => second.1 M' u (still blank ch) fun M'' ch' =>
      rest M'' ((ch.mono sub₁).trans (ch'.mono sub₂))
  · refine first.2 x M eq (fun _ => blank _) given (Z ∪ Set.range L₂.mine) (fun y => (g (x, y)).ex φ) ?_
      (fun y M' ch kept => ?_) ψ (clean.mono ?_)
    · rintro q (h | ⟨_, eq⟩)
      exacts [apart _ h, Sum.inr_ne_inl (L.mine.injective eq)]
    · have given := given.changes (ch.mono sub₁)
      exact second.2 (x, y) M' eq (still blank ch) ⟨Sum.rec given.1 kept, given.2⟩ Z φ (fun _ => apart _)
        fun z M'' ch' => rest z M'' ((ch.mono sub₁).trans (ch'.mono sub₂))
    · rintro q ((h | ⟨_, eq⟩) | ⟨_, eq⟩)
      exacts [.inl h, .inr ⟨_, eq⟩, .inr ⟨_, eq⟩]

/-- Write down some tables, and call a subroutine that reads them. -/
theorem withTables [Finite κ'] {N : κ' → ℕ} {v : X → ∀ k, Fin (N k) → Bool}
    (hv : Computes ⟨.classical, hash, Set.range table⟩ (wires u) v s)
    (hf : Samples c hash (fun k x => padded (.ofFn (v x k))) u f t) :
    Samples c hash table u f (2 * (s + 2 * len α + len (∀ k, Fin (N k) → Bool) + 3) + t) := by
  obtain ⟨Own, Mine, fin, result, size, time, cost, classical, chart⟩ := hf
  set r := s + 2 * len α + len (∀ k, Fin (N k) → Bool) + 3
  refine ⟨(ℕ ⊕ κ') ⊕ Own, Mine, fin, fun j => (.inr (result j).1, (result j).2), r + size, r + time,
    by omega, classical,
    fun Array Qubit _ _ L => ?_⟩
  let L' : Layout α κ' Own Mine Array Qubit := ⟨L.arg, fun k => some (L.own (.inl (.inr k))), .trans .inr L.own, L.mine,
    fun j ⟨_, eq⟩ => L.arg_apart j ⟨_, eq⟩, by simp⟩
  obtain ⟨act, block, run⟩ := hv.block (Qubit := Qubit) (.trans (.trans .inl .inl) L.own) L.arg
    (fun j => (L.own (.inl (.inr j.1)), j.2.1.val)) L.place
    (by rintro ⟨k, i, ⟨⟩⟩ ⟨k', i', ⟨⟩⟩ eq
        obtain ⟨rfl, eq⟩ : k = k' ∧ i.val = i'.val := by simpa using eq
        rw [Fin.ext eq])
    (fun j ⟨i, eq⟩ => L.arg_apart j ⟨_, eq⟩) (by simp [cells]) fun k _ => L.place_apart k _
  have early := block.mono le_rfl (D' := cells fun o => L.own (.inl o)) <| by
    rintro _ (⟨i, eq⟩ | ⟨j, rfl⟩)
    exacts [⟨_, eq⟩, ⟨_, rfl⟩]
  have sub₁ : (cells fun o => L.own (.inl o)) ⊆ cells L.own := fun _ ⟨_, eq⟩ => ⟨_, eq⟩
  have sub₂ : cells L'.own ⊆ cells L.own := fun _ ⟨_, eq⟩ => ⟨_, eq⟩
  have still {M M'} (blank : L.Blank M) (ch : Changes (cells fun o => L.own (.inl o)) M M') : L'.Blank M' := fun o i =>
    (ch _ fun ⟨_, eq⟩ => Sum.inl_ne_inr (L.own.injective eq)).trans (blank _ i)
  refine (early.before (chart _ _ L')).mono le_rfl ?_
  rintro H input V₀ V ⟨V₁, first, second⟩
  refine ⟨fun M u blank rest => ?_, ?_⟩
  · rw [Nat.add_assoc]
    exact first.1 M _ fun M' ch => second.1 M' u (still blank ch) fun M'' ch' =>
      rest M'' ((ch.mono sub₁).trans (ch'.mono sub₂))
  · rintro x M rfl blank given Z g apart rest ψ clean
    have ch := early.changes (hash x) input M
    refine first.2 _ _ _ (second.2 x _ rfl (still blank ch) ⟨(given.changes (ch.mono sub₁)).1, fun k => ?_⟩ Z g apart
      (fun y M' ch' => rest y M' ((ch.mono sub₁).trans (ch'.mono sub₂))) ψ clean)
    refine funext fun i => Eq.trans ?_ (padded_ofFn _).symm
    split_ifs with lt
    · exact (run x input M given.1 given.2 ⟨k, ⟨i, lt⟩, ()⟩).trans (toBool_bit () _)
    · refine (block.changes _ _ _ _ ?_).trans (blank _ i)
      rintro (⟨_, eq⟩ | ⟨⟨k', j, _⟩, eq⟩)
      · simp at eq
      · obtain ⟨rfl, rfl⟩ : k' = k ∧ j.val = i := by simpa using eq
        exact lt j.2

end Samples
end EKEM
